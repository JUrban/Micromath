/* Bounded degree-box observations, with universal padding past the end. */
#include <string.h>
#include "internal.h"
#include "part-fit.h"
#include "structural-laws.h"
#include "natural-fold.h"
#include "definitions/functions.h"
#include "definitions/four-color/local-bound.h"
#include "definitions/four-color/part-split.h"
#include "definitions/four-color/discharge-score.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/semantic-bound.h"
#include "definitions/four-color/structure.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/basic.h"
#include "prover/sets/algebra.h"
#include "prover/sets/theorems.h"

typedef struct {
  DefinitionState *s;
  Symbol at, len, norm, nat, lt, read, contains, fit, subset, same;
} Part;

static Symbol pair(Symbol a,Symbol b) { return term(boolean.Pair,a,b); }
static Symbol p0(Symbol a) { return unary(boolean.P0,a); }
static Symbol p1(Symbol a) { return unary(boolean.P1,a); }
static Symbol no(Symbol a) { return unary(boolean.Not,a); }
static Symbol either(Symbol a,Symbol b) { return term(boolean.Or,a,b); }

static Theorem chain(Theorem first,Theorem second) {
  ThmBody a=*get_thm(first),b=*get_thm(second);
  if(a.f!=b.out)first=proof_trans(first,fol_equal(a.f,b.out));
  return proof_trans(first,second);
}
static Theorem kernel_eq(Theorem proof) {
  proof=proof_equation(proof);
  ThmBody eq=view(get_thm(proof)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(proof,equality_axioms.Eq,eq.x,eq.y));
}
static Theorem under(Symbol guard,Theorem equality) {
  return logic_from_truth(guard,proof_equation(eq_introduce(equality)));
}
static Theorem then(Theorem premise,Theorem rule) {
  rule=proof_equation(rule);
  ThmBody impl=view(get_thm(rule)->f,boolean.Impl);
  return bool_implication_transitive(fol_align_conclusion(premise,impl.x),
    proof_as_application(rule,boolean.Impl,impl.x,impl.y));
}
static Theorem apply(Theorem rule,Theorem premise) {
  return logic_apply(rule,fol_align_conclusion(premise,view(get_thm(rule)->y,boolean.Impl).x));
}
static Theorem named(const Part *p,const char *name,Symbol a,Symbol b,bool arithmetic) {
  const DefinitionChallenge *c=arithmetic?arithmetic_challenge(name):set_theory_challenge(name);
  Theorem t=arithmetic?require_arithmetic_theorem(p->s,c):require_set_theory_theorem(p->s,c);
  t=chain(proof_equation(t),opened(definition_require(p->s,&c->recipe),X,Y));
  return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem length_natural(const Part *p,Symbol list,Symbol guard) {
  return logic_from_truth(guard,list_truth(p->s,"list-length-natural",list,Y));
}
static Theorem normalize(const Part *p,Symbol value,Theorem natural) {
  return then(natural,named(p,"to-nat-identity",value,Y,true));
}
static Theorem select_branch(Theorem fact,Symbol condition,Symbol yes,Symbol no_value,bool take_yes) {
  Symbol g=get_thm(fact)->x;
  if(!take_yes) {
    Theorem swap=proof_symm(ite_swap(condition,no_value,yes));
    Theorem selected=select_branch(fact,no(condition),no_value,yes,true);
    return logic_eq_transitive(under(g,swap),selected);
  }
  fact=fol_align_conclusion(fact,condition);
  Theorem branch=chain(ite_same_then(condition,yes,no_value,yes),ite_diagonal(condition,yes));
  ConditionalEquation selection=conditional_selection(condition,ite(condition,yes,no_value),yes,branch);
  return then(fact,conditional_predicate_with_round(selection,logic_proposition(condition)));
}

/* The first argument of SC_LT must itself be natural. This equation only
 * uses the present-index case, which supplies that proof. */
static Theorem index_test(const Part *p,Symbol list,Symbol index,Theorem member) {
  Symbol g=get_thm(member)->x,length=unary(p->len,list);
  Theorem natural=length_natural(p,list,g);
  Theorem ix=then(bool_implications_conjoin(natural,member),named(p,"nat-member",length,index,false));
  Theorem position=normalize(p,index,ix),end=normalize(p,length,natural);
  Symbol test=term(p->lt,unary(p->norm,index),length);
  Theorem membership=under(g,opened(p->lt,unary(p->norm,index),length));
  membership=logic_eq_transitive(membership,logic_eq_congruence(sets.In,position,end));
  return logic_eq_rewrite(member,logic_eq_symmetry(fol_align_conclusion(membership,eq_value(test,set_in(index,length)))));
}

static Theorem read_present(const Part *p,Symbol list,Symbol index,Theorem member) {
  Symbol test=term(p->lt,unary(p->norm,index),unary(p->len,list));
  Symbol raw=term(p->at,list,index),universal=pair(boolean.False,boolean.False);
  Theorem premise=index_test(p,list,index,member);
  Theorem d=opened(p->read,list,index);
  Theorem selected=select_branch(premise,test,raw,universal,true);
  return logic_eq_transitive(under(get_thm(premise)->x,
    chain(d,fol_equal(get_thm(d)->f,ite(test,raw,universal)))),selected);
}

static Theorem rows(const Part *p,Symbol fold,Symbol row,Symbol box,Symbol data,Symbol g) {
  return four_color_bounded_row_law(p->s,fold,row,unary(p->len,box),data,length_natural(p,box,g));
}

static Theorem fit_rows(const Part *p,Symbol box,Symbol observation,Theorem proof) {
  Symbol fold=four_color_parts_require(p->s,PT_FIT_ALL),row=four_color_parts_require(p->s,PT_FIT_ROW);
  proof=fol_rewrite(proof,opened(p->fit,box,observation));
  Theorem equality=rows(p,fold,row,box,pair(box,observation),get_thm(proof)->x);
  return fol_eq_rewrite_bounded(proof,equality,NULL);
}

static Theorem raw_fit_at(const Part *p,Symbol box,Symbol observation,Symbol index,
                          Theorem fit,Theorem member) {
  Symbol row=four_color_parts_require(p->s,PT_FIT_ROW),data=pair(box,observation);
  Theorem instance=apply(fol_all_eliminate(fit_rows(p,box,observation,fit),index),member);
  return fol_rewrite(instance,opened(row,index,data));
}

static Theorem fit_from_rows(const Part *p,Symbol box,Symbol observation,Symbol all,Theorem at_witness) {
  Theorem quantified=fol_all_intro(all,at_witness);
  Symbol fold=four_color_parts_require(p->s,PT_FIT_ALL),row=four_color_parts_require(p->s,PT_FIT_ROW);
  Theorem equality=rows(p,fold,row,box,pair(box,observation),get_thm(quantified)->x);
  Theorem counted=fol_eq_rewrite_bounded(quantified,logic_eq_symmetry(equality),NULL);
  return fol_rewrite_reverse(counted,opened(p->fit,box,observation));
}

static Symbol expected_rows(const Part *p,Symbol box,Symbol observation) {
  Symbol row=four_color_parts_require(p->s,PT_FIT_ROW);
  return quant_all_implies(set_in(context.Bvar0,ctx_lift(unary(p->len,box))),
    term(row,context.Bvar0,ctx_lift(pair(box,observation))));
}

static Theorem universal_range(const Part *p) {
  Symbol z=boolean.False,range=pair(z,z),value=unary(p->norm,Y);
  Theorem zero=four_color_structural_law(p->s,"nat-normal-zero",unary(p->norm,z),z);
  Theorem normal=chain(fol_equal(unary(p->norm,p0(range)),unary(p->norm,z)),zero);
  Symbol lower=term(p->lt,value,unary(p->norm,p0(range))),upper=term(p->lt,value,unary(p->norm,p1(range)));
  Theorem below=chain(opened(p->lt,value,z),proof_congruence(sets.In,proof_refl(value),zero));
  below=chain(below,set_empty(value));
  below=chain(proof_congruence(p->lt,proof_refl(value),normal),below);
  Theorem lower_true=proof_symm(chain(proof_diagonal_congruence(boolean.Not,below),bool_evaluate(no(z))));
  Theorem upper_zero=chain(fol_equal(unary(p->norm,p1(range)),unary(p->norm,z)),zero);
  Theorem inf=chain(proof_equation(eq_reflexive(z)),
    proof_congruence(equality_axioms.Eq,proof_symm(upper_zero),proof_refl(z)));
  Theorem disj=logic_or_intro(logic_from_truth(boolean.True,inf),upper,false);
  Theorem limits=bool_implications_conjoin(logic_from_truth(boolean.True,lower_true),disj);
  limits=fol_align_conclusion(limits,both(no(lower),either(eq_value(unary(p->norm,p1(range)),z),upper)));
  return logic_close(fol_rewrite_reverse(limits,opened(p->contains,range,Y)));
}

static Theorem normalized_at(const Part *p,Symbol word,Symbol index) {
  Symbol normalized=unary(p->norm,index);
  Theorem a=opened(p->at,word,normalized),b=opened(p->at,word,index);
  ThmBody right=view(get_thm(b)->f,conditional.Ite),test=view(right.x,sets.In);
  ThmBody branches=view(right.y,boolean.Pair);
  Symbol apply=require_graph_apply(p->s);
  ThmBody entry=view(branches.x,apply);
  Theorem same=kernel_eq(named(p,"to-nat-idempotent",index,Y,true));
  Theorem condition=proof_congruence(sets.In,same,proof_refl(test.y));
  Theorem yes=proof_congruence(apply,proof_refl(entry.x),same);
  Theorem result=proof_congruence(conditional.Ite,condition,
    proof_congruence(boolean.Pair,yes,proof_refl(branches.y)));
  return chain(a,chain(result,proof_symm(b)));
}

static Theorem padded_fit(const Part *p,Symbol box,Symbol obs,Symbol i,Theorem fit) {
  Symbol g=get_thm(fit)->x,raw=term(p->at,obs,i),len=unary(p->len,box);
  Symbol index=unary(p->norm,i),test=term(p->lt,index,len),in=both(g,test),out=both(g,no(test));
  Symbol padding=pair(boolean.False,boolean.False);
  Theorem present=logic_extract(in,test),absent=logic_extract(out,no(test));
  Theorem length=normalize(p,len,length_natural(p,box,in));
  Theorem member=fol_rewrite(present,opened(p->lt,index,len));
  member=fol_eq_rewrite_bounded(member,logic_eq_argument(sets.In,length,index,true),NULL);
  Theorem raw_fit=raw_fit_at(p,box,obs,index,logic_weaken(in,fit),member);
  Theorem read=opened(p->read,box,i);
  Theorem yes=select_branch(present,test,term(p->at,box,i),padding,true);
  Theorem no_proof=select_branch(absent,test,term(p->at,box,i),padding,false);
  Theorem outside_fit=logic_from_truth(out,four_color_finitary_fact(p->s,"part-fit-universal-range",X,raw));
  Theorem padded_yes=logic_eq_transitive(under(in,read),yes);
  Theorem padded_no=logic_eq_transitive(under(out,read),no_proof);
  /* Both raw lookups normalize their index; move just that argument. */
  Theorem same_value=normalized_at(p,obs,i),same_range=normalized_at(p,box,i);
  raw_fit=fol_rewrite(raw_fit,proof_congruence(p->contains,same_range,same_value));
  Symbol inside_body=term(p->contains,context.Bvar0,ctx_lift(raw));
  raw_fit=fol_eq_rewrite_bounded(raw_fit,fol_object_congruence(logic_eq_symmetry(padded_yes),inside_body),NULL);
  outside_fit=fol_eq_rewrite_bounded(outside_fit,fol_object_congruence(logic_eq_symmetry(padded_no),inside_body),NULL);
  return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(test))),raw_fit,outside_fit);
}

static Theorem same_range(const Part *p,Symbol left,Symbol right,Symbol obs,Theorem same) {
  Symbol g=get_thm(same)->x,op=four_color_parts_require(p->s,PT_SAME),v=unary(p->norm,obs),z=boolean.False;
  Theorem ends=fol_rewrite(same,opened(op,left,right));
  ThmBody upper_eq=view(get_thm(logic_and_right(ends))->y,equality_axioms.Eq);
  ThmBody lower_eq=view(get_thm(logic_and_left(ends))->y,equality_axioms.Eq);
  Symbol upper=either(eq_value(upper_eq.x,z),term(p->lt,v,upper_eq.x)),b=context.Bvar0;
  Symbol lower=no(term(p->lt,ctx_lift(v),b));
  Theorem lower_change=fol_object_congruence(logic_and_left(ends),both(lower,ctx_lift(upper)));
  Symbol new_lower=no(term(p->lt,v,lower_eq.y));
  Symbol upper_body=either(eq_value(b,z),term(p->lt,ctx_lift(v),b));
  Theorem upper_change=fol_object_congruence(logic_and_right(ends),both(ctx_lift(new_lower),upper_body));
  Theorem change=logic_eq_transitive(lower_change,upper_change);
  Theorem result=logic_eq_transitive(under(g,opened(p->contains,left,obs)),change);
  return logic_eq_transitive(result,under(g,proof_symm(opened(p->contains,right,obs))));
}

/* Each target coordinate is constrained by the source's padded interval.
 * The source may end earlier than the target. */
static Theorem subset_fit(const Part *p,Symbol left,Symbol right,Symbol obs,Symbol g) {
  Symbol all=expected_rows(p,right,obs),i=fol_witness(all,false);
  Symbol membership=set_in(i,unary(p->len,right)),h=both(g,membership);
  Theorem member=logic_extract(h,membership),assumed=logic_weaken(h,logic_assume(g));
  Theorem sub=logic_and_left(assumed),fit=logic_and_right(assumed);
  Symbol fold=four_color_local_bound_require(p->s,LB_SUB_ALL),row=four_color_local_bound_require(p->s,LB_SUB_ROW);
  Symbol data=pair(left,right);
  Theorem subdef=opened(p->subset,left,right);
  sub=fol_rewrite(sub,subdef);
  sub=fol_eq_rewrite_bounded(sub,rows(p,fold,row,right,data,h),NULL);
  Theorem implication=apply(fol_all_eliminate(sub,i),member);
  implication=fol_rewrite(implication,opened(row,i,data));
  Symbol a=term(p->read,left,i),b=term(p->read,right,i),v=term(p->at,obs,i);
  Theorem at_source=padded_fit(p,left,obs,i,fit);
  Theorem included=then(bool_implications_conjoin(implication,at_source),
    four_color_finitary_fact(p->s,"degree-range-subset-fits",pair(a,b),v));
  Theorem actual=read_present(p,right,i,member);
  Symbol contains_at=term(p->contains,context.Bvar0,ctx_lift(v));
  Theorem at_target=fol_eq_rewrite_bounded(included,fol_object_congruence(actual,contains_at),NULL);
  Symbol fit_row=four_color_parts_require(p->s,PT_FIT_ROW);
  at_target=fol_rewrite_reverse(at_target,opened(fit_row,i,pair(right,obs)));
  return fit_from_rows(p,right,obs,all,logic_curry(at_target));
}

static Theorem fit_equation(const Part *p,Symbol box,Symbol obs) {
  Symbol fold=four_color_parts_require(p->s,PT_FIT_ALL),row=four_color_parts_require(p->s,PT_FIT_ROW);
  Theorem definition=opened(p->fit,box,obs);
  ThmBody actual=view(get_thm(definition)->f,fold);
  Theorem number=length_natural(p,box,boolean.True);
  number=fol_align_conclusion(number,unary(p->nat,actual.x));
  Theorem quantified=four_color_bounded_row_law(p->s,fold,row,actual.x,actual.y,number);
  return chain(definition,kernel_eq(logic_close(quantified)));
}

static Theorem equal_box_direction(const Part *p,Symbol left,Symbol right,Symbol obs,
                                   Symbol guard,bool reverse) {
  Symbol source=reverse?right:left,target=reverse?left:right;
  Symbol source_rows=expected_rows(p,source,obs),target_rows=expected_rows(p,target,obs);
  Symbol i=fol_witness(target_rows,false),bound=set_in(i,unary(p->len,target));
  Symbol from=both(guard,source_rows),g=both(from,bound);
  Theorem same=fol_rewrite(logic_extract(g,guard),opened(p->same,left,right));
  Theorem length=logic_and_left(same),selected=logic_extract(g,bound);
  Theorem other=fol_eq_rewrite_bounded(selected,
    logic_eq_argument(sets.In,reverse?length:logic_eq_symmetry(length),i,true),NULL);
  Theorem in_left=reverse?selected:other;
  Symbol compare=four_color_local_bound_require(p->s,LB_BOX_EQ_ROW),fold=four_color_local_bound_require(p->s,LB_BOX_EQ_ALL);
  Symbol data=pair(left,right),fit_row=four_color_parts_require(p->s,PT_FIT_ROW);
  Theorem compare_rows=fol_eq_rewrite_bounded(logic_and_right(same),rows(p,fold,compare,left,data,g),NULL);
  Theorem comparison=apply(fol_all_eliminate(compare_rows,i),in_left);
  comparison=fol_rewrite(comparison,opened(compare,i,data));
  Symbol a=term(p->at,left,i),b=term(p->at,right,i),value=term(p->at,obs,i);
  Theorem equal_fit=then(comparison,four_color_finitary_fact(p->s,"part-fit-same-range",pair(a,b),value));
  if(reverse)equal_fit=logic_eq_symmetry(equal_fit);
  Theorem old=apply(fol_all_eliminate(logic_extract(g,source_rows),i),other);
  old=fol_rewrite(old,opened(fit_row,i,pair(source,obs)));
  Theorem result=fol_eq_rewrite_bounded(old,equal_fit,NULL);
  result=fol_rewrite_reverse(result,opened(fit_row,i,pair(target,obs)));
  return logic_curry(fol_all_intro(target_rows,logic_curry(result)));
}

static Theorem equal_boxes(const Part *p,Symbol left,Symbol right,Symbol obs,Symbol guard) {
  Theorem forward=equal_box_direction(p,left,right,obs,guard,false);
  Theorem backward=equal_box_direction(p,left,right,obs,guard,true);
  Theorem all=logic_equivalence(forward,backward);
  return fol_rewrite(all,proof_congruence(equality_axioms.Eq,
    proof_symm(fit_equation(p,left,obs)),proof_symm(fit_equation(p,right,obs))));
}

static Theorem reflexive_box(const Part *p) {
  Symbol fold=four_color_local_bound_require(p->s,LB_BOX_EQ_ALL),
    row=four_color_local_bound_require(p->s,LB_BOX_EQ_ROW),same=four_color_parts_require(p->s,PT_SAME);
  Theorem def=opened(p->same,X,X);
  ThmBody parts=view(get_thm(def)->f,boolean.And),length=view(parts.x,equality_axioms.Eq);
  ThmBody call=view(parts.y,fold);
  Theorem number=fol_align_conclusion(length_natural(p,X,boolean.True),unary(p->nat,call.x));
  Theorem conversion=four_color_bounded_row_law(p->s,fold,row,call.x,call.y,number);
  Symbol quant=view(get_thm(conversion)->y,equality_axioms.Eq).y,index=fol_witness(quant,false);
  Symbol g=both(boolean.True,set_in(index,call.x));
  Theorem data=opened(row,index,call.y);
  Symbol element=term(p->at,X,index);
  Theorem same_def=opened(same,element,element);
  ThmBody ends=view(get_thm(same_def)->f,boolean.And),
    a=view(ends.x,equality_axioms.Eq),b=view(ends.y,equality_axioms.Eq);
  Theorem first=logic_from_truth(g,proof_equation(eq_introduce(fol_equal(a.x,a.y))));
  Theorem second=logic_from_truth(g,proof_equation(eq_introduce(fol_equal(b.x,b.y))));
  Theorem fields=fol_rewrite_reverse(bool_implications_conjoin(first,second),same_def);
  Theorem at=fol_rewrite_reverse(fields,data);
  Theorem all=fol_all_intro(quant,logic_curry(at));
  all=fol_eq_rewrite_bounded(all,logic_eq_symmetry(conversion),NULL);
  Theorem equal=logic_from_truth(boolean.True,proof_equation(eq_introduce(fol_equal(length.x,length.y))));
  return logic_close(fol_rewrite_reverse(bool_implications_conjoin(equal,all),def));
}

#include "part-fit-cons.inc"
#include "semantic-cover.inc"
#include "part-meet-prefix.inc"
#include "part-meet.inc"
#include "part-fit-intersection.inc"
#include "part-meet-read.inc"

Theorem four_color_padded_at_normal(DefinitionState *s,Symbol word,Symbol index) {
  ScratchMark mark=theory_scratch_mark();
  Part p={.s=s,.at=four_color_structure_require(s,SC_AT),.len=require_list_length(s),.norm=require_to_nat(s),
    .lt=four_color_structure_require(s,SC_LT),.read=four_color_parts_require(s,PT_AT)};
  Theorem result=normalized_range_at(&p,word,index);
  return theory_scratch_return(mark,result);
}

Theorem four_color_raw_at_normal(DefinitionState *s,Symbol word,Symbol index) {
  ScratchMark mark=theory_scratch_mark();
  Part p={.s=s,.at=four_color_structure_require(s,SC_AT),.norm=require_to_nat(s)};
  return theory_scratch_return(mark,normalized_at(&p,word,index));
}
#include "part-align-table.inc"
#include "part-mask.inc"
#include "part-mask-cover.inc"
#include "part-mask-read.inc"
#include "part-fit-concat.inc"
#include "part-observation-fit.inc"
#include "part-rotation-fit.inc"
#include "part-fit-checked-rotation.inc"
#include "part-fit-split.inc"
#include "part-fit-typed-split.inc"

static Theorem part_certificate_check(const Part *p,Symbol target,unsigned tag) {
  DefinitionState *s=p->s;
  Symbol next=require_natural_successor(s),next_x=unary(next,X),
    check=four_color_parts_require(s,PT_CHECK),rows=four_color_parts_require(s,tag==3?PT_SPLIT_ALL:PT_ROT_ALL);
  Theorem normal=four_color_structural_law(s,"nat-normal-successor",unary(p->norm,next_x),next_x);
  Symbol numerals[5]={boolean.False};
  Theorem ordinal[5]={proof_refl(boolean.False)},literal[5];
  for(unsigned i=0;i<=tag;++i) {
    if(i) {
      numerals[i]=unary(next,numerals[i-1]);
      ordinal[i]=chain(proof_diagonal_congruence(next,ordinal[i-1]),four_color_ordinal_literal_next(s,i-1));
    }
    literal[i]=four_color_ordinal_literal_equal(s,tag,i);
  }
  normal=proof_equation(proof_template_instantiate(normal,numerals[tag-1],Y));
  Theorem actual=chain(normal,ordinal[tag]);
  FolOperator ops[]={{p->norm,0,1},{p->len,0,1},{p->lt,0,2},{check,0,1},{rows,0,2}};
  FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
  ThmBody equation=view(get_thm(opened(target,X,Y))->f,equality_axioms.Eq);
  Symbol certificate=view(equation.x,check).x;
  Theorem value=opened(check,certificate,certificate);
  for(unsigned i=0;i<4;++i) {
    ThmBody gate=view(get_thm(value)->f,conditional.Ite),test=view(gate.x,equality_axioms.Eq),
      arms=view(gate.y,boolean.Pair);
    Theorem kind=chain(fol_equal(test.x,get_thm(actual)->out),actual);
    Theorem expected=chain(fol_equal(test.y,numerals[i]),ordinal[i]);
    Theorem branch=chain(proof_congruence(equality_axioms.Eq,kind,expected),literal[i]);
    Theorem chosen=ite_rewrite(branch,proof_refl(arms.x),proof_refl(arms.y));
    value=chain(value,chain(chosen,i==tag?ite_true(arms.x,arms.y):ite_false(arms.x,arms.y)));
  }
  if(tag==4){
    ThmBody terminal=view(get_thm(value)->f,boolean.And),test=view(terminal.x,equality_axioms.Eq);
    Theorem kind=chain(fol_equal(test.x,get_thm(actual)->out),actual);
    Theorem expected=chain(fol_equal(test.y,numerals[tag]),ordinal[tag]);
    Theorem branch=chain(proof_congruence(equality_axioms.Eq,kind,expected),literal[tag]);
    value=chain(value,proof_congruence(boolean.And,branch,proof_refl(terminal.y)));
    value=chain(value,boolean_equation(get_thm(value)->f,terminal.y,1,&terminal.y));
  }
  value=chain(value,fol_equal(get_thm(value)->f,equation.y));
  fol_operators_end(folds,sizeof folds/sizeof *folds);
  return eq_introduce(value);
}

bool four_color_part_meet_read_available(const char *name) {
  return !strcmp(name,"box-meet-at")||!strcmp(name,"box-meet-range")||!strcmp(name,"box-meet-range-unrestricted");
}

bool four_color_part_mask_read_available(const char *name) {
  return !strcmp(name,"box-mask-length")||!strcmp(name,"box-mask-list")||!strcmp(name,"box-mask-at")||!strcmp(name,"box-mask-range");
}

Theorem four_color_part_fit_theorem(DefinitionState *s,const char *name,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  Part p={s,four_color_structure_require(s,SC_AT),require_list_length(s),require_to_nat(s),
    require_natural(s),four_color_structure_require(s,SC_LT),four_color_parts_require(s,PT_AT),
    four_color_parts_require(s,PT_CONTAINS),four_color_parts_require(s,PT_FIT),
    four_color_local_bound_require(s,LB_SUB),four_color_local_bound_require(s,LB_BOX_EQ)};
  if(!strcmp(name,"part-fit-concat"))return theory_scratch_return(mark,fit_concat(&p,target));
  if(!strcmp(name,"part-fit-concat-split"))return theory_scratch_return(mark,fit_concat_split(&p,target));
  if(!strcmp(name,"part-fit-split-check"))return theory_scratch_return(mark,part_certificate_check(&p,target,3));
  if(!strcmp(name,"part-fit-rotation-check"))return theory_scratch_return(mark,part_certificate_check(&p,target,4));
  if(!strcmp(name,"part-fit-checked-rotation"))return theory_scratch_return(mark,part_fit_checked_rotation(&p,target));
  if(!strcmp(name,"part-fit-split"))return theory_scratch_return(mark,part_split_fit(&p,target));
  if(!strcmp(name,"part-fit-typed-split-read"))return theory_scratch_return(mark,typed_split_read(&p,target));
  if(!strcmp(name,"part-fit-typed-split-update"))return theory_scratch_return(mark,typed_split_update(&p,target));
  if(!strcmp(name,"part-fit-native-alignment"))return theory_scratch_return(mark,part_rotation_formula(&p,target));
  if(!strcmp(name,"part-fit-observations")||!strcmp(name,"part-fit-observation-prefix"))
    return theory_scratch_return(mark,observation_fit_law(&p,target,!strcmp(name,"part-fit-observation-prefix")));
  bool universal=!strcmp(name,"part-fit-universal-range"),same=!strcmp(name,"part-fit-same-range");
  bool one_at=!strcmp(name,"part-fit-at"),sub=!strcmp(name,"part-fit-subset"),row_eq=!strcmp(name,"part-fit-rows"),
    present=!strcmp(name,"part-fit-present"),reflexive=!strcmp(name,"semantic-box-same"),cons_fit=!strcmp(name,"part-fit-cons");
  bool cover=four_color_semantic_cover_available(name);
  bool match_prefix=!strcmp(name,"part-fit-match-prefix"),match_boxes=!strcmp(name,"part-fit-match-boxes-read");
  bool table_prefix=!strcmp(name,"local-table-prefix"),align_prefix=!strcmp(name,"local-align-prefix");
  bool table_map=!strcmp(name,"local-table-map"),align_length=!strcmp(name,"box-align-length");
  bool align_at=!strcmp(name,"box-align-at"),align_range=!strcmp(name,"box-align-range");
  bool align_fit=align_prefix||align_length||align_at||align_range,table_fit=table_prefix||table_map;
  bool typed_prefix=!strcmp(name,"part-fit-typed-split-prefix");
  bool meet_prefix=!strcmp(name,"part-fit-meet-prefix")||match_prefix||table_prefix||align_prefix||typed_prefix;
  bool meet_shape_law=!strcmp(name,"part-fit-meet-shape"),meet_at_law=!strcmp(name,"part-fit-meet-at");
  bool meet_fit_law=!strcmp(name,"part-fit-meet-left")||!strcmp(name,"part-fit-meet-right")||!strcmp(name,"part-fit-meet-both");
  bool meet_read=four_color_part_meet_read_available(name);
  bool native_at=!strcmp(name,"box-meet-at"),native_range=!strcmp(name,"box-meet-range");
  bool meet=meet_prefix||meet_shape_law||meet_at_law||meet_fit_law||meet_read||match_boxes||align_fit||table_fit;
  bool profile_mask=!strcmp(name,"part-fit-mask-profile"),fit_mask=!strcmp(name,"part-fit-mask-from-range");
  bool mask_cover_law=!strcmp(name,"semantic-cover-masks");
  bool mask_read=four_color_part_mask_read_available(name),mask_at=!strcmp(name,"box-mask-at"),mask_range=!strcmp(name,"box-mask-range");
  bool mask_law=profile_mask||fit_mask||mask_cover_law||mask_read;
  theory_require(universal||same||one_at||sub||row_eq||present||reflexive||cons_fit||cover||meet||mask_law||!strcmp(name,"part-fit-same-box"),"unknown part fit theorem");
  if(!universal&&!same&&!cover&&!meet&&!mask_law) {
    (void)list_truth(s,"list-length-natural",X,Y);
    (void)named(&p,"nat-member",X,Y,false);
    (void)named(&p,"to-nat-identity",X,Y,true);
    (void)list_truth(s,"natural-and-fold-round",X,Y);
    (void)list_truth(s,"natural-and-fold-round-map",X,Y);
    if(one_at||sub) {
      (void)four_color_finitary_fact(s,"part-fit-universal-range",X,Y);
      (void)named(&p,"to-nat-idempotent",X,Y,true);
    }
    if(sub)(void)four_color_finitary_fact(s,"degree-range-subset-fits",X,Y);
    if(!one_at&&!sub&&!row_eq&&!present&&!reflexive&&!cons_fit)(void)four_color_finitary_fact(s,"part-fit-same-range",X,Y);
  }
  if(cons_fit||meet_prefix||profile_mask) {
    Symbol cons=require_list_cons(s),su=require_natural_successor(s);
    (void)list_equation(s,"list-cons-length",X,Y);
    (void)named(&p,"nat-predecessor",X,Y,false);
    (void)named(&p,"ordinal-successor-comparison",X,Y,false);
    (void)four_color_structural_law(s,"at-head",term(p.at,term(cons,X,Y),boolean.False),X);
    (void)four_color_structural_law(s,"at-tail",term(p.at,term(cons,boolean.P0,boolean.P1),unary(su,Y)),term(p.at,boolean.P1,unary(p.norm,Y)));
  }
  if(meet_prefix) {
    (void)list_truth(s,"list-empty",X,Y);
    (void)list_truth(s,"list-cons-valid",X,Y);
    (void)list_equation(s,"list-length-empty",X,Y);
    (void)named(&p,"to-nat-identity",X,Y,true);
    (void)named(&p,"successor-membership",X,Y,false);
    (void)named(&p,"nat-weak-induction",X,Y,false);
    const char *laws[]={"color-reverse-index-last","color-reverse-index-step","color-reverse-index-bound"};
    for(unsigned i=0;i<3;++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }
  if(meet_shape_law||meet_at_law) {
    fol_prove_unary(p.len);
    (void)list_truth(s,"list-length-natural",X,Y);
    (void)four_color_finitary_fact(s,"part-fit-meet-prefix",X,Y);
  }
  if(meet_at_law||match_boxes||table_map||align_at) {
    (void)named(&p,"to-nat-identity",X,Y,true);
    (void)named(&p,"nat-member",X,Y,false);
    (void)named(&p,"nat-predecessor",X,Y,false);
    (void)named(&p,"nat-zero",X,Y,false);
    (void)four_color_finitary_fact(s,"color-reverse-index-bound",X,Y);
    (void)four_color_finitary_fact(s,"ring-reverse-index-involution",X,Y);
    (void)four_color_finitary_fact(s,"reflection-reverse-index",X,Y);
  }
  if(match_boxes) {
    (void)four_color_finitary_fact(s,"part-fit-match-prefix",X,Y);
    (void)list_truth(s,"list-length-natural",X,Y);
  }
  if(table_map) {
    (void)four_color_finitary_fact(s,"local-table-prefix",X,Y);
    const char *list_laws[]={"list-length-natural","list-map-valid","list-map-length","list-map-value","to-list-identity"};
    for(unsigned i=0;i<sizeof list_laws/sizeof *list_laws;++i)(void)list_truth(s,list_laws[i],X,Y);
  }
  if(align_length||align_at) {
    (void)four_color_finitary_fact(s,"local-align-prefix",X,Y);
    (void)four_color_finitary_fact(s,"map-degree-native-width",X,Y);
    (void)named(&p,"to-nat-identity",X,Y,true);
    (void)named(&p,"to-nat-closed",X,Y,true);
    (void)named(&p,"to-nat-idempotent",X,Y,true);
  }
  if(align_range) {
    (void)four_color_finitary_fact(s,"box-align-length",X,Y);
    (void)four_color_finitary_fact(s,"box-align-at",X,Y);
  }
  if(meet_fit_law) {
    (void)list_truth(s,"list-length-natural",X,Y);
    (void)named(&p,"to-nat-identity",X,Y,true);
    (void)four_color_finitary_fact(s,"part-fit-meet-shape",X,Y);
    (void)four_color_finitary_fact(s,"part-fit-meet-at",X,Y);
    (void)four_color_finitary_fact(s,"degree-range-meet-fits",X,Y);
    if(!strcmp(name,"part-fit-meet-both"))(void)four_color_finitary_fact(s,"part-fit-at",X,Y);
    else (void)named(&p,"nat-member",X,Y,false);
    if(!strcmp(name,"part-fit-meet-right")) {
      (void)named(&p,"ordinal-comparison",X,Y,false);
      (void)named(&p,"ordinal-subset-order",X,Y,false);
    }
  }
  if(meet_read) {
    (void)four_color_finitary_fact(s,"part-fit-meet-shape",X,Y);
    if(native_at) {
      (void)list_truth(s,"list-length-natural",X,Y);
      (void)named(&p,"to-nat-identity",X,Y,true);
      (void)named(&p,"to-nat-idempotent",X,Y,true);
      (void)four_color_finitary_fact(s,"part-fit-meet-at",X,Y);
    } else if(native_range)(void)four_color_finitary_fact(s,"box-meet-at",X,Y);
    else {
      (void)four_color_finitary_fact(s,"box-meet-range",X,Y);
      (void)four_color_finitary_fact(s,"degree-range-meet-universal",X,Y);
    }
  }
  if(profile_mask) {
    (void)list_truth(s,"list-cons-valid",X,Y);
    (void)list_equation(s,"list-length-empty",X,Y);
    (void)named(&p,"to-nat-identity",X,Y,true);
    (void)named(&p,"nat-successor",X,Y,false);
    (void)named(&p,"nat-member",X,Y,false);
    (void)named(&p,"nat-weak-induction",X,Y,false);
  }
  if(fit_mask||mask_cover_law) {
    (void)list_truth(s,"list-length-natural",X,Y);
    (void)named(&p,"to-nat-identity",X,Y,true);
    (void)named(&p,"nat-member",X,Y,false);
  }
  if(fit_mask) {
    (void)named(&p,"successor-membership",X,Y,false);
    (void)four_color_finitary_fact(s,"part-fit-mask-profile",X,Y);
    (void)four_color_finitary_fact(s,"part-fit-universal-range",X,Y);
  }
  if(mask_cover_law) {
    const char *laws[]={"part-fit-mask-from-range","degree-range-cut-bounds","part-fit-meet-both","part-fit-meet-shape","part-fit-rows"};
    for(size_t i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }
  if(mask_read) {
    (void)four_color_finitary_fact(s,"part-fit-mask-profile",X,Y);
    (void)named(&p,"to-nat-closed",X,Y,true);
    if(mask_at||mask_range) {
      (void)named(&p,"to-nat-idempotent",X,Y,true);
      (void)named(&p,"to-nat-identity",X,Y,true);
      (void)named(&p,"nat-member",X,Y,false);
      (void)named(&p,"successor-membership",X,Y,false);
      (void)list_truth(s,"list-length-natural",X,Y);
    } else if(!strcmp(name,"box-mask-list"))(void)list_truth(s,"to-list-identity",X,Y);
  }
  if(cover&&!mask_cover_law) {
    (void)list_equation(s,"list-cons-length",X,Y);
    (void)list_truth(s,"list-length-natural",X,Y);
    (void)list_truth(s,"list-nonempty-decomposition",X,Y);
    (void)list_truth(s,"list-nonempty-valid",X,Y);
    (void)list_truth(s,"to-list-identity",X,Y);
    (void)named(&p,"to-nat-identity",X,Y,true);
    (void)named(&p,"successor-injective",X,Y,false);
    (void)four_color_finitary_fact(s,"part-fit-cons",X,Y);
    (void)four_color_finitary_fact(s,"part-fit-rows",X,Y);
    if(!strcmp(name,"semantic-cover-head"))(void)four_color_finitary_fact(s,"degree-range-cut-cover",X,Y);
  }
  FolOperator base[]={{p.len,0,1},{p.norm,0,1},{p.nat,0,1},{p.lt,0,2},{p.at,0,2},
    {p.read,0,2},{p.contains,0,2},{p.fit,0,2},{p.subset,0,2},{p.same,0,2},
    {four_color_parts_require(s,PT_FIT_ROW),0,2},{four_color_local_bound_require(s,LB_BOX_EQ_ROW),0,2},
    {four_color_local_bound_require(s,LB_SUB_ROW),0,2}};
  FolOperator ops[36];
  memcpy(ops,base,sizeof(base));
  size_t nf=sizeof(base)/sizeof(*base);
  if(cons_fit||cover||meet||mask_law) {
    ops[nf++]=(FolOperator){require_list_cons(s),0,2};
    ops[nf++]=(FolOperator){require_natural_successor(s),0,1};
    ops[nf++]=(FolOperator){require_successor(s),0,1};
  }
  if(cover&&!mask_cover_law) {
    ops[nf++]=(FolOperator){require_local_box_cover(s),0,2};
    ops[nf++]=(FolOperator){require_list_tail(s),0,1};
    ops[nf++]=(FolOperator){require_to_list(s),0,1};
    ops[nf++]=(FolOperator){require_graph_apply(s),0,2};
    ops[nf++]=(FolOperator){four_color_parts_require(s,PT_MEET),0,2};
  }
  if(mask_cover_law) {
    ops[nf++]=(FolOperator){require_local_box_cover(s),0,2};
    ops[nf++]=(FolOperator){four_color_local_bound_require(s,LB_MEET),0,2};
  }
  if(meet) {
    bool match=match_prefix||match_boxes;
    unsigned fold=table_fit?LB_TABLE_ALL:align_fit?LB_ALIGN_ALL:LB_MEET_ALL;
    unsigned row=table_fit?LB_TABLE_ROW:align_fit?LB_ALIGN_ROW:LB_MEET_ROW;
    Symbol prepend=typed_prefix?four_color_part_split_require(s,TS_ALL):
      match?four_color_semantic_bound_require(s,NB_MATCH_BOX_ALL):four_color_local_bound_require(s,fold);
    Symbol prepend_row=typed_prefix?four_color_part_split_require(s,TS_ROW):
      match?four_color_semantic_bound_require(s,NB_MATCH_BOX_ROW):four_color_local_bound_require(s,row);
    ops[nf++]=(FolOperator){prepend,0,2};
    ops[nf++]=(FolOperator){prepend_row,0,2};
    ops[nf++]=(FolOperator){require_is_list(s),0,1};
    ops[nf++]=(FolOperator){require_color_reverse_index(s),0,2};
    ops[nf++]=(FolOperator){four_color_local_bound_require(s,LB_MEET),0,2};
    ops[nf++]=(FolOperator){four_color_parts_require(s,PT_MEET),0,2};
    ops[nf++]=(FolOperator){four_color_structure_require(s,SC_SUB),0,2};
  }
  if(table_fit||align_fit) {
    ops[nf++]=(FolOperator){four_color_local_bound_require(s,LB_ALIGN),0,2};
    ops[nf++]=(FolOperator){four_color_local_bound_require(s,LB_TABLE),0,2};
    ops[nf++]=(FolOperator){four_color_discharge_require(s,DR_BOX),0,1};
    ops[nf++]=(FolOperator){four_color_parts_require(s,PT_ROT_INDEX),0,2};
    ops[nf++]=(FolOperator){four_color_structure_require(s,SC_ADD),0,2};
    ops[nf++]=(FolOperator){require_list_map(s),2,2};
  }
  if(meet_read||table_fit||align_fit) {
    ops[nf++]=(FolOperator){require_to_list(s),0,1};
    ops[nf++]=(FolOperator){require_graph_apply(s),0,2};
  }
  if(mask_law) {
    ops[nf++]=(FolOperator){require_local_range_box(s),0,2};
    ops[nf++]=(FolOperator){require_is_list(s),0,1};
  }
  if(mask_read) {
    ops[nf++]=(FolOperator){require_to_list(s),0,1};
    ops[nf++]=(FolOperator){require_graph_apply(s),0,2};
  }
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,nf,ops);
  Theorem result;
  Symbol goal=get_thm(opened(target,X,Y))->f;
  if(universal)result=universal_range(&p);
  else if(reflexive)result=reflexive_box(&p);
  else if(cons_fit)result=fit_cons(&p);
  else if(mask_cover_law) {
    ThmBody rule=view(goal,boolean.Impl);
    result=proof_equation(fol_align_conclusion(mask_cover(&p,rule),rule.y));
  }
  else if(cover)result=semantic_cons_cover(&p,name,goal);
  else if(meet_prefix) {
    MeetPrefix prefix=match_prefix?match_box_prefix(&p):table_prefix?local_prepend_prefix(&p,LB_TABLE_ALL,LB_TABLE_ROW):
      align_prefix?local_prepend_prefix(&p,LB_ALIGN_ALL,LB_ALIGN_ROW):local_prepend_prefix(&p,LB_MEET_ALL,LB_MEET_ROW);
    if(typed_prefix) {
      prefix.fold=four_color_part_split_require(s,TS_ALL);
      prefix.row=four_color_part_split_require(s,TS_ROW);
    }
    result=box_prepend_prefix(prefix,goal);
  }
  else if(table_map)result=table_map_law(&p,goal);
  else if(align_length)result=logic_close(fol_align_conclusion(align_length_law(&p,X,Y),goal));
  else if(align_at||align_range) {
    Theorem equation=align_at?align_total_at(&p,X,p0(Y),p1(Y),goal):align_range_at(&p,X,p0(Y),p1(Y),goal);
    result=proof_equation(eq_introduce(equation));
  }
  else if(match_boxes)result=match_box_read(&p,goal);
  else if(meet_shape_law)result=meet_shape(&p,X,Y);
  else if(meet_at_law) {
    ThmBody rule=view(goal,boolean.Impl);
    result=proof_equation(fol_align_conclusion(meet_at(&p,p0(X),p1(X),Y,logic_assume(rule.x)),rule.y));
  }
  else if(meet_fit_law) {
    ThmBody rule=view(goal,boolean.Impl);
    result=proof_equation(fol_align_conclusion(meet_fit(&p,name,rule),rule.y));
  }
  else if(native_at||native_range) {
    Theorem read=native_range?meet_range_at(&p,p0(X),p1(X),Y):meet_total_at(&p,p0(X),p1(X),Y);
    result=proof_equation(eq_introduce(read));
  }
  else if(meet_read) {
    ThmBody rule=view(goal,boolean.Impl);
    result=proof_equation(fol_align_conclusion(unrestricted_meet_at(&p,p0(X),p1(X),Y,rule.x),rule.y));
  }
  else if(profile_mask)result=build_mask_profile(&p,view(goal,boolean.Impl));
  else if(fit_mask) {
    ThmBody rule=view(goal,boolean.Impl);
    result=proof_equation(fol_align_conclusion(mask_from_range(&p,rule),rule.y));
  }
  else if(mask_read) {
    ThmBody rule=view(goal,boolean.Impl);
    Theorem value=mask_at||mask_range?mask_total_read(&p,rule,mask_range):mask_object_shape(&p,rule,!strcmp(name,"box-mask-length"));
    result=proof_equation(fol_align_conclusion(value,rule.y));
  }
  else if(row_eq)result=proof_equation(eq_introduce(fit_equation(&p,X,Y)));
  else {
    ThmBody rule=view(goal,boolean.Impl);
    Symbol left=p0(X),right=p1(X);
    if(same)result=same_range(&p,left,right,Y,logic_assume(rule.x));
    else if(one_at)result=padded_fit(&p,X,p0(Y),p1(Y),logic_assume(rule.x));
    else if(present) {
      Symbol i=p1(Y),len=unary(p.len,X);
      Theorem given=logic_assume(rule.x),number=length_natural(&p,X,rule.x);
      Theorem member=fol_rewrite(logic_and_right(given),opened(p.lt,i,len));
      Theorem normal=normalize(&p,len,number);
      member=fol_eq_rewrite_bounded(member,logic_eq_argument(sets.In,normal,i,true),NULL);
      result=raw_fit_at(&p,X,p0(Y),i,logic_and_left(given),member);
    }
    else if(sub)result=subset_fit(&p,left,right,Y,rule.x);
    else result=equal_boxes(&p,left,right,Y,rule.x);
    result=proof_equation(fol_align_conclusion(result,rule.y));
  }
  fol_operators_end(folds,nf);
  return theory_scratch_return(mark,result);
}
