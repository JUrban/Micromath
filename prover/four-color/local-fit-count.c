/* Semantic fit counts count positions, preserving repeated boxes. */
#include <string.h>
#include "internal.h"
#include "local-fit-count.h"
#include "structural-laws.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/local-bound.h"
#include "definitions/four-color/structure.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/theorems.h"

typedef struct {
  DefinitionState *s;
  Symbol len,cons,succ,next,normal,natural,select,card,at,count,row,fit;
} FitCount;

static Symbol pair(Symbol a,Symbol b) { return term(boolean.Pair,a,b); }
static Symbol no(Symbol a) { return unary(boolean.Not,a); }
static Theorem chain(Theorem a,Theorem b) {
  ThmBody first=*get_thm(a),second=*get_thm(b);
  if(first.f!=second.out)a=proof_trans(a,fol_equal(first.f,second.out));
  return proof_trans(a,b);
}
static Theorem equation(Theorem truth) {
  truth=proof_equation(truth);
  ThmBody e=view(get_thm(truth)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(truth,equality_axioms.Eq,e.x,e.y));
}
static Theorem use(Theorem rule,Theorem fact) {
  rule=proof_equation(rule);
  ThmBody r=view(get_thm(rule)->f,boolean.Impl);
  return bool_implication_transitive(fol_align_conclusion(fact,r.x),
    proof_as_application(rule,boolean.Impl,r.x,r.y));
}
static Theorem apply(Theorem rule,Theorem fact) {
  return logic_apply(rule,fol_align_conclusion(fact,view(get_thm(rule)->y,boolean.Impl).x));
}
static Theorem nat_zero(const FitCount *p,Symbol guard) {
  const DefinitionChallenge *c=set_theory_challenge("nat-zero");
  Theorem t=require_set_theory_theorem(p->s,c);
  t=chain(proof_equation(t),opened(definition_require(p->s,&c->recipe),X,Y));
  return logic_from_truth(guard,t);
}
static Theorem counted(const FitCount *p,Symbol word,Symbol obs,Symbol guard) {
  Symbol length=unary(p->len,word),data=pair(word,obs);
  Theorem card=four_color_finitary_fact(p->s,"local-fit-count-cardinality",length,data);
  Theorem nat=logic_from_truth(guard,list_truth(p->s,"list-length-natural",word,Y));
  Symbol count=term(p->count,length,data),body=term(p->row,context.Bvar0,ctx_lift(data));
  return fol_align_conclusion(use(card,nat),eq_value(count,unary(p->card,set_select(length,body))));
}
static Symbol row_body(const FitCount *p,Symbol word,Symbol obs) {
  return term(p->row,context.Bvar0,ctx_lift(pair(word,obs)));
}
static Theorem at_selected(Symbol index,Symbol length,Symbol test) {
  return chain(set_select_membership(index,length,test),
    proof_congruence(boolean.And,proof_refl(set_in(index,length)),fol_evaluate(index,test)));
}

/* The selected subset is empty exactly when every index fails the test.
 * The count-to-cardinality law is the only connection to numeric replay. */
static Theorem absent(const FitCount *p,Symbol formula) {
  Symbol z=boolean.False,body=row_body(p,X,Y),length=unary(p->len,X);
  Symbol selected=set_select(length,body);
  ThmBody target=view(formula,equality_axioms.Eq);
  Symbol zero=target.x,all=target.y,i=fol_witness(all,false),member=set_in(i,length);
  Symbol fitting=get_thm(fol_evaluate(i,body))->f,local=both(zero,member),hyp=both(local,fitting);
  Theorem count=counted(p,X,Y,hyp);
  Symbol value=view(get_thm(count)->y,equality_axioms.Eq).x;
  Theorem equals_zero=fol_align_conclusion(logic_extract(hyp,zero),eq_value(value,z));
  Theorem empty=use(cardinal_zero_empty(p->s,selected),logic_eq_transitive(logic_eq_symmetry(count),equals_zero));
  Theorem selected_i=fol_rewrite_reverse(bool_implications_conjoin(logic_extract(hyp,member),
    logic_extract(hyp,fitting)),at_selected(i,length,body));
  Theorem impossible=fol_eq_rewrite_bounded(selected_i,logic_eq_argument(sets.In,empty,i,true),NULL);
  Symbol in_empty=set_in(i,z);
  impossible=fol_align_conclusion(impossible,in_empty);
  Theorem negative=logic_from_truth(hyp,proof_symm(chain(
    proof_diagonal_congruence(boolean.Not,set_empty(i)),bool_evaluate(no(z)))));
  Theorem refuted=logic_refute(impossible,fol_align_conclusion(negative,no(in_empty)));
  Theorem double_negative=proof_symm(proof_equation(proof_instantiate(boolean.involution,fitting,Y)));
  Theorem not_both=chain(bool_implies_not_and(local,no(fitting)),proof_diagonal_congruence(boolean.Not,
    proof_congruence(boolean.And,proof_refl(local),double_negative)));
  Theorem point=proof_as_application(chain(refuted,proof_symm(not_both)),boolean.Impl,local,no(fitting));
  Theorem forward=fol_all_intro(all,logic_curry(point));

  i=set_subset_witness(selected,z);
  Symbol inside=set_in(i,selected),g=both(all,inside);
  Theorem testimony=fol_rewrite(logic_extract(g,inside),at_selected(i,length,body));
  Theorem disorder=apply(fol_all_eliminate(logic_extract(g,all),i),logic_and_left(testimony));
  Theorem fitted=logic_and_right(testimony);
  disorder=fol_align_conclusion(disorder,no(get_thm(fitted)->y));
  Theorem none=logic_contradiction(fitted,disorder,set_in(i,z));
  Theorem subset=set_subset_intro(selected,z,logic_curry(none));
  Theorem reverse_subset=logic_from_truth(all,proof_equation(set_empty_subset(selected)));
  empty=fol_rewrite(bool_implications_conjoin(subset,reverse_subset),set_extensionality(selected,z));
  Theorem size=fol_object_congruence(empty,unary(p->card,context.Bvar0));
  size=logic_eq_transitive(size,logic_from_truth(all,cardinal_truth(p->s,"cardinality-empty",X,Y)));
  Theorem backward=fol_align_conclusion(logic_eq_transitive(counted(p,X,Y,all),size),zero);
  return logic_close(logic_equivalence(logic_from_truth(boolean.True,proof_equation(forward)),
    logic_from_truth(boolean.True,proof_equation(backward))));
}

static Theorem singleton(const FitCount *p) {
  Symbol z=boolean.False,word=term(p->cons,X,z),data=pair(word,Y);
  Symbol body=row_body(p,word,Y);
  Theorem length=list_equation(p->s,"list-cons-length",X,z);
  Theorem nil=list_equation(p->s,"list-length-empty",X,Y);
  length=chain(length,proof_diagonal_congruence(p->next,nil));
  Theorem nz=four_color_structural_law(p->s,"nat-normal-zero",unary(p->normal,z),z);
  Theorem successor=chain(opened(p->next,z,z),proof_diagonal_congruence(p->succ,nz));
  length=chain(length,successor);
  Theorem first=equation(logic_close(counted(p,word,Y,boolean.True)));
  first=chain(first,proof_diagonal_congruence(p->card,proof_congruence(p->select,length,proof_refl(body))));
  Theorem step=cardinal_truth(p->s,"natural-filter-successor",z,body);
  step=equation(logic_close(use(step,nat_zero(p,boolean.True))));
  Theorem base=proof_diagonal_congruence(p->card,set_select_empty(body));
  base=chain(base,equation(cardinal_truth(p->s,"cardinality-empty",X,Y)));
  Theorem test=fol_value(z,body);
  test=chain(test,opened(p->row,z,data));
  Theorem head=four_color_structural_law(p->s,"at-head",term(p->at,term(p->cons,X,Y),z),X);
  head=proof_equation(proof_template_instantiate(head,X,z));
  test=chain(test,proof_congruence(p->fit,head,proof_refl(Y)));
  Theorem result=proof_congruence(conditional.Ite,test,
    proof_congruence(boolean.Pair,proof_diagonal_congruence(p->next,base),base));
  result=chain(first,chain(step,result));
  Symbol natural_one=unary(p->next,z),expected=ite(term(p->fit,X,Y),natural_one,z);
  return proof_equation(eq_introduce(chain(result,fol_equal(get_thm(result)->f,expected))));
}

static Theorem count_natural(const FitCount *p) {
  Symbol end=unary(p->len,X),test=row_body(p,X,Y);
  const DefinitionChallenge *c=arithmetic_challenge("to-nat-identity");
  Theorem normal=require_arithmetic_theorem(p->s,c);
  normal=chain(proof_equation(normal),opened(definition_require(p->s,&c->recipe),X,Y));
  normal=proof_equation(proof_template_instantiate(normal,end,Y));
  Theorem number=logic_from_truth(boolean.True,list_truth(p->s,"list-length-natural",X,Y));
  Theorem end_fixed=equation(logic_close(use(normal,number)));
  Theorem select=proof_congruence(p->select,end_fixed,proof_refl(test));
  Theorem values=chain(proof_diagonal_congruence(p->card,select),
    proof_symm(equation(logic_close(counted(p,X,Y,boolean.True)))));
  Theorem valid=proof_equation(cardinal_truth(p->s,"natural-filter-valid",end,test));
  return chain(valid,proof_diagonal_congruence(p->natural,values));
}

Theorem four_color_local_fit_count_theorem(DefinitionState *s,const char *name,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  bool concat=!strcmp(name,"local-fit-count-concat");
  if(concat||!strcmp(name,"local-fit-count-cons")) {
    ThmBody endpoints=view(get_thm(opened(target,X,Y))->f,equality_axioms.Eq);
    Theorem t=four_color_fit_count_constructor(s,concat,endpoints.x,endpoints.y);
    return theory_scratch_return(mark,eq_introduce(t));
  }
  if(!strcmp(name,"local-fit-count-empty")) {
    Symbol count=four_color_local_bound_require(s,LB_FIT_COUNT),zero=boolean.False;
    Theorem nil=list_equation(s,"list-length-empty",X,Y);
    Theorem length=proof_congruence(count,nil,proof_refl(pair(zero,Y)));
    Theorem value=four_color_structural_law(s,"1-fit-zero",get_thm(length)->f,zero);
    return theory_scratch_return(mark,eq_introduce(chain(length,value)));
  }
  FitCount p={s,require_list_length(s),require_list_cons(s),require_successor(s),require_natural_successor(s),
    require_to_nat(s),require_natural(s),require_select(s),require_cardinality(s),four_color_structure_require(s,SC_AT),
    four_color_local_bound_require(s,LB_FIT_COUNT),four_color_local_bound_require(s,LB_FIT_ROW),
    four_color_parts_require(s,PT_FIT)};
  (void)four_color_finitary_fact(s,"local-fit-count-cardinality",X,Y);
  (void)cardinal_truth(s,"cardinality-empty",X,Y);
  (void)list_truth(s,"list-length-natural",X,Y);
  bool single=!strcmp(name,"local-fit-count-singleton"),natural=!strcmp(name,"local-fit-count-natural");
  theory_require(single||natural||!strcmp(name,"local-fit-count-zero"),"unknown local fitting count theorem");
  if(single) {
    (void)cardinal_truth(s,"natural-filter-successor",X,Y);
    (void)list_truth(s,"list-cons-length",X,Y);
    (void)list_truth(s,"list-length-empty",X,Y);
  } else if(natural) {
    (void)cardinal_truth(s,"natural-filter-valid",X,Y);
    (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
  } else (void)cardinal_zero_empty(s,X);
  FolOperator ops[]={{p.len,0,1},{p.cons,0,2},{p.succ,0,1},{p.next,0,1},{p.normal,0,1},{p.natural,0,1},
    {p.select,2,2},{p.card,0,1},{p.at,0,2},{p.count,0,2},{p.row,0,2},{p.fit,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(folds)/sizeof(*folds),ops);
  Theorem result=single?singleton(&p):natural?count_natural(&p):absent(&p,get_thm(opened(target,X,Y))->f);
  fol_operators_end(folds,sizeof(folds)/sizeof(*folds));
  return theory_scratch_return(mark,result);
}
