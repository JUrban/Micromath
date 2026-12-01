/* Exclusions restrict observations by the image of their list. The count
 * representation still preserves multiplicities for charge tables. */
#include <string.h>
#include "internal.h"
#include "semantic-exclusions.h"
#include "definitions/four-color/semantic-bound.h"
#include "definitions/four-color/structure.h"
#include "definitions/functions.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/sets/algebra.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"

typedef struct {
  DefinitionState *s;
  Symbol at,len,nat,norm,list,image,cons,lt,count,row,fit,covers,allows,refines,upper,lower;
} Exclusions;

static Symbol p0(Symbol a) { return unary(boolean.P0,a); }
static Symbol p1(Symbol a) { return unary(boolean.P1,a); }
static Symbol pair(Symbol a,Symbol b) { return term(boolean.Pair,a,b); }
static Symbol no(Symbol a) { return unary(boolean.Not,a); }

static Theorem chain(Theorem a,Theorem b) {
  ThmBody x=*get_thm(a),y=*get_thm(b);
  if(x.f!=y.out)a=proof_trans(a,fol_equal(x.f,y.out));
  return proof_trans(a,b);
}
static Theorem exact(Theorem truth) {
  truth=proof_equation(truth);ThmBody t=view(get_thm(truth)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(truth,equality_axioms.Eq,t.x,t.y));
}
static Theorem under(Symbol guard,Theorem equality) {
  return logic_from_truth(guard,proof_equation(eq_introduce(equality)));
}
static Theorem use(Theorem law,Theorem premise) {
  law=proof_equation(law);ThmBody t=view(get_thm(law)->f,boolean.Impl);
  return bool_implication_transitive(fol_align_conclusion(premise,t.x),
    proof_as_application(law,boolean.Impl,t.x,t.y));
}
static Theorem apply(Theorem law,Theorem premise) {
  return fol_apply_bounded(law,premise,NULL);
}
static Theorem named(const Exclusions *e,const char *name,Symbol a,Symbol b,bool arithmetic) {
  const DefinitionChallenge *q=arithmetic?arithmetic_challenge(name):set_theory_challenge(name);
  Theorem t=arithmetic?require_arithmetic_theorem(e->s,q):require_set_theory_theorem(e->s,q);
  t=chain(proof_equation(t),opened(definition_require(e->s,&q->recipe),X,Y));
  return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem fact(const Exclusions *e,const char *name,Symbol a,Symbol b) {
  return proof_equation(four_color_finitary_fact(e->s,name,a,b));
}
static Symbol image_of(const Exclusions *e,Symbol list) {
  return unary(e->image,unary(e->list,list));
}
static Theorem length_natural(const Exclusions *e,Symbol list,Symbol guard) {
  Theorem t=logic_from_truth(guard,list_truth(e->s,"list-length-natural",list,Y));
  return fol_align_conclusion(t,unary(e->nat,unary(e->len,list)));
}
static Theorem normalize(const Exclusions *e,Symbol a,Theorem natural) {
  return use(named(e,"to-nat-identity",a,Y,true),natural);
}
static Theorem subset_value(Symbol a,Symbol b,Symbol value,Theorem subset,Theorem member) {
  return apply(use(set_subset_eliminate(value,a,b),subset),member);
}

static Theorem index_lookup(const Exclusions *e,Symbol list,Symbol index,Theorem member) {
  Symbol length=unary(e->len,list),g=get_thm(member)->x;
  Theorem number=length_natural(e,list,g);
  Theorem natural=use(named(e,"nat-member",length,index,false),bool_implications_conjoin(number,member));
  return four_color_bounded_value(e->s,list,index,natural,member);
}
static Theorem index_value(const Exclusions *e,Symbol list,Symbol value,Theorem member,Symbol *index) {
  Theorem found=list_range_witness(e->s,list,value,member,index);
  Theorem bounded=logic_and_left(found),lookup=index_lookup(e,list,*index,bounded);
  Theorem equal=logic_and_right(found);
  ThmBody actual=view(get_thm(lookup)->y,equality_axioms.Eq);
  equal=fol_align_conclusion(equal,eq_value(value,actual.y));
  equal=logic_eq_transitive(equal,logic_eq_symmetry(lookup));
  return bool_implications_conjoin(bounded,equal);
}
static Theorem indexed_member(const Exclusions *e,Symbol list,Symbol index,Theorem bound) {
  Symbol g=get_thm(bound)->x,normal=unary(e->list,list);
  Theorem lookup=index_lookup(e,list,index,bound);
  Theorem valid=logic_from_truth(g,list_truth(e->s,"to-list-valid",list,Y));
  Theorem n=list_equation(e->s,"list-length-normalized",list,Y);
  Theorem inside=fol_rewrite_reverse(bound,proof_congruence(sets.In,proof_refl(index),n));
  Theorem member=list_index_range(e->s,normal,index,valid,inside);
  return fol_eq_rewrite_bounded(member,logic_eq_argument(sets.In,logic_eq_symmetry(lookup),image_of(e,list),false),NULL);
}

static Theorem occurrence(const Exclusions *e,Symbol list,Symbol value) {
  return exact(fact(e,"structure-occurrence-membership",list,value));
}

/* An indexed coverage test means inclusion of the smaller exclusion image. */
static Theorem coverage_image(const Exclusions *e,Symbol formula) {
  ThmBody eq=view(formula,equality_axioms.Eq);
  Symbol cover=eq.x,subset=eq.y,a=image_of(e,Y),b=image_of(e,X);
  Theorem definition=opened(e->covers,X,Y);
  Symbol all=get_thm(definition)->f,value=set_subset_witness(a,b),member=set_in(value,a);
  Symbol g=both(cover,member),index;
  Theorem located=index_value(e,Y,value,logic_extract(g,member),&index);
  Symbol box=term(e->at,Y,index);
  Theorem q=fol_rewrite(logic_extract(g,cover),definition);
  Theorem positive=apply(fol_all_eliminate(q,index),logic_and_left(located));
  Theorem present=fol_rewrite(positive,occurrence(e,X,box));
  present=fol_eq_rewrite_bounded(present,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(located)),b,false),NULL);
  Theorem forward=set_subset_intro(a,b,logic_curry(present));

  index=fol_witness(all,false);box=term(e->at,Y,index);
  Symbol inside=set_in(index,unary(e->len,Y)),h=both(subset,inside);
  Theorem found=indexed_member(e,Y,index,logic_extract(h,inside));
  Theorem included=subset_value(a,b,box,logic_extract(h,subset),found);
  Theorem nonzero=fol_rewrite_reverse(included,occurrence(e,X,box));
  Theorem backward=fol_rewrite_reverse(fol_all_intro(all,logic_curry(nonzero)),definition);
  forward=fol_align_conclusion(forward,subset);
  return logic_close(logic_equivalence(logic_from_truth(boolean.True,proof_equation(forward)),
    logic_from_truth(boolean.True,proof_equation(backward))));
}

/* A zero count also gives a bounded negative fact for every box object
 * in the image, independent of which occurrence supplies it. */
static Theorem no_fit_image(const Exclusions *e,Symbol formula) {
  ThmBody eq=view(formula,equality_axioms.Eq);
  Symbol zero=eq.x,all=eq.y,img=image_of(e,X);
  Theorem no_rows=exact(fact(e,"local-fit-count-zero",X,Y));
  Symbol z=fol_witness(all,false),member=set_in(z,img),g=both(zero,member),index;
  Theorem found=index_value(e,X,z,logic_extract(g,member),&index);
  Theorem q=fol_rewrite(logic_extract(g,zero),no_rows);
  Theorem missing=apply(fol_all_eliminate(q,index),logic_and_left(found));
  Symbol row=term(e->row,index,pair(X,Y));
  Theorem row_fit=opened(e->row,index,pair(X,Y));
  bool raw=fol_match(get_thm(missing)->y,no(row))!=0;
  if(!raw)row_fit=proof_congruence(conditional.Ite,row_fit,proof_refl(pair(boolean.True,boolean.False)));
  missing=fol_rewrite(missing,proof_diagonal_congruence(boolean.Not,row_fit));
  Symbol replaced=term(e->fit,context.Bvar0,ctx_lift(Y));
  if(!raw)replaced=ite(replaced,boolean.True,boolean.False);
  Theorem replace=fol_object_congruence(logic_eq_symmetry(logic_and_right(found)),no(replaced));
  missing=fol_eq_rewrite_bounded(missing,replace,NULL);
  Theorem forward=fol_all_intro(all,logic_curry(missing));

  Symbol indices=get_thm(no_rows)->f;
  index=fol_witness(indices,false);
  Symbol inside=set_in(index,unary(e->len,X)),local=both(all,inside),item=term(e->at,X,index);
  Theorem in_image=indexed_member(e,X,index,logic_extract(local,inside));
  Theorem absent=apply(fol_all_eliminate(logic_extract(local,all),item),in_image);
  row_fit=opened(e->row,index,pair(X,Y));
  if(!fol_match(get_thm(absent)->y,no(get_thm(row_fit)->f)))
    row_fit=proof_congruence(conditional.Ite,row_fit,proof_refl(pair(boolean.True,boolean.False)));
  absent=fol_rewrite_reverse(absent,proof_diagonal_congruence(boolean.Not,row_fit));
  Theorem backward=fol_rewrite_reverse(fol_all_intro(indices,logic_curry(absent)),no_rows);
  backward=fol_align_conclusion(backward,zero);
  return logic_close(logic_equivalence(logic_from_truth(boolean.True,proof_equation(forward)),
    logic_from_truth(boolean.True,proof_equation(backward))));
}

static Theorem coverage(const Exclusions *e,const char *name,Symbol formula) {
  Symbol z=boolean.False,g=boolean.True,y;
  bool cons=!strcmp(name,"semantic-exclusions-cons"),empty=!strcmp(name,"semantic-exclusions-empty");
  Theorem goal;
  if(!cons) {
    y=empty?z:X;
    Symbol img=image_of(e,X);
    if(empty) {
      Theorem nil=four_color_empty_list_image(e->s,g);
      goal=logic_from_truth(g,proof_equation(set_empty_subset(img)));
      goal=fol_eq_rewrite_bounded(goal,fol_object_congruence(logic_eq_symmetry(nil),
        set_subset(context.Bvar0,ctx_lift(img))),NULL);
    } else goal=logic_from_truth(g,proof_equation(set_subset_reflexive(img)));
  } else {
    ThmBody rule=view(formula,boolean.Impl);
    Symbol head=p0(Y),tail=p0(p1(Y)),index=p1(p1(Y)),img=image_of(e,X),tail_image=image_of(e,tail);
    g=rule.x;y=term(e->cons,head,tail);
    Theorem given=logic_assume(g),more=logic_and_right(given);
    Theorem bounded=fol_rewrite(logic_and_left(given),opened(e->lt,index,unary(e->len,X)));
    Theorem length=normalize(e,unary(e->len,X),length_natural(e,X,g));
    bounded=fol_eq_rewrite_bounded(bounded,logic_eq_argument(sets.In,length,index,true),NULL);
    Theorem present=indexed_member(e,X,index,bounded);
    present=fol_eq_rewrite_bounded(present,logic_eq_argument(sets.In,logic_and_left(more),img,false),NULL);
    Theorem head_subset=use(set_singleton_subset_member(head,img),present);
    Theorem tail_subset=fol_rewrite(logic_and_right(more),exact(fact(e,"local-exclusions-cover-image",X,tail)));
    Symbol singleton=set_singleton(head),joined=set_union2(singleton,tail_image);
    goal=use(set_union_subset(singleton,tail_image,img),bool_implications_conjoin(head_subset,tail_subset));
    Theorem valid=logic_from_truth(g,list_truth(e->s,"list-cons-valid",head,tail));
    Theorem normal=use(list_truth(e->s,"to-list-identity",y,Y),valid);
    Theorem as_image=fol_object_congruence(normal,unary(e->image,context.Bvar0));
    as_image=logic_eq_transitive(as_image,under(g,list_cons_image(e->s,head,tail)));
    as_image=fol_align_conclusion(as_image,eq_value(image_of(e,y),joined));
    goal=fol_eq_rewrite_bounded(goal,fol_object_congruence(logic_eq_symmetry(as_image),
      set_subset(context.Bvar0,ctx_lift(img))),NULL);
  }
  goal=fol_rewrite_reverse(goal,exact(fact(e,"local-exclusions-cover-image",X,y)));
  return cons?goal:logic_close(goal);
}

static Theorem allow_round(const Exclusions *e,Symbol state,Symbol obs) {
  Theorem definition=opened(e->allows,state,obs);
  ThmBody parts=view(get_thm(definition)->f,boolean.And),tail=view(parts.y,boolean.And);
  Theorem fit=exact(fact(e,"part-fit-rows",p0(state),obs));
  Theorem meaning=proof_congruence(boolean.And,proof_refl(parts.x),
    proof_congruence(boolean.And,fit,proof_refl(tail.y)));
  meaning=chain(definition,meaning);
  return chain(meaning,proof_symm(logic_round_result(meaning)));
}
static Theorem allow_read(const Exclusions *e,Symbol state,Symbol obs,Theorem allowed) {
  Theorem body=opened(e->allows,state,obs);
  if(!fol_match(get_thm(allowed)->y,get_thm(body)->out))
    allowed=fol_rewrite_reverse(allowed,allow_round(e,state,obs));
  return fol_rewrite(allowed,body);
}
static Theorem allow_from(const Exclusions *e,Symbol state,Symbol obs,Theorem parts,Symbol expected) {
  Theorem allowed=fol_rewrite_reverse(parts,opened(e->allows,state,obs));
  if(!fol_match(get_thm(allowed)->y,expected))allowed=fol_rewrite(allowed,allow_round(e,state,obs));
  return fol_align_conclusion(allowed,expected);
}

static Theorem absence_subset(const Exclusions *e,Symbol a,Symbol b,Symbol obs,
                               Theorem subset,Theorem absent) {
  Symbol g=get_thm(absent)->x,img_a=image_of(e,a),img_b=image_of(e,b);
  Theorem law_a=exact(fact(e,"local-fit-count-zero-image",a,obs)),law_b=exact(fact(e,"local-fit-count-zero-image",b,obs));
  Symbol all=get_thm(law_a)->f,value=fol_witness(all,false),member=set_in(value,img_a),local=both(g,member);
  Theorem inside=subset_value(img_a,img_b,value,logic_weaken(local,subset),logic_extract(local,member));
  Theorem more=fol_rewrite(logic_weaken(local,absent),law_b);
  Theorem missing=apply(fol_all_eliminate(more,value),inside);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(missing)),law_a);
}

static Theorem refine_state(const Exclusions *e,const char *name,Symbol formula) {
  bool contains=!strcmp(name,"semantic-refine-contained");
  bool meets=!strcmp(name,"semantic-refine-meet");
  ThmBody rule=contains?view(formula,boolean.Impl):(ThmBody){.x=boolean.True,.y=formula};
  ThmBody target=view(rule.y,e->refines);
  Symbol older=target.x,next=target.y,old_box=p0(older),old_ex=p1(older);
  Symbol new_box=contains||meets?p0(next):old_box;
  Symbol new_ex=contains?p1(next):meets?old_ex:term(e->cons,Y,old_ex);
  Theorem name_def=opened(e->refines,older,next);
  Symbol all=get_thm(name_def)->f,obs=fol_witness(all,false);
  ThmBody point=view(get_thm(fol_evaluate(obs,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=both(rule.x,point.x);
  Theorem conditions=allow_read(e,next,obs,logic_extract(g,point.x));
  Theorem length=logic_and_left(conditions),tail=logic_and_right(conditions);
  Theorem fit=logic_and_left(tail),absent=logic_and_right(tail),subset;
  if(meets) {
    ThmBody at=view(get_thm(length)->y,equality_axioms.Eq);
    Theorem shape=logic_from_truth(g,fact(e,"part-fit-meet-shape",old_box,Y));
    Theorem width=fol_align_conclusion(logic_and_right(shape),eq_value(at.y,unary(e->len,old_box)));
    length=logic_eq_transitive(length,width);
    fit=use(fact(e,"part-fit-meet-left",pair(old_box,Y),obs),fit);
    subset=0;
  } else if(contains) {
    Theorem given=logic_extract(g,rule.x),rest=logic_and_right(given);
    Theorem declared=logic_and_left(given);
    declared=fol_align_conclusion(declared,eq_value(unary(e->len,old_box),view(get_thm(length)->y,equality_axioms.Eq).y));
    length=logic_eq_transitive(length,logic_eq_symmetry(declared));
    fit=use(fact(e,"part-fit-subset",pair(new_box,old_box),obs),bool_implications_conjoin(logic_and_left(rest),fit));
    subset=fol_rewrite(logic_and_right(rest),exact(fact(e,"local-exclusions-cover-image",new_ex,old_ex)));
  } else {
    Symbol old_image=image_of(e,old_ex),head=set_singleton(Y);
    subset=logic_from_truth(g,proof_equation(set_union_inclusion(head,old_image,true)));
    Theorem valid=logic_from_truth(g,list_truth(e->s,"list-cons-valid",Y,old_ex));
    Theorem normal=use(list_truth(e->s,"to-list-identity",new_ex,Y),valid);
    Theorem image=logic_eq_transitive(fol_object_congruence(normal,unary(e->image,context.Bvar0)),
      under(g,list_cons_image(e->s,Y,old_ex)));
    subset=fol_eq_rewrite_bounded(subset,fol_object_congruence(logic_eq_symmetry(image),
      set_subset(ctx_lift(old_image),context.Bvar0)),NULL);
  }
  Theorem zero=meets?absent:absence_subset(e,old_ex,new_ex,obs,subset,absent);
  Theorem old=allow_from(e,older,obs,bool_implications_conjoin(length,bool_implications_conjoin(fit,zero)),point.y);
  Theorem result=fol_rewrite_reverse(fol_all_intro(all,logic_curry(old)),name_def);
  return contains?result:logic_close(result);
}

static Theorem add_exclusions(const Exclusions *e,const char *name,Symbol formula) {
  Symbol op=!strcmp(name,"semantic-upper-exclusions")?e->upper:e->lower;
  ThmBody rule=view(formula,boolean.Impl),out=view(rule.y,op);
  Theorem def=opened(op,out.x,out.y);
  Symbol all=get_thm(def)->f,obs=fol_witness(all,false);
  ThmBody point=view(get_thm(fol_evaluate(obs,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=both(rule.x,point.x),empty=pair(p0(X),boolean.False);
  Theorem state=allow_read(e,X,obs,logic_extract(g,point.x));
  Theorem zero=logic_from_truth(g,fact(e,"local-fit-count-empty",X,obs));
  Theorem fields=bool_implications_conjoin(logic_and_left(state),
    bool_implications_conjoin(logic_and_left(logic_and_right(state)),zero));
  Theorem previous=fol_rewrite(logic_extract(g,rule.x),opened(op,empty,Y));
  Theorem at=fol_all_eliminate(previous,obs);
  Theorem allowed=allow_from(e,empty,obs,fields,view(get_thm(at)->y,boolean.Impl).x);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(apply(at,allowed))),def);
}

bool four_color_semantic_exclusions_available(const char *name) {
  return !strcmp(name,"semantic-exclusions-empty")||!strcmp(name,"semantic-exclusions-same")||
    !strcmp(name,"semantic-exclusions-cons")||!strcmp(name,"semantic-refine-contained")||
    !strcmp(name,"semantic-refine-exclusion")||!strcmp(name,"semantic-refine-meet")||!strcmp(name,"semantic-upper-exclusions")||
    !strcmp(name,"semantic-lower-exclusions");
}

Theorem four_color_semantic_exclusions(DefinitionState *s,const char *name,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  Exclusions e={s,four_color_structure_require(s,SC_AT),require_list_length(s),require_natural(s),require_to_nat(s),
    require_to_list(s),require_function_image(s),require_list_cons(s),four_color_structure_require(s,SC_LT),
    four_color_local_bound_require(s,LB_FIT_COUNT),four_color_local_bound_require(s,LB_FIT_ROW),
    four_color_parts_require(s,PT_FIT),require_local_exclusions_cover(s),require_local_state_allows(s),
    require_local_state_refines(s),require_local_count_upper(s),require_local_count_lower(s)};
  bool raw_coverage=!strcmp(name,"local-exclusions-cover-image"),raw_absent=!strcmp(name,"local-fit-count-zero-image");
  bool is_cover=!strncmp(name,"semantic-exclusions-",20),is_refine=!strncmp(name,"semantic-refine-",16);
  bool meets=!strcmp(name,"semantic-refine-meet");
  if(raw_coverage)(void)fact(&e,"structure-occurrence-membership",X,Y);
  if(raw_absent)(void)fact(&e,"local-fit-count-zero",X,Y);
  if(is_cover||!strcmp(name,"semantic-refine-contained"))(void)fact(&e,"local-exclusions-cover-image",X,Y);
  if(is_refine&&!meets) {
    (void)fact(&e,"local-fit-count-zero-image",X,Y);
    if(!strcmp(name,"semantic-refine-contained"))(void)fact(&e,"part-fit-subset",X,Y);
  }
  if(meets) {
    (void)fact(&e,"part-fit-meet-shape",X,Y);
    (void)fact(&e,"part-fit-meet-left",X,Y);
  }
  if(!raw_coverage&&!raw_absent&&!is_cover&&!is_refine)(void)fact(&e,"local-fit-count-empty",X,Y);
  if(!raw_coverage&&!raw_absent&&!is_cover)(void)fact(&e,"part-fit-rows",X,Y);
  if(!strcmp(name,"semantic-exclusions-cons")||!strcmp(name,"semantic-refine-exclusion"))(void)list_cons_image(s,X,Y);
  (void)named(&e,"to-nat-identity",X,Y,true);
  (void)named(&e,"nat-member",X,Y,false);
  (void)list_truth(s,"list-length-natural",X,Y);
  FolOperator ops[]={{e.len,0,1},{e.nat,0,1},{e.norm,0,1},{e.list,0,1},{e.image,0,1},{e.cons,0,2},
    {e.lt,0,2},{e.at,0,2},{e.count,0,2},{e.row,0,2},{e.fit,0,2},{e.covers,0,2},
    {e.allows,0,2},{e.refines,0,2},{e.upper,0,2},{e.lower,0,2},{require_graph_apply(s),0,2},
    {four_color_structure_require(s,SC_COUNT),0,2},{four_color_local_bound_require(s,LB_MEET),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(folds)/sizeof(*folds),ops);
  Symbol formula=get_thm(opened(target,X,Y))->f;
  Theorem result=raw_coverage?coverage_image(&e,formula):raw_absent?no_fit_image(&e,formula):
    is_cover?coverage(&e,name,formula):is_refine?refine_state(&e,name,formula):add_exclusions(&e,name,formula);
  fol_operators_end(folds,sizeof(folds)/sizeof(*folds));
  return theory_scratch_return(mark,result);
}
