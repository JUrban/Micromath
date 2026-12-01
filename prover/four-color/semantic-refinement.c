/* Semantic refinement changes the admissible observation set. Count and
 * charge relations are applied pointwise at a single common observation. */
#include <string.h>
#include "internal.h"
#include "semantic-refinement.h"
#include "definitions/arithmetic.h"
#include "definitions/four-color/semantic-bound.h"
#include "definitions/four-color/structure.h"
#include "definitions/lists.h"

typedef struct {
  Symbol allows, refines, upper, lower, equivalent, lt;
} Refines;

static Symbol p0(Symbol x) { return unary(boolean.P0,x); }
static Symbol p1(Symbol x) { return unary(boolean.P1,x); }
static Symbol pair(Symbol a,Symbol b) { return term(boolean.Pair,a,b); }

static Theorem apply(Theorem rule,Theorem claim) {
  ThmBody implication=view(get_thm(rule)->y,boolean.Impl);
  return logic_apply(rule,fol_align_conclusion(claim,implication.x));
}

static Theorem at(Symbol operation,Symbol x,Symbol y,Symbol value,Theorem theorem,Theorem premise) {
  theorem=fol_rewrite(theorem,opened(operation,x,y));
  return apply(fol_all_eliminate(theorem,value),premise);
}

static ThmBody evaluated(Symbol all,Symbol witness) {
  Theorem at_witness=fol_evaluate(witness,fol_body(all,false));
  return view(get_thm(at_witness)->f,boolean.Impl);
}

/* Move the guarded equality of two count values through a count inequality. */
static Theorem upper_rewrite(const Refines *r,Theorem upper,Theorem same) {
  ThmBody negative=view(get_thm(upper)->y,boolean.Not),lt=view(negative.x,r->lt);
  Symbol body=unary(boolean.Not,term(r->lt,ctx_lift(lt.x),context.Bvar0));
  Theorem replace=fol_object_congruence(logic_eq_symmetry(same),body);
  return fol_eq_rewrite_bounded(upper,replace,NULL);
}

static Theorem composition(const Refines *r,const char *name,ThmBody rule) {
  Symbol op,x,y;
  bool transitive=!strcmp(name,"semantic-refine-transitive");
  bool identity=!strcmp(name,"semantic-count-identity");
  bool equality=!strcmp(name,"semantic-count-refine");
  bool upper_eq=!strcmp(name,"semantic-upper-equivalent");
  if(transitive)op=r->refines;
  else if(identity||equality)op=r->equivalent;
  else op=!strcmp(name,"semantic-lower-refine")?r->lower:r->upper;
  ThmBody goal=view(rule.y,op);x=goal.x;y=goal.y;
  Symbol all=get_thm(opened(op,x,y))->f;
  Symbol observation=fol_witness(all,false);
  ThmBody point=evaluated(all,observation);
  Symbol local=both(rule.x,point.x);
  Theorem assumptions=logic_extract(local,rule.x),allowed=logic_extract(local,point.x),proved;
  if(identity) {
    ThmBody same=view(point.y,equality_axioms.Eq);
    Theorem eq=proof_equation(eq_introduce(fol_equal(same.x,same.y)));
    proved=logic_from_truth(local,eq);
  } else if(transitive) {
    Symbol middle=p0(Y);
    Theorem earlier=at(op,middle,y,observation,logic_and_right(assumptions),allowed);
    proved=at(op,x,middle,observation,logic_and_left(assumptions),earlier);
  } else if(upper_eq) {
    Symbol residual=p0(p1(Y));
    Theorem same=at(r->equivalent,x,pair(p0(Y),residual),observation,logic_and_left(assumptions),allowed);
    Theorem upper=at(op,x,pair(residual,p1(p1(Y))),observation,logic_and_right(assumptions),allowed);
    proved=upper_rewrite(r,upper,same);
  } else if(equality) {
    Symbol old=p0(X),original=p0(Y),before=p0(p1(Y)),after=p1(p1(Y));
    Theorem earlier=at(r->refines,old,x,observation,logic_and_left(assumptions),allowed);
    Theorem facts=logic_and_right(assumptions);
    Theorem previous=at(op,old,pair(original,before),observation,logic_and_left(facts),earlier);
    Theorem current=at(op,x,pair(before,after),observation,logic_and_right(facts),allowed);
    proved=logic_eq_transitive(previous,current);
  } else {
    Theorem earlier=at(r->refines,X,x,observation,logic_and_left(assumptions),allowed);
    proved=at(op,X,y,observation,logic_and_right(assumptions),earlier);
  }
  proved=fol_align_conclusion(proved,point.y);
  proved=fol_all_intro(all,logic_curry(proved));
  return fol_rewrite_reverse(proved,opened(op,x,y));
}

bool four_color_semantic_refinement_available(const char *name) {
  return !strcmp(name,"semantic-refine-transitive")||!strcmp(name,"semantic-upper-refine")||
    !strcmp(name,"semantic-lower-refine")||!strcmp(name,"semantic-count-identity")||
    !strcmp(name,"semantic-count-refine")||!strcmp(name,"semantic-upper-equivalent");
}

Theorem four_color_semantic_refinement(DefinitionState *s,const char *name,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  Refines r={require_local_state_allows(s),require_local_state_refines(s),require_local_count_upper(s),
    require_local_count_lower(s),require_local_count_equivalent(s),four_color_structure_require(s,SC_LT)};
  FolOperator ops[]={{r.allows,0,2},{r.refines,0,2},{r.upper,0,2},{r.lower,0,2},{r.equivalent,0,2},
    {require_list_length(s),0,1},{require_to_nat(s),0,1},{r.lt,0,2},
    {four_color_local_bound_require(s,LB_FIT_COUNT),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(folds)/sizeof(*folds),ops);
  Symbol formula=get_thm(opened(target,X,Y))->f;
  bool identity=!strcmp(name,"semantic-count-identity");
  ThmBody rule=identity?(ThmBody){.x=boolean.True,.y=formula}:view(formula,boolean.Impl);
  Theorem result=composition(&r,name,rule);
  if(identity)result=logic_close(result);
  fol_operators_end(folds,sizeof(folds)/sizeof(*folds));
  return theory_scratch_return(mark,result);
}
