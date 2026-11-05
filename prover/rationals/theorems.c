#include <string.h>
#include "prover/rationals/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/sets/context.h"
#include "prover/core/setup.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include "prover/logic/ite-rewrite.h"

static DefinitionState *state;
static Symbol and(Symbol a,Symbol b) { return term(boolean.And,a,b); }
static Symbol un(Symbol f,Symbol a) { return unary(f,a); }
static ThmBody app(Symbol s,Symbol f) {
  if (s==f) return (ThmBody){s,f,X,theory_node(f).unary?X:Y};
  Theorem d=theory_node(s).definition;
  theory_require(d && get_thm(d)->f==f,"rational application shape");return *get_thm(d);
}
static Theorem opened(Symbol f,Symbol x,Symbol y) {
  ScratchMark mark=theory_scratch_mark();Theorem def=theory_node(f).definition;
  theory_require(def!=0,"rational definition");ThmBody d=*get_thm(def);
  Theorem a=proof_substitute(d.x,x,y),b=d.x==d.y?a:proof_substitute(d.y,x,y);
  Theorem applied=proof_app(d.f,get_thm(a)->out,get_thm(b)->out),result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(def,a,b,applied,result),"rational definition expansion");
  return theory_scratch_return(mark,proof_equation_symm(result));
}
static Theorem positive_exact(Theorem t) {
  t=proof_equation(t);ThmBody eq=app(get_thm(t)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(t,equality_axioms.Eq,eq.x,eq.y));
}
static Theorem guarded_exact(Symbol guard,Theorem equality) {
  return logic_from_truth(guard,proof_equation(eq_introduce(equality)));
}
static Theorem reflexive(Symbol guard,Symbol a) { return logic_from_truth(guard,proof_equation(eq_reflexive(a))); }
static Theorem matched(Theorem t,Symbol target) {
  return get_thm(t)->y==target ? t : logic_rewrite(t,fol_equal(get_thm(t)->y,target));
}
static Theorem use(Theorem law,Theorem premise) {
  return bool_implication_transitive(matched(premise,get_thm(law)->x),law);
}
static Theorem argument_schema(Symbol op,Symbol a,Symbol b,Symbol fixed) {
  return fol_object_congruence(logic_assume(eq_value(a,b)),term(op,context.Bvar0,ctx_lift(fixed)));
}
static Theorem argument(Symbol op,Theorem equal,Symbol fixed) {
  ThmBody d=app(get_thm(equal)->y,equality_axioms.Eq);
  const ProofRecipe recipe={.name="rational library first argument.v1",.arity=3,.parameter=op,.derive_for=argument_schema};
  return use(proof_recipe_apply(&recipe,d.x,d.y,fixed),equal);
}
static Theorem folded_argument_schema(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;FolFold fold;fol_fold_begin(&fold,op);
  Theorem result=fol_object_congruence(logic_assume(eq_value(a,b)),un(op,context.Bvar0));
  fol_fold_end(&fold);return result;
}
static Theorem folded_argument(Symbol op,Theorem equal) {
  ThmBody d=app(get_thm(equal)->y,equality_axioms.Eq);
  const ProofRecipe recipe={.name="rational folded unary congruence.v1",.arity=3,.parameter=op,.derive_for=folded_argument_schema};
  return use(proof_recipe_apply(&recipe,d.x,d.y,Y),equal);
}
static Theorem folded_binary_first_schema(Symbol op,Symbol a,Symbol b,Symbol fixed) {
  FolFold fold;fol_fold_begin(&fold,op);
  Theorem result=fol_object_congruence(logic_assume(eq_value(a,b)),term(op,context.Bvar0,ctx_lift(fixed)));
  fol_fold_end(&fold);return result;
}
static Theorem folded_binary_second_schema(Symbol op,Symbol a,Symbol b,Symbol fixed) {
  FolFold fold;fol_fold_begin(&fold,op);
  Theorem result=fol_object_congruence(logic_assume(eq_value(a,b)),term(op,ctx_lift(fixed),context.Bvar0));
  fol_fold_end(&fold);return result;
}
static Theorem folded_binary_argument(Symbol op,Theorem equal,Symbol fixed,bool second) {
  ThmBody d=app(get_thm(equal)->y,equality_axioms.Eq);
  const ProofRecipe recipe={.name=second?"rational folded binary second.v1":"rational folded binary first.v1",
    .arity=3,.parameter=op,.derive_for=second?folded_binary_second_schema:folded_binary_first_schema};
  return use(proof_recipe_apply(&recipe,d.x,d.y,fixed),equal);
}
static Theorem arithmetic_fact(const char *name,Symbol x,Symbol y,Symbol target) {
  const DefinitionChallenge *challenge=arithmetic_challenge(name);
  theory_require(challenge!=NULL,"rational arithmetic dependency");
  Theorem law=require_arithmetic_theorem(state,challenge);
  law=proof_equation(proof_instantiate(law,x,y));
  return proof_trans(law,fol_equal(get_thm(law)->f,target));
}
static Theorem set_fact(const char *name,Symbol x,Symbol y,Symbol target) {
  const SetTheoryChallenge *challenge=set_theory_challenge(name);
  theory_require(challenge!=NULL,"rational set dependency");
  Theorem law=require_set_theory_theorem(state,challenge);
  law=proof_equation(proof_instantiate(law,x,y));
  return proof_trans(law,fol_equal(get_thm(law)->f,target));
}
static Theorem rational_fact(const char *name,Symbol x,Symbol y,Symbol target) {
  const DefinitionChallenge *challenge=rational_challenge(name);
  theory_require(challenge!=NULL,"rational theorem dependency");
  Theorem law=require_rational_theorem(state,challenge);
  law=proof_equation(proof_instantiate(law,x,y));
  return proof_trans(law,fol_equal(get_thm(law)->f,target));
}
static Theorem rational_ite_case(Symbol operation,Symbol x,Symbol y,bool yes);
#include "pairs.inc"
#include "equivalence.inc"
#include "normalization.inc"
static Theorem rational_pair_one(void) {
  Symbol code=require_rational_pair(state),one=boolean.True;
  Symbol raw=ite(eq_value(one,one),X,term(require_kuratowski_pair(state),X,one));
  Theorem expansion=fol_equal(term(code,X,one),raw);
  Theorem selected=ite_rewrite(proof_equation(eq_reflexive(one)),proof_refl(X),proof_refl(term(require_kuratowski_pair(state),X,one)));
  selected=proof_trans(proof_symm(selected),ite_true(X,term(require_kuratowski_pair(state),X,one)));
  return eq_introduce(proof_trans(expansion,selected));
}
static Theorem rational_valid_part(bool roundtrip) {
  Symbol valid=un(require_rational_pair_valid(state),X);
  Symbol numerator=un(require_rational_numerator(state),X),denominator=un(require_rational_denominator(state),X);
  Symbol integer=un(require_integer(state),numerator),positive=un(require_positive_natural(state),denominator);
  Symbol code=term(require_rational_pair(state),numerator,denominator);
  Symbol raw=and(integer,and(positive,eq_value(X,code)));
  Theorem result;
  if (roundtrip) result=logic_eq_symmetry(logic_extract(raw,eq_value(X,code)));
  else result=bool_implications_conjoin(logic_extract(raw,integer),logic_extract(raw,positive));
  return logic_change_guard(result,proof_symm(fol_equal(valid,raw)));
}
static Theorem rational_equivalent_reflexive(void) {
  Symbol valid=un(require_rational_pair_valid(state),X);
  Symbol numerator=un(require_rational_numerator(state),X),denominator=un(require_rational_denominator(state),X);
  Symbol cross=term(require_integer_mul(state),numerator,denominator);
  Theorem value=bool_implications_conjoin(logic_assume(valid),logic_assume(valid));
  value=bool_implications_conjoin(value,logic_from_truth(valid,proof_equation(eq_reflexive(cross))));
  value=matched(value,un(require_rational_equivalent(state),X));
  return proof_equation(value);
}
static Theorem rational_equivalent_symmetric(void) {
  Symbol equivalent=require_rational_equivalent(state),valid=require_rational_pair_valid(state);
  Symbol numerator=require_rational_numerator(state),denominator=require_rational_denominator(state);
  Symbol multiply=require_integer_mul(state);
  Symbol vx=un(valid,X),vy=un(valid,Y);
  Symbol a=term(multiply,un(numerator,X),un(denominator,Y));
  Symbol b=term(multiply,un(numerator,Y),un(denominator,X));
  Symbol left=term(equivalent,X,Y),right=term(equivalent,Y,X);
  Symbol raw_left=and(and(vx,vy),eq_value(a,b)),raw_right=and(and(vy,vx),eq_value(b,a));
  Theorem expand_left=fol_equal(left,raw_left),expand_right=fol_equal(right,raw_right);
  Theorem swap_valid=proof_equation(proof_instantiate(boolean.commutative,vx,vy));
  Theorem swap=proof_congruence(boolean.And,swap_valid,eq_symmetric_values(a,b));
  return proof_trans(proof_trans(expand_left,swap),proof_symm(expand_right));
}

static Theorem derive(const char *name) {
  if (!strcmp(name,"kuratowski-injective")) return eq_introduce(pair_injective(boolean.P0,boolean.P1,un(boolean.P0,Y),un(boolean.P1,Y)));
  if (!strcmp(name,"kuratowski-unpair")) return eq_introduce(pair_decode(X,Y));
  if (!strcmp(name,"kuratowski-not-natural")) return proof_equation(pair_not_natural(X,Y));
  if (!strcmp(name,"kuratowski-not-integer")) return pair_not_integer(X,Y);
  if (!strcmp(name,"rat-pair-unpair")) return rational_pair_unpair(X,Y);
  if (!strcmp(name,"rat-pair-injective")) return proof_equation(rational_pair_injective());
  if (!strcmp(name,"rat-pair-valid")) return proof_equation(rational_pair_validity());
  if (!strcmp(name,"rat-pair-one")) return rational_pair_one();
  if (!strcmp(name,"rat-pair-components")) return rational_valid_part(false);
  if (!strcmp(name,"rat-pair-roundtrip")) return rational_valid_part(true);
  if (!strcmp(name,"rat-equivalent-reflexive")) return rational_equivalent_reflexive();
  if (!strcmp(name,"rat-equivalent-symmetric")) return eq_introduce(rational_equivalent_symmetric());
  if (!strcmp(name,"rat-equivalent-transitive")) return rational_equivalent_transitive();
  if (!strcmp(name,"rat-least-denominator-positive")) return rational_least_denominator_positive();
  if (!strcmp(name,"to-rat-identity")) return proof_equation(rational_ite_case(require_to_rat(state),X,X,true));
  if (!strcmp(name,"to-rat-outside")) return proof_equation(rational_ite_case(require_to_rat(state),X,X,false));
  if (!strcmp(name,"build-rat-invalid-denominator")) return proof_equation(rational_ite_case(require_build_rat(state),X,Y,false));
  theory_require(false,"unimplemented rational proof");return 0;
}
bool rational_proof_available(const DefinitionChallenge *c) {
  return c && (!strcmp(c->name,"kuratowski-injective") || !strcmp(c->name,"kuratowski-unpair") || !strcmp(c->name,"kuratowski-not-natural") || !strcmp(c->name,"kuratowski-not-integer") || !strcmp(c->name,"rat-pair-unpair") || !strcmp(c->name,"rat-pair-injective") || !strcmp(c->name,"rat-pair-valid") || !strcmp(c->name,"rat-pair-one") || !strcmp(c->name,"rat-pair-components") || !strcmp(c->name,"rat-pair-roundtrip") || !strcmp(c->name,"rat-equivalent-reflexive") || !strcmp(c->name,"rat-equivalent-symmetric") || !strcmp(c->name,"rat-equivalent-transitive") || !strcmp(c->name,"rat-least-denominator-positive") || !strcmp(c->name,"to-rat-identity") || !strcmp(c->name,"to-rat-outside") || !strcmp(c->name,"build-rat-invalid-denominator"));
}
typedef struct { DefinitionState *state;const DefinitionChallenge *challenge;Symbol symbol; } Request;
static Theorem build(void *data) {
  Request *r=data;state=r->state;
  static bool prepared;
  if (!prepared) { axioms_prove_metadata();prepared=true; }
  proof_profile_enter(r->challenge->name);
  Theorem proof=proof_equation(derive(r->challenge->name));
  Theorem statement=opened(r->symbol,X,Y);
  proof=proof_trans(proof,fol_equal(get_thm(proof)->f,get_thm(statement)->f));
  proof=proof_trans(proof,proof_symm(statement));proof_profile_leave();return proof;
}
Theorem require_rational_theorem(DefinitionState *s,const DefinitionChallenge *c) {
  theory_require(rational_proof_available(c),"rational proof not implemented");
  Request r={s,c,definition_require(s,&c->recipe)};
  char key[160];int n=snprintf(key,sizeof(key),"theorem.rational.%s.v1",c->name);
  theory_require(n>0 && (size_t)n<sizeof(key),"rational theorem identifier");
  return lemma_require(key,(ThmBody){boolean.True,r.symbol,X,Y},build,&r);
}
