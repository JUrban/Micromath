#include <string.h>
#include <stdlib.h>
#include <gmp.h>
#include "prover/rationals/theorems.h"
#include "prover/rationals/calculation.h"
#include "definitions/numerals.h"
#include "prover/arithmetic/theorems.h"
#include "prover/arithmetic/numerals.h"
#include "prover/sets/theorems.h"
#include "prover/sets/pairs.h"
#include "prover/sets/context.h"
#include "prover/core/setup.h"
#include "prover/core/library.h"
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
  const ProofRecipe recipe={.library=true,.name="rational library first argument.v1",.arity=3,.parameter=op,.derive_for=argument_schema};
  return use(proof_recipe_apply(&recipe,d.x,d.y,fixed),equal);
}
static Theorem folded_argument_schema(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;FolFold fold;fol_fold_begin(&fold,op);
  Theorem result=fol_object_congruence(logic_assume(eq_value(a,b)),un(op,context.Bvar0));
  fol_fold_end(&fold);return result;
}
static Theorem folded_argument(Symbol op,Theorem equal) {
  ThmBody d=app(get_thm(equal)->y,equality_axioms.Eq);
  const ProofRecipe recipe={.library=true,.name="rational folded unary congruence.v1",.arity=3,.parameter=op,.derive_for=folded_argument_schema};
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
  const ProofRecipe recipe={.library=true,.name=second?"rational folded binary second.v1":"rational folded binary first.v1",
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
static Theorem rational_rule(const char *name,Symbol x,Symbol y) {
  Symbol challenge=definition_require(state,&rational_challenge(name)->recipe);
  Symbol statement=get_thm(opened(challenge,x,y))->f;
  ThmBody implication=app(statement,boolean.Impl);
  return proof_as_application(rational_fact(name,x,y,statement),boolean.Impl,implication.x,implication.y);
}
/* For large symbolic arguments, instantiate the proved formula itself rather
 * than reopening an applied challenge with the lazy matcher. */
static Theorem rational_template_fact(const char *name,Symbol x,Symbol y) {
  const DefinitionChallenge *c=rational_challenge(name);
  Symbol symbol=definition_require(state,&c->recipe);
  Theorem t=proof_equation(require_rational_theorem(state,c));
  t=proof_trans(t,proof_equation(theory_node(symbol).definition));
  return proof_equation(proof_template_instantiate(t,x,y));
}
static Theorem rational_template_rule(const char *name,Symbol x,Symbol y) {
  Theorem t=rational_template_fact(name,x,y);
  ThmBody d=app(get_thm(t)->f,boolean.Impl);
  return proof_as_application(t,boolean.Impl,d.x,d.y);
}
static Theorem rational_guarded_chain(Theorem first,Theorem second);
static Theorem rational_ite_case(Symbol operation,Symbol x,Symbol y,bool yes);
static Theorem rational_chain(Theorem,Theorem);
#include "pairs.inc"
#include "equivalence.inc"
#include "normalization.inc"
#include "operations.inc"
#include "integers.inc"
#include "totalization.inc"
#include "identities.inc"
#include "associativity.inc"
#include "negation.inc"
#include "distributivity.inc"
#include "reciprocal.inc"
#include "multiplicative.inc"
#include "integer-compatibility.inc"
#include "positive-part.inc"
#include "fractions.inc"
#include "lattice.inc"
#include "order.inc"
#include "calculation.inc"
#include "interval.inc"
#include "density.inc"
#include "bounds.inc"
#include "signed-product.inc"
#include "archimedean.inc"
#include "progressions.inc"
#include "relative-gap.inc"
#include "examples.inc"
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

/* One catalog drives dispatch and the --list availability report. */
#define RATIONAL_PROOFS(M) \
  M("kuratowski-unpair",eq_introduce(pair_decode(X,Y))) \
  M("kuratowski-injective",eq_introduce(pair_injective(boolean.P0,boolean.P1,un(boolean.P0,Y),un(boolean.P1,Y)))) \
  M("kuratowski-not-natural",proof_equation(pair_not_natural(X,Y))) \
  M("kuratowski-not-integer",pair_not_integer(X,Y)) \
  M("rat-pair-one",rational_pair_one()) \
  M("rat-pair-unpair",rational_pair_unpair(X,Y)) \
  M("rat-pair-injective",proof_equation(rational_pair_injective())) \
  M("rat-pair-valid",proof_equation(rational_pair_validity())) \
  M("rat-pair-roundtrip",rational_valid_part(true)) \
  M("rat-pair-components",rational_valid_part(false)) \
  M("rat-equivalent-reflexive",rational_equivalent_reflexive()) \
  M("rat-equivalent-symmetric",eq_introduce(rational_equivalent_symmetric())) \
  M("rat-equivalent-transitive",rational_equivalent_transitive()) \
  M("rat-pair-add-assoc",rational_raw_associative(true)) \
  M("rat-pair-mul-assoc",rational_raw_associative(false)) \
  M("rat-pair-neg-valid",rational_raw_neg_valid()) \
  M("rat-pair-neg-congruence",rational_raw_neg_congruence()) \
  M("rat-pair-neg-normalize",rational_raw_neg_normalize()) \
  M("rat-pair-add-neg",rational_raw_add_neg()) \
  M("rat-pair-neg-involution",rational_raw_neg_involution()) \
  M("rat-pair-distributive",rational_raw_distributive()) \
  M("rat-pair-inv-valid",rational_inverse_valid()) \
  M("rat-pair-mul-inv",rational_raw_mul_inv()) \
  M("rat-pair-pos-valid",rational_raw_pos_valid()) \
  M("rat-pair-pos-congruence",rational_raw_pos_congruence()) \
  M("rat-pair-pos-normalize",rational_raw_pos_normalize()) \
  M("rat-pair-pos-idempotent",rational_raw_pos_idempotent()) \
  M("rat-add-raw",rational_public_raw(true)) \
  M("rat-mul-raw",rational_public_raw(false)) \
  M("rat-pair-add-valid",rational_raw_valid(true)) \
  M("rat-pair-add-congruence",rational_raw_congruence(true)) \
  M("rat-pair-add-normalize",rational_raw_normalize(true)) \
  M("rat-pair-mul-valid",rational_raw_valid(false)) \
  M("rat-pair-mul-congruence",rational_raw_congruence(false)) \
  M("rat-pair-mul-normalize",rational_raw_normalize(false)) \
  M("rat-least-denominator-positive",rational_least_denominator_positive()) \
  M("rat-normalize-equivalent",rational_normalize_equivalent()) \
  M("rat-normalize-minimal",rational_normalize_minimal()) \
  M("rat-normalize-unique",rational_normalize_unique()) \
  M("rat-normalize-idempotent",rational_normalize_idempotent()) \
  M("rat-normalize-closed",rational_normalize_closed()) \
  M("rational-minimal",rational_canonical_minimal()) \
  M("rational-unique",rational_canonical_unique()) \
  M("rational-integer",rational_integer()) \
  M("to-rat-closed",rational_to_closed()) \
  M("to-rat-identity",proof_equation(rational_ite_case(require_to_rat(state),X,X,true))) \
  M("to-rat-outside",proof_equation(rational_ite_case(require_to_rat(state),X,X,false))) \
  M("to-rat-idempotent",rational_to_idempotent()) \
  M("to-rat-integer",rational_to_integer()) \
  M("rat-neg-closed",rational_neg_closed()) \
  M("rat-neg-normalize",rational_public_normalize(require_rational_neg(state),false)) \
  M("rat-add-closed",rational_public_closed(true)) \
  M("rat-add-normalize",rational_public_normalize(require_rational_add(state),true)) \
  M("rat-sub-closed",rational_sub_closed()) \
  M("rat-sub-normalize",rational_sub_normalize()) \
  M("rat-mul-closed",rational_public_closed(false)) \
  M("rat-mul-normalize",rational_public_normalize(require_rational_mul(state),true)) \
  M("rat-inv-closed",rational_inv_closed()) \
  M("rat-inv-normalize",rational_public_normalize(require_rational_inv(state),false)) \
  M("rat-div-closed",rational_div_closed()) \
  M("rat-div-normalize",rational_div_normalize()) \
  M("rat-pos-closed",rational_pos_closed()) \
  M("rat-pos-normalize",rational_public_normalize(require_rational_pos(state),false)) \
  M("rat-min-closed",rational_definition_closed(require_rational_min(state),require_rational_sub(state),"rat-sub-closed")) \
  M("rat-min-normalize",rational_public_normalize(require_rational_min(state),true)) \
  M("rat-max-closed",rational_definition_closed(require_rational_max(state),require_rational_neg(state),"rat-neg-closed")) \
  M("rat-max-normalize",rational_max_normalize()) \
  M("rat-add-zero",rational_unit(false)) \
  M("rat-add-comm",rational_public_commutative(true)) \
  M("rat-add-assoc",rational_public_associative(true)) \
  M("rat-add-neg",rational_add_neg()) \
  M("rat-neg-involution",rational_neg_involution()) \
  M("rat-neg-add",rational_neg_add()) \
  M("rat-sub-self",rational_sub_self()) \
  M("rat-sub-add",rational_sub_add()) \
  M("rat-mul-zero",rational_multiply_zero()) \
  M("rat-mul-one",rational_unit(true)) \
  M("rat-mul-comm",rational_public_commutative(false)) \
  M("rat-mul-assoc",rational_public_associative(false)) \
  M("rat-distributive",rational_distributive()) \
  M("rat-unit-nonzero",rational_unit_nonzero()) \
  M("rat-inverse-unique",rational_inverse_unique()) \
  M("rat-max-cases",rational_max_cases()) \
  M("rat-nonnegative-nonzero-positive",rational_nonnegative_nonzero_positive()) \
  M("rat-positive-product",rational_order_positive_product()) \
  M("rat-less-integer",rational_integer_comparison(true)) \
  M("rat-le-integer",rational_integer_comparison(false)) \
  M("rat-positive-natural-bound",rational_positive_natural_bound()) \
  M("rat-natural-successor",rational_natural_successor()) \
  M("rat-progression-successor",rational_progression_successor()) \
  M("rat-progression-bound",rational_progression_bound()) \
  M("rat-relative-gap",relative_gap()) \
  M("rat-natural-bound",rational_natural_bound()) \
  M("rat-natural-upper",rational_natural_upper()) \
  M("rat-numerator-product",rational_numerator_product()) \
  M("rat-signed-product",rational_signed_product()) \
  M("rat-product-dense",rational_product_dense()) \
  M("rat-add-dense",rational_add_dense()) \
  M("rat-positive-add",rational_positive_sum()) \
  M("rat-positive-scale",rational_strict_positive_scaling()) \
  M("rat-inv-neg",rational_inverse_negated()) \
  M("rat-less-le-transitive",rational_mixed_transitive(true)) \
  M("rat-le-less-transitive",rational_mixed_transitive(false)) \
  M("rat-inv-strict-antitone",rational_inverse_strict_antitone()) \
  M("rat-inv-positive",rational_inverse_positive()) \
  M("rat-inv-antitone",rational_inverse_antitone()) \
  M("rat-inv-zero",rational_inverse_zero()) \
  M("rat-inv-involution",rational_inverse_involution()) \
  M("rat-inv-mul",rational_inverse_product()) \
  M("rat-mul-inv",rational_mul_inv()) \
  M("rat-div-self",rational_div_self()) \
  M("rat-div-zero",rational_divide_zero()) \
  M("rat-pos-idempotent",rational_pos_idempotent()) \
  M("rat-pos-decompose",rational_fraction_transfer("rat-pos-decompose","int-positive-part-decomposition",1)) \
  M("rat-pos-disjoint",rational_fraction_transfer("rat-pos-disjoint","positive-disjoint",1)) \
  M("rat-pos-add",rational_fraction_transfer("rat-pos-add","positive-sum",2)) \
  M("rat-pos-nonnegative",rational_pos_nonnegative()) \
  M("rat-min-idempotent",rational_min_idempotent()) \
  M("rat-min-cases",rational_min_cases()) \
  M("rat-le-reflexive",rational_le_reflexive()) \
  M("rat-le-total",rational_le_total()) \
  M("rat-le-antisymmetric",rational_le_antisymmetric()) \
  M("rat-le-transitive",rational_le_transitive()) \
  M("rat-le-translate",rational_le_translate()) \
  M("rat-le-add",rational_le_add()) \
  M("rat-le-scale",rational_le_scale()) \
  M("rat-less-le",rational_less_le()) \
  M("rat-mul-cancel",rational_mul_cancel()) \
  M("rat-less-add",rational_less_add()) \
  M("rat-less-scale",rational_less_scale()) \
  M("rat-eq-order",rational_eq_order()) \
  M("rat-less-translate",rational_less_translate()) \
  M("rat-le-difference",rational_order_difference(false)) \
  M("rat-less-difference",rational_order_difference(true)) \
  M("rat-less-transitive",rational_less_transitive()) \
  M("rat-predecessor-less",rational_predecessor_less()) \
  M("rat-midpoint-closed",rational_definition_closed(require_rational_midpoint(state),require_rational_mul(state),"rat-mul-closed")) \
  M("rat-midpoint-double",rational_midpoint_double()) \
  M("rat-midpoint-between",rational_midpoint_between()) \
  M("rat-less-irreflexive",rational_less_irreflexive()) \
  M("rat-min-comm",rational_fraction_transfer("rat-min-comm","int-min-comm",2)) \
  M("rat-min-assoc",rational_fraction_transfer("rat-min-assoc","int-min-assoc",3)) \
  M("rat-min-absorption",rational_fraction_transfer("rat-min-absorption","int-min-absorption",2)) \
  M("rat-min-translate",rational_fraction_transfer("rat-min-translate","int-min-translate",3)) \
  M("rat-max-idempotent",rational_max_idempotent()) \
  M("rat-max-comm",rational_max_commutative()) \
  M("rat-max-assoc",rational_max_associative()) \
  M("rat-max-absorption",rational_max_absorption()) \
  M("rat-max-translate",rational_max_translate()) \
  M("rat-min-mul-nonnegative",rational_fraction_transfer("rat-min-mul-nonnegative","minimum-positive-scale",3)) \
  M("rat-add-integer",rational_integer_primitive(0)) \
  M("rat-sub-integer",rational_integer_subtract()) \
  M("rat-mul-integer",rational_integer_primitive(1)) \
  M("rat-min-integer",rational_integer_minimum()) \
  M("rat-max-integer",rational_integer_maximum()) \
  M("rat-neg-integer",rational_integer_primitive(2)) \
  M("rat-pos-integer",rational_integer_primitive(3)) \
  M("rat-half-add",rational_half_add()) \
  M("rat-reduce-one",rational_reduce_one())

static Theorem derive(const char *name) {
#define PROVE(n,expression) if (!strcmp(name,n)) return (expression);
  RATIONAL_PROOFS(PROVE)
#undef PROVE
  theory_require(false,"unimplemented rational proof");return 0;
}
bool rational_proof_available(const DefinitionChallenge *c) {
  if(!c) return false;
#define AVAILABLE(n,expression) if (!strcmp(c->name,n)) return true;
  RATIONAL_PROOFS(AVAILABLE)
#undef AVAILABLE
  return false;
}
#undef RATIONAL_PROOFS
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
  char key[160];int n=snprintf(key,sizeof(key),"theorem.rational.%s%s",c->name,strrchr(c->recipe.key,'.'));
  theory_require(n>0 && (size_t)n<sizeof(key),"rational theorem identifier");
  return lemma_require(key,(ThmBody){boolean.True,r.symbol,X,Y},build,&r);
}

Theorem rational_open(DefinitionState *s,Symbol operation,Symbol x,Symbol y) {
  state=s;return opened(operation,x,y);
}
Theorem rational_truth(DefinitionState *s,const char *name,Symbol x,Symbol y) {
  state=s;const DefinitionChallenge *c=rational_challenge(name);theory_require(c!=NULL,"known rational truth");
  Symbol challenge=definition_require(s,&c->recipe);Symbol body=get_thm(opened(challenge,x,y))->f;
  return rational_fact(name,x,y,body);
}
Theorem rational_equation(DefinitionState *s,const char *name,Symbol x,Symbol y) {
  state=s;theory_require(rational_challenge(name)!=NULL,"known rational equality");
  return rational_exact(name,x,y);
}
Theorem rational_implication(DefinitionState *s,const char *name,Symbol x,Symbol y) {
  state=s;theory_require(rational_challenge(name)!=NULL,"known rational implication");
  return rational_rule(name,x,y);
}
Theorem rational_operation_normalized(DefinitionState *s,Symbol op,Symbol x,Symbol y) {
  state=s;
  static const struct { Symbol (*get)(DefinitionState *);const char *law; } operations[]={
    {require_rational_add,"rat-add-closed"},{require_rational_sub,"rat-sub-closed"},
    {require_rational_mul,"rat-mul-closed"},{require_rational_div,"rat-div-closed"},
    {require_rational_neg,"rat-neg-closed"},{require_rational_inv,"rat-inv-closed"},
    {require_rational_pos,"rat-pos-closed"},{require_rational_min,"rat-min-closed"},
    {require_rational_max,"rat-max-closed"}
  };
  for (size_t i=0;i<sizeof(operations)/sizeof(*operations);++i)
    if (op==operations[i].get(s)) return rational_closed_identity(operations[i].law,op,x,y);
  theory_require(false,"known normalized rational operation");return 0;
}

static Theorem add_negative_sum_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol add=require_rational_add(state),neg=require_rational_neg(state),nb=un(neg,b);
  Theorem t=proof_congruence(add,proof_refl(a),rational_exact("rat-neg-add",a,b));
  t=rational_chain(t,proof_symm(rational_exact("rat-add-assoc",term(boolean.Pair,a,un(neg,a)),nb)));
  t=rational_chain(t,proof_congruence(add,rational_exact("rat-add-neg",a,a),proof_refl(nb)));
  t=rational_chain(t,rational_exact("rat-add-comm",boolean.False,nb));
  t=rational_chain(t,rational_exact("rat-add-zero",nb,nb));
  return rational_chain(t,rational_closed_identity("rat-neg-closed",neg,b,b));
}
Theorem rational_add_negative_sum(DefinitionState *definitions,Symbol a,Symbol b) {
  state=definitions;
  proof_recipes_add_constructor(require_rational_add(state));
  proof_recipes_add_constructor(require_rational_neg(state));
  const ProofRecipe recipe={.library=true,.name="rational addition cancels negated sum.v1",.arity=2,.equation=true,.derive=add_negative_sum_schema};
  return proof_recipe_apply(&recipe,a,b,Y);
}
/* An exact zero sum determines the additive inverse. This form consumes an
 * existing kernel equation directly, without introducing a Boolean guard. */
static Theorem inverse_from_sum(Symbol a,Symbol b,Theorem zero) {
  Symbol add=require_rational_add(state),neg=require_rational_neg(state),na=un(neg,a);
  Theorem t=rational_chain(rational_exact("rat-add-zero",na,na),rational_closed_identity("rat-neg-closed",neg,a,a));
  t=proof_symm(t);
  t=rational_chain(t,proof_congruence(add,proof_refl(na),proof_symm(zero)));
  t=rational_chain(t,proof_symm(rational_exact("rat-add-assoc",term(boolean.Pair,na,a),b)));
  Theorem cancel=rational_chain(rational_exact("rat-add-comm",na,a),rational_exact("rat-add-neg",a,a));
  t=rational_chain(t,proof_congruence(add,cancel,proof_refl(b)));
  t=rational_chain(t,rational_exact("rat-add-comm",boolean.False,b));
  return rational_chain(t,rational_exact("rat-add-zero",b,b));
}
static Theorem negative_product(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol add=require_rational_add(state),mul=require_rational_mul(state),neg=require_rational_neg(state);
  Symbol na=un(neg,a),left=term(mul,a,b),right=term(mul,na,b);
  Theorem zero=proof_congruence(add,rational_exact("rat-mul-comm",a,b),rational_exact("rat-mul-comm",na,b));
  zero=rational_chain(zero,proof_symm(rational_exact("rat-distributive",term(boolean.Pair,b,a),na)));
  zero=rational_chain(zero,proof_congruence(mul,proof_refl(b),rational_exact("rat-add-neg",a,a)));
  zero=rational_chain(zero,rational_exact("rat-mul-zero",b,b));
  Theorem t=inverse_from_sum(left,right,zero);
  return rational_chain(t,rational_closed_identity("rat-mul-closed",mul,na,b));
}
Theorem rational_negative_product(DefinitionState *s,Symbol a,Symbol b) {
  state=s;static const ProofRecipe recipe={.library=true,.name="rational negative product.v1",.arity=2,.equation=true,.derive=negative_product};
  return proof_recipe_apply(&recipe,a,b,Y);
}

static Theorem comparison_normalized(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  if(op==require_rational_le(state))return rational_le_normalized(a,b);
  theory_require(op==require_rational_less(state),"rational comparison operator");
  Symbol to=require_to_rat(state);
  Theorem t=opened(op,un(to,a),un(to,b));
  t=rational_chain(t,proof_diagonal_congruence(boolean.Not,rational_le_normalized(b,a)));
  return rational_chain(t,proof_symm(opened(op,a,b)));
}
Theorem rational_comparison_normalized(DefinitionState *s,Symbol op,Symbol a,Symbol b) {
  state=s;proof_recipes_add_constructor(require_to_rat(s));
  const ProofRecipe recipe={.library=true,.name="rational comparison normalization.v1",.arity=2,
    .equation=true,.parameter=op,.derive_for=comparison_normalized};
  return proof_recipe_apply(&recipe,a,b,Y);
}

Theorem rational_less_subtract(DefinitionState *s,Symbol a,Symbol b,Symbol c) {
  state=s;
  const ProofRecipe recipe={.library=true,.name="rational strict subtraction transfer.v1",.arity=3,
    .equation=true,.derive=less_subtract_schema};
  return proof_recipe_apply(&recipe,a,b,c);
}
Theorem rational_comparison_negated(DefinitionState *s,Symbol op,Symbol a,Symbol b) {
  state=s;proof_recipes_add_constructor(require_rational_neg(s));
  const ProofRecipe recipe={.library=true,.name="rational comparison negation.v1",.arity=2,
    .equation=true,.parameter=op,.derive_for=comparison_negated};
  return proof_recipe_apply(&recipe,a,b,Y);
}
static Theorem comparison_normalize_first(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol to=require_to_rat(state);
  Theorem t=proof_symm(rational_comparison_normalized(state,op,un(to,a),b));
  t=rational_chain(t,proof_congruence(op,rational_exact("to-rat-idempotent",a,a),proof_refl(un(to,b))));
  return rational_chain(t,rational_comparison_normalized(state,op,a,b));
}
Theorem rational_comparison_normalize_first(DefinitionState *s,Symbol op,Symbol a,Symbol b) {
  state=s;proof_recipes_add_constructor(require_to_rat(s));
  const ProofRecipe recipe={.library=true,.name="rational comparison normalize first.v1",.arity=2,
    .equation=true,.parameter=op,.derive_for=comparison_normalize_first};
  return proof_recipe_apply(&recipe,a,b,Y);
}
static Theorem comparison_negative_swap(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol neg=require_rational_neg(state);
  Theorem t=proof_symm(rational_comparison_negated(state,op,a,un(neg,b)));
  t=rational_chain(t,proof_congruence(op,rational_exact("rat-neg-involution",b,b),proof_refl(un(neg,a))));
  return rational_chain(t,rational_comparison_normalize_first(state,op,b,un(neg,a)));
}
Theorem rational_comparison_negative_swap(DefinitionState *s,Symbol op,Symbol a,Symbol b) {
  state=s;proof_recipes_add_constructor(require_rational_neg(s));
  const ProofRecipe recipe={.library=true,.name="rational comparison negative swap.v1",.arity=2,
    .equation=true,.parameter=op,.derive_for=comparison_negative_swap};
  return proof_recipe_apply(&recipe,a,b,Y);
}
Theorem rational_maximum_zero(DefinitionState *s,Symbol a) {
  state=s;
  const ProofRecipe recipe={.library=true,.name="rational maximum zero.v1",.arity=1,
    .equation=true,.derive=maximum_zero_schema};
  return proof_recipe_apply(&recipe,a,Y,Y);
}

Theorem rational_positive_part_upper(DefinitionState *s,Symbol a) {
  state=s;const ProofRecipe r={.library=true,.name="rational positive part upper.v1",.arity=1,.derive=positive_part_upper_schema};
  return proof_recipe_apply(&r,a,Y,Y);
}
Theorem rational_scale_nonnegative(DefinitionState *s,Symbol a,Symbol b,Symbol c,Theorem order,Theorem nonnegative) {
  state=s;const ProofRecipe r={.library=true,.name="rational nonnegative scaling.v1",.arity=3,.derive=scale_nonnegative_schema};
  return use(proof_recipe_apply(&r,a,b,c),bool_implications_conjoin(order,nonnegative));
}
Theorem rational_product_upper(DefinitionState *s,Symbol a,Symbol b,Symbol u,Symbol v,Theorem ua,Theorem vb,Theorem nonnegative_v) {
  state=s;const ProofRecipe r={.library=true,.name="rational product upper bound.v1",.arity=3,.derive=product_upper_schema};
  return use(proof_recipe_apply(&r,term(boolean.Pair,a,b),u,v),bool_implications_conjoin(bool_implications_conjoin(ua,vb),nonnegative_v));
}
Theorem rational_positive_product_nonnegative(DefinitionState *s,Symbol a,Symbol b) {
  state=s;const ProofRecipe r={.library=true,.name="rational positive product nonnegative.v1",.arity=2,.derive=positive_product_nonnegative_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
void rational_prepare_product_bounds(DefinitionState *s) {
  state=s;
  const ProofRecipe bound={.library=true,.name="rational product upper bound.v1",.arity=3,.derive=product_upper_schema};
  const ProofRecipe positive={.library=true,.name="rational positive product nonnegative.v1",.arity=2,.derive=positive_product_nonnegative_schema};
  proof_recipe_library_template(&bound);proof_recipe_library_template(&positive);
}
Theorem rational_positive_part_identity(DefinitionState *s,Symbol a,Theorem nonnegative) {
  state=s;const ProofRecipe r={.library=true,.name="rational nonnegative positive part.v1",.arity=1,.derive=nonnegative_part_schema};
  return use(proof_recipe_apply(&r,a,Y,Y),nonnegative);
}
Theorem rational_positive_part_nonnegative(DefinitionState *s,Symbol a) {
  state=s;return proof_equation(positive_part_nonnegative(a));
}
Theorem rational_positive_nonzero(DefinitionState *s,Symbol a,Theorem positive) {
  state=s;return positive_nonzero(a,positive);
}
Theorem rational_scale_positive(DefinitionState *s,Symbol a,Symbol b,Symbol c,Theorem order,Theorem positive) {
  state=s;return scale_positive(a,b,c,order,positive);
}
static Theorem comparison_normalize_second(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Theorem t=proof_symm(rational_comparison_normalize_first(state,op,a,un(require_to_rat(state),b)));
  return rational_chain(t,rational_comparison_normalized(state,op,a,b));
}
Theorem rational_comparison_normalize_second(DefinitionState *s,Symbol op,Symbol a,Symbol b) {
  state=s;const ProofRecipe r={.library=true,.name="rational comparison normalize second.v1",.arity=2,.equation=true,.parameter=op,.derive_for=comparison_normalize_second};
  return proof_recipe_apply(&r,a,b,Y);
}

Theorem rational_natural_embedding(DefinitionState *s,Theorem natural) {
  DefinitionState *prior=state;state=s;
  Theorem integer=rational_natural_integer(natural);
  Symbol value=app(get_thm(natural)->y,require_natural(state)).x;
  Theorem result=use(rational_template_rule("rational-integer",value,value),integer);
  state=prior;return result;
}

RationalSumApproximation rational_sum_approximate(DefinitionState *s,Symbol a,Symbol b,Symbol z,Theorem below) {
  state=s;Theorem facts=sum_lower(a,b,z,below),types=logic_and_left(facts),bounds=logic_and_right(facts),tail=logic_and_right(bounds);
  return (RationalSumApproximation){sum_lower_first(a,b,z),sum_lower_second(a,b,z),
    logic_and_left(types),logic_and_right(types),logic_and_left(bounds),logic_and_left(tail),logic_and_right(tail)};
}

Theorem rational_maximum_upper(DefinitionState *s,Symbol a,Symbol b) {
  state=s;proof_recipes_add_constructor(require_rational_max(s));proof_recipes_add_constructor(require_rational_le(s));
  const ProofRecipe r={.library=true,.name="rational maximum upper bound.v1",.arity=2,.equation=true,.derive=maximum_upper_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
