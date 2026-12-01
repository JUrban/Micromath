#include "prover/core/library.h"
#include "prover/core/profile.h"
#include "prover/logic/quant.h"
#include "prover/logic/eq.h"
#include "prover/logic/guarded.h"
#include "prover/core/recipes.h"
#include "prover/logic/binder.h"
#include "prover/logic/boolean-prover.h"

Symbol quant_exists(Symbol predicate) { return unary(quantifiers.Exists, predicate); }
Symbol quant_choice(Symbol predicate) { return unary(quantifiers.Choice, predicate); }
Symbol quant_all(Symbol predicate) { return unary(quantifiers.All, predicate); }
Symbol quant_exists_and(Symbol first, Symbol second) {
  return term(quantifiers.ExistsAnd, first, second);
}
Symbol quant_all_implies(Symbol premise, Symbol conclusion) {
  return term(quantifiers.AllImpl, premise, conclusion);
}
static Theorem bounded_duality_derive(Symbol selector,Symbol predicate,Symbol unused) {
  (void)unused;Symbol np=unary(boolean.Not,predicate),imp=term(boolean.Impl,selector,np),
    ni=unary(boolean.Not,imp),ex=quant_exists(ni),args[]={selector,predicate};
  Theorem t=proof_trans(quant_all_implies_definition(selector,np),quant_all_definition(imp));
  t=proof_diagonal_congruence(boolean.Not,t);
  t=proof_trans(t,boolean_equation(unary(boolean.Not,unary(boolean.Not,ex)),ex,1,&ex));
  Theorem body=boolean_equation(ni,term(boolean.And,selector,predicate),2,args);
  t=proof_trans(t,proof_diagonal_congruence(quantifiers.Exists,body));
  return proof_trans(t,proof_symm(quant_exists_and_definition(selector,predicate)));
}
Theorem quant_bounded_duality(Symbol selector,Symbol predicate) {
  static const ProofRecipe r={.library=true,.name="bounded quantifier de Morgan.v1",.arity=2,.equation=true,.derive=bounded_duality_derive};
  return proof_recipe_apply(&r,selector,predicate,Y);
}
static Theorem bounded_all_duality_derive(Symbol selector,Symbol predicate,Symbol unused){
  (void)unused;Symbol imp=term(boolean.Impl,selector,predicate),negative=unary(boolean.Not,predicate),args[]={selector,predicate};
  Theorem t=proof_trans(quant_all_implies_definition(selector,predicate),quant_all_definition(imp));
  Theorem body=boolean_equation(unary(boolean.Not,imp),term(boolean.And,selector,negative),2,args);
  body=proof_diagonal_congruence(quantifiers.Exists,body);
  body=proof_trans(body,proof_symm(quant_exists_and_definition(selector,negative)));
  return proof_trans(t,proof_diagonal_congruence(boolean.Not,body));
}
Theorem quant_bounded_all_duality(Symbol selector,Symbol predicate){
  static const ProofRecipe r={.library=true,.name="bounded universal de Morgan.v1",.arity=2,.equation=true,.derive=bounded_all_duality_derive};
  return proof_recipe_apply(&r,selector,predicate,Y);
}

PROFILE_PROOF(quant_exists_and_definition, (Symbol first, Symbol second), (first, second)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, proof_expand_once(quantifiers.ExistsAnd, first, second));
}

PROFILE_PROOF(quant_all_implies_definition, (Symbol premise, Symbol conclusion), (premise, conclusion)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, proof_expand_once(quantifiers.AllImpl, premise, conclusion));
}

/* Instantiating a schema expands a bare defined symbol such as Let(X,Y)
 * or Iff(X,Y). Fold that expansion so the public theorem keeps its name. */
static Theorem fold_antecedent(Theorem implication, Theorem guard) {
  ScratchMark mark = theory_scratch_mark();
  Symbol consequent = get_thm(implication)->y;
  Theorem same = proof_refl(consequent), truth = proof_refl(boolean.True);
  Theorem result = theory_scratch_reserve(1);
  theory_require(rule_substitute1(implication, guard, same, truth, result),
                 "fold quantified implication antecedent");
  return theory_scratch_return(mark, result);
}

PROFILE_PROOF(quant_exists_intro, (Symbol witness, Symbol predicate), (witness, predicate)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem law = proof_instantiate(quantifiers.introduction, witness, predicate);
  Theorem body = proof_expand(context.Let, witness, predicate);
  Theorem guard = proof_congruence(conditional.RoundBool, body, body);
  guard = proof_trans(proof_symm(ite_round_definition(ctx_let(witness, predicate))), guard);
  return theory_scratch_return(mark, fold_antecedent(law, guard));
}

RECIPE2_AS(quant_choice_equal_body, false) {
  BinderPropagation choice={quantifiers.Choice,quantifiers.choice_context};
  return binder_extensionality(choice,a,b);
}
RECIPE2_AS(quant_all_equal_body, false) {
  return binder_extensionality((BinderPropagation){quantifiers.All,quant_all_context(X,Y)},a,b);
}
RECIPE2_AS(quant_exists_equal_body, false) {
  return binder_extensionality((BinderPropagation){quantifiers.Exists,quant_exists_context(X,Y)},a,b);
}
static Theorem let_round(Symbol w,Symbol body) {
  Theorem result=proof_expand(context.Let,w,ite_round(body));
  result=proof_trans(result,quant_round_compose(body,ctx_extend(w)));
  return proof_trans(result,ite_rewrite(proof_symm(proof_expand(context.Let,w,body)),
                                      proof_refl(boolean.True),proof_refl(boolean.False)));
}
RECIPE3(quant_evaluate_object_equality) {
  ScratchMark mark=theory_scratch_mark();
  Theorem result=ctx_let_congruence(equality_axioms.Eq,a,b,c);
  result=ite_rewrite(result,proof_refl(boolean.True),proof_refl(boolean.False));
  result=proof_trans(result,proof_symm(eq_proposition(ctx_let(a,b),ctx_let(a,c))));
  return theory_scratch_return(mark,result);
}
RECIPE3(quant_evaluate_equality) {
  ScratchMark mark=theory_scratch_mark();
  Theorem result=ctx_let_congruence(equality_axioms.Eq,a,ite_round(b),ite_round(c));
  result=proof_trans(result,proof_congruence(equality_axioms.Eq,let_round(a,b),let_round(a,c)));
  result=ite_rewrite(result,proof_refl(boolean.True),proof_refl(boolean.False));
  result=proof_trans(result,proof_symm(eq_proposition(ite_round(ctx_let(a,b)),ite_round(ctx_let(a,c)))));
  return theory_scratch_return(mark,result);
}
RECIPE2_AS(quant_choice_extensional, false) {
  ScratchMark mark = theory_scratch_mark();
  Symbol first = ite_round(a), second = ite_round(b);
  BinderPropagation choice = { quantifiers.Choice, quantifiers.choice_context };
  Theorem result = binder_extensionality(choice, first, second);
  Theorem body = eq_round_iff(a, b);
  Theorem guard = proof_congruence(quantifiers.All, body, body);
  guard = proof_trans(guard, quant_all_round(term(prover_iff(), a, b)));
  result = logic_change_guard(result, guard);
  Theorem values = proof_congruence(equality_axioms.Eq,
    proof_symm(quant_choice_round(a)), proof_symm(quant_choice_round(b)));
  return theory_scratch_return(mark, logic_rewrite(result, values));
}

Theorem quant_choice_context(Symbol predicate, Symbol env) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark,
    proof_equation(proof_instantiate(quantifiers.choice_context, predicate, env)));
}

Theorem quant_choice_round(Symbol predicate) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = proof_equation(proof_instantiate(quantifiers.choice_round, predicate, Y));
  /* Instantiation expands the defined RoundBool in the axiom body. */
  theory_require(get_thm(result)->out == quant_choice(predicate) &&
                 get_thm(result)->f == quant_choice(ite_round(predicate)),
                 "choice normalization endpoints");
  return theory_scratch_return(mark, result);
}

/* Use p0(X) as the formal body: round(X) itself aliases the named
 * RoundBool constructor, whereas this helper returns expanded ite terms. */
static Theorem quant_exists_round_derive(Symbol a, Symbol unused, Symbol also_unused);
Theorem quant_exists_round(Symbol predicate) {
  static const ProofRecipe recipe = {.library=true,.name="quant_exists_round", .arity=3,
    .equation=true, .derive=quant_exists_round_derive};
  return proof_recipe_apply(&recipe, predicate, Y, Y);
}
static Theorem quant_exists_round_derive(Symbol a, Symbol unused, Symbol also_unused) {
  (void)unused; (void)also_unused;
  ScratchMark mark = theory_scratch_mark();
  Symbol w = quant_choice(a), rounded = ite_round(a);
  Theorem value = proof_congruence(context.Let, proof_symm(quant_choice_round(a)), proof_refl(rounded));
  value = proof_trans(value, proof_expand(context.Let, w, rounded));
  value = proof_trans(value, quant_round_compose(a, ctx_extend(w)));
  value = proof_trans(value, ite_rewrite(proof_symm(proof_expand(context.Let, w, a)),
                                        proof_refl(boolean.True), proof_refl(boolean.False)));
  Theorem result = proof_trans(quant_exists_witness(rounded),
    ite_rewrite(value, proof_refl(boolean.True), proof_refl(boolean.False)));
  result = proof_trans(result, ite_round_idempotent(ctx_let(w, a)));
  return theory_scratch_return(mark, proof_trans(result, proof_symm(quant_exists_witness(a))));
}

/* Use p0(X) as the formal body: round(X) itself aliases the named
 * RoundBool constructor, whereas this helper returns expanded ite terms. */
static Theorem quant_all_round_derive(Symbol a, Symbol unused, Symbol also_unused);
Theorem quant_all_round(Symbol predicate) {
  static const ProofRecipe recipe = {.library=true,.name="quant_all_round", .arity=3,
    .equation=true, .derive=quant_all_round_derive};
  return proof_recipe_apply(&recipe, predicate, Y, Y);
}
static Theorem quant_all_round_derive(Symbol a, Symbol unused, Symbol also_unused) {
  (void)unused; (void)also_unused;
  ScratchMark mark = theory_scratch_mark();
  Theorem body = proof_symm(ite_round_not(a));
  Theorem exists = proof_congruence(quantifiers.Exists, body, body);
  exists = proof_trans(exists, quant_exists_round(unary(boolean.Not, a)));
  Theorem result = proof_trans(quant_all_definition(ite_round(a)),
    proof_congruence(boolean.Not, exists, exists));
  return theory_scratch_return(mark, proof_trans(result, proof_symm(quant_all_definition(a))));
}

PROFILE_PROOF(quant_exists_witness, (Symbol predicate), (predicate)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem definition = proof_expand(quantifiers.Exists, predicate, predicate);
  Symbol witness = ctx_let(quant_choice(predicate), predicate);
  return theory_scratch_return(mark, proof_trans(definition, ite_round_definition(witness)));
}

PROFILE_PROOF(quant_all_definition, (Symbol predicate), (predicate)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, proof_expand(quantifiers.All, predicate, predicate));
}

/* These facts concern an arbitrary predicate, so retain the checked
 * schematic proof instead of rebuilding its witness/rounding derivation at
 * every use. p0(X) avoids the named round(X) alias in formal templates, as
 * in quant_*_round above; the other two packed arguments are unused. */
static Theorem quant_exists_proposition_derive(Symbol predicate,Symbol unused,Symbol also_unused);
Theorem quant_exists_proposition(Symbol predicate) {
  static const ProofRecipe recipe={.library=true,.name="quant_exists_proposition.v1",.arity=3,.equation=true,.derive=quant_exists_proposition_derive};
  return proof_recipe_apply(&recipe,predicate,Y,Y);
}
static Theorem quant_exists_proposition_derive(Symbol predicate,Symbol unused,Symbol also_unused) {
  (void)unused;(void)also_unused;
  ScratchMark mark = theory_scratch_mark();
  Symbol witness = ctx_let(quant_choice(predicate), predicate);
  Theorem definition = quant_exists_witness(predicate);
  Theorem result = proof_trans(definition, proof_symm(ite_round_idempotent(witness)));
  Theorem folded = ite_rewrite(proof_symm(definition), proof_refl(boolean.True), proof_refl(boolean.False));
  return theory_scratch_return(mark, proof_trans(result, folded));
}

static Theorem quant_all_counterexample_derive(Symbol predicate,Symbol unused,Symbol also_unused);
Theorem quant_all_counterexample(Symbol predicate) {
  static const ProofRecipe recipe={.library=true,.name="quant_all_counterexample.v1",.arity=3,.equation=true,.derive=quant_all_counterexample_derive};
  return proof_recipe_apply(&recipe,predicate,Y,Y);
}
static Theorem quant_all_counterexample_derive(Symbol predicate,Symbol unused,Symbol also_unused) {
  (void)unused;(void)also_unused;
  ScratchMark mark = theory_scratch_mark();
  Symbol negated = unary(boolean.Not, predicate), chosen = quant_choice(negated);
  Symbol value = ctx_let(chosen, predicate);
  Theorem witness = quant_exists_witness(negated);
  Theorem pushed = ctx_let_congruence(boolean.Not, chosen, predicate, predicate);
  witness = proof_trans(witness, ite_rewrite(pushed, proof_refl(boolean.True), proof_refl(boolean.False)));
  witness = proof_trans(witness, ite_round_not(value));
  Theorem result = proof_trans(quant_all_definition(predicate), proof_congruence(boolean.Not, witness, witness));
  Theorem involution = proof_equation_symm(proof_instantiate(boolean.involution, ite_round(value), Y));
  return theory_scratch_return(mark, proof_trans(result, involution));
}

RECIPE2_AS(quant_all_eliminate,false) {
  Symbol value=a,predicate=b;
  ScratchMark mark = theory_scratch_mark();
  Symbol negated = unary(boolean.Not, predicate);
  Symbol p = ite_round(ctx_let(value, predicate)), q = quant_exists(negated);
  Theorem premise = quant_exists_intro(value, negated);
  Theorem pushed = ctx_let_congruence(boolean.Not, value, predicate, predicate);
  pushed = ite_rewrite(pushed, proof_refl(boolean.True), proof_refl(boolean.False));
  pushed = proof_trans(pushed, ite_round_not(ctx_let(value, predicate)));
  premise = proof_trans(proof_equation(premise), proof_congruence(boolean.Impl, pushed, proof_refl(q)));

  /* not(p) -> q gives not(q) -> p by the existing Boolean contraposition
   * lemma and double-negation law. No fresh truth-table proof is needed. */
  Theorem result = proof_trans(premise, bool_implies_contrapositive(unary(boolean.Not,p),q));
  Theorem cancel = proof_equation_symm(proof_instantiate(boolean.involution,p,Y));
  result = proof_trans(result, proof_congruence(boolean.Impl,proof_refl(unary(boolean.Not,q)),cancel));
  result = proof_trans(result, proof_congruence(boolean.Impl,
                       proof_symm(quant_all_definition(predicate)), proof_refl(p)));
  return theory_scratch_return(mark, proof_as_application(result, boolean.Impl, quant_all(predicate), p));
}

/* Eliminate a restricted universal without traversing either its selector
 * or its body. Their evaluations can be supplied and shared separately. */
RECIPE3_AS(quant_all_implies_eliminate, false) {
  ScratchMark mark=theory_scratch_mark();
  Theorem result=quant_all_eliminate(a,term(boolean.Impl,b,c));
  result=logic_change_guard(result,proof_symm(quant_all_implies_definition(b,c)));
  Theorem evaluated=ctx_let_congruence(boolean.Impl,a,b,c);
  evaluated=ite_rewrite(evaluated,proof_refl(boolean.True),proof_refl(boolean.False));
  evaluated=proof_trans(evaluated,ite_round_boolean(boolean.Impl,ctx_let(a,b),ctx_let(a,c)));
  return theory_scratch_return(mark,logic_rewrite(result,evaluated));
}

static Theorem quant_all_proposition_derive(Symbol predicate,Symbol unused,Symbol also_unused);
Theorem quant_all_proposition(Symbol predicate) {
  static const ProofRecipe recipe={.library=true,.name="quant_all_proposition.v1",.arity=3,.equation=true,.derive=quant_all_proposition_derive};
  return proof_recipe_apply(&recipe,predicate,Y,Y);
}
static Theorem quant_all_proposition_derive(Symbol predicate,Symbol unused,Symbol also_unused) {
  (void)unused;(void)also_unused;
  ScratchMark mark = theory_scratch_mark();
  Theorem counterexample = quant_all_counterexample(predicate);
  Symbol value = ctx_let(quant_choice(unary(boolean.Not, predicate)), predicate);
  Theorem result = proof_trans(counterexample, proof_symm(ite_round_idempotent(value)));
  Theorem folded = ite_rewrite(proof_symm(counterexample), proof_refl(boolean.True), proof_refl(boolean.False));
  return theory_scratch_return(mark, proof_trans(result, folded));
}

static Theorem quant_exists_singleton_derive(Symbol value, Symbol predicate) {
  ScratchMark mark = theory_scratch_mark();
  Symbol selector = eq_value(context.Bvar0, ctx_lift(value));
  Symbol body = term(boolean.And, selector, predicate);
  Symbol exists = quant_exists(body), witness = quant_choice(body);
  Symbol e = eq_value(witness, value), q = ite_round(ctx_let(value, predicate));

  /* Normalize the choice witness: exists(body) = eq(witness,value) and
   * round(let(witness,predicate)). Keep the arbitrary predicate opaque. */
  Theorem at_witness = ctx_let_congruence(boolean.And, witness, selector, predicate);
  at_witness = proof_trans(at_witness,
    proof_congruence(boolean.And, ctx_assign(witness, selector), proof_refl(ctx_let(witness, predicate))));
  Theorem selected = proof_trans(quant_exists_witness(body),
    ite_rewrite(at_witness, proof_refl(boolean.True), proof_refl(boolean.False)));
  selected = proof_trans(selected, ite_round_and(e, ctx_let(witness, predicate)));
  selected = proof_trans(selected, proof_congruence(boolean.And,
    proof_symm(eq_proposition(witness, value)), proof_refl(ite_round(ctx_let(witness, predicate)))));

  /* Equality of witnesses rewrites predicate evaluation under the equality
   * guard. This uses the previously proved let substitution theorem. */
  Theorem masked = eq_conditional_mask(eq_let_substitution(witness, value, predicate), X, X);
  masked = ite_rewrite(masked, proof_refl(boolean.True), proof_refl(boolean.False));
  Theorem left_round = ite_round_and(e, ctx_let(witness, predicate));
  Theorem right_round = ite_round_and(e, ctx_let(value, predicate));
  Theorem left = proof_congruence(boolean.And, eq_proposition(witness, value),
                                  proof_refl(ite_round(ctx_let(witness, predicate))));
  left = proof_trans(left, proof_symm(left_round));
  left = proof_trans(left, masked);
  left = proof_trans(left, right_round);
  left = proof_trans(left, proof_congruence(boolean.And,
                         proof_symm(eq_proposition(witness, value)), proof_refl(q)));
  selected = proof_trans(selected, left); /* exists(body)=and(e,q) */

  Theorem meet = proof_congruence(boolean.And, selected, proof_refl(q));
  meet = proof_trans(meet, proof_equation(proof_instantiate3(boolean.associative, e, q, q)));
  meet = proof_trans(meet, proof_congruence(boolean.And, proof_refl(e), bool_and_idempotent(q)));
  meet = proof_trans(meet, proof_symm(selected));
  Theorem forward = bool_implies_intro(exists, q, meet);

  /* Conversely value itself is a witness. */
  Theorem at_value = ctx_let_congruence(boolean.And, value, selector, predicate);
  Theorem eq_true = proof_trans(ctx_assign(value, selector), proof_equation_symm(eq_reflexive(value)));
  at_value = proof_trans(at_value, proof_congruence(boolean.And, eq_true, proof_refl(ctx_let(value, predicate))));
  at_value = proof_trans(at_value, proof_equation(proof_instantiate(boolean.commutative, boolean.True, ctx_let(value, predicate))));
  at_value = proof_trans(at_value, proof_equation_symm(proof_instantiate(boolean.identity, ctx_let(value, predicate), Y)));
  Theorem rounded = ite_rewrite(at_value, proof_refl(boolean.True), proof_refl(boolean.False));
  Theorem backward = proof_trans(proof_equation(quant_exists_intro(value, body)),
    proof_congruence(boolean.Impl, rounded, proof_refl(exists)));
  backward = proof_as_application(backward, boolean.Impl, q, exists);
  Theorem result = proof_trans(quant_exists_and_definition(selector, predicate),
                               bool_implies_antisymm(forward, backward));
  return theory_scratch_return(mark, result);
}

static Theorem singleton_recipe(const Symbol *args) {
  return quant_exists_singleton_derive(args[0],args[1]);
}

PROFILE_PROOF(quant_exists_singleton, (Symbol value, Symbol predicate), (value, predicate)) {
  /* exists b. (b=value && P(b)) = roundBool(P(value)), with P opaque. */
  static const ProofRecipe recipe={.library=true,.name="schema quant_exists_singleton",.arity=2,
    .equation=true,.derive_many=singleton_recipe};
  const Symbol args[]={value,predicate};
  return proof_recipe_apply_many(&recipe,args);
}

PROFILE_PROOF(quant_exists_monotone, (Symbol first, Symbol second, Theorem at_witness), (first, second, at_witness)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol witness = quant_choice(first);
  Symbol left = ite_round(ctx_let(witness, first)), right = ite_round(ctx_let(witness, second));
  ThmBody h = *get_thm(at_witness);
  theory_require(h.out == boolean.True && h.f == boolean.Impl &&
                 h.y == term(boolean.Impl, left, right), "existential monotonicity witness mismatch");
  Theorem antecedent = proof_congruence(boolean.Impl, proof_symm(quant_exists_witness(first)), proof_refl(right));
  Theorem result = logic_rewrite(at_witness, antecedent);
  Theorem introduce = logic_from_truth(h.x, proof_equation(quant_exists_intro(witness, second)));
  return theory_scratch_return(mark, logic_compose_under(result, introduce));
}

Symbol quant_rebase(Symbol predicate, Symbol env) {
  return ctx_comp(predicate, term(boolean.Pair, context.Bvar0, ctx_lift(env)));
}

/* Keep the predicate opaque in these identities. In particular, do not
 * expand a quantified body and accidentally assume it is pointwise. */
PROFILE_PROOF(quant_round_compose, (Symbol value, Symbol env), (value, env)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol branches = term(boolean.Pair, boolean.True, boolean.False);
  Theorem result = ctx_congruence(conditional.Ite, value, branches, env);
  result = proof_trans(result, proof_congruence(conditional.Ite,
    proof_refl(ctx_comp(value, env)), ctx_normalize(branches, env)));
  return theory_scratch_return(mark, result);
}

static Theorem let_compose(Symbol witness, Symbol predicate, Symbol env) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = proof_congruence(context.Comp,
    proof_expand(context.Let, witness, predicate), proof_refl(env));
  result = proof_trans(result, ctx_associative(predicate, ctx_extend(witness), env));
  Theorem extension = ctx_congruence(boolean.Pair, witness, context.Id, env);
  extension = proof_trans(extension, proof_congruence(boolean.Pair,
    proof_refl(ctx_comp(witness, env)), ctx_left_identity(env)));
  return theory_scratch_return(mark,
    proof_trans(result, proof_congruence(context.Comp, proof_refl(predicate), extension)));
}

RECIPE3(quant_rebase_at) {
  Symbol witness=a,predicate=b,env=c;
  ScratchMark mark = theory_scratch_mark();
  Symbol under_binder = term(boolean.Pair, context.Bvar0, ctx_lift(env));
  Theorem result = proof_expand(context.Let, witness, quant_rebase(predicate, env));
  result = proof_trans(result, ctx_associative(predicate, under_binder, ctx_extend(witness)));
  return theory_scratch_return(mark, proof_trans(result,
    proof_congruence(context.Comp, proof_refl(predicate), ctx_normalize(under_binder, ctx_extend(witness)))));
}

static Theorem exists_compose_derive(Symbol predicate, Symbol env, Symbol inverse, Theorem left_inverse) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(left_inverse);
  theory_require(h.out == ctx_comp(inverse, env) && h.f == context.Id && h.x == X && h.y == Y,
                 "quantifier composition needs a proved left inverse");
  Symbol shifted = quant_rebase(predicate, env), source = ctx_comp(quant_exists(predicate), env);
  Symbol chosen = quant_choice(predicate), witness = ctx_comp(chosen, env);
  Theorem value = proof_congruence(context.Comp, quant_exists_witness(predicate), proof_refl(env));
  value = proof_trans(value, quant_round_compose(ctx_let(chosen, predicate), env));
  Theorem evaluation = proof_trans(let_compose(chosen, predicate, env), proof_symm(quant_rebase_at(witness, predicate, env)));
  value = proof_trans(value, ite_rewrite(evaluation, proof_refl(boolean.True), proof_refl(boolean.False)));
  Theorem forward = logic_change_guard(quant_exists_intro(witness, shifted), proof_symm(value));

  /* The reverse direction pulls the new witness back along the supplied
   * inverse. This is precisely where the inverse hypothesis is needed. */
  Symbol fresh = quant_choice(shifted), pulled = ctx_comp(fresh, inverse);
  Theorem backward = ctx_transport(proof_equation(quant_exists_intro(pulled, predicate)), env);
  backward = proof_trans(backward,
    ctx_congruence(boolean.Impl, ite_round(ctx_let(pulled, predicate)), quant_exists(predicate), env));
  Theorem guard = quant_round_compose(ctx_let(pulled, predicate), env);
  Theorem restored = ctx_associative(fresh, inverse, env);
  restored = proof_trans(restored, proof_congruence(context.Comp, proof_refl(fresh), left_inverse));
  restored = proof_trans(restored, ctx_right_identity(fresh));
  evaluation = proof_trans(let_compose(pulled, predicate, env),
    proof_congruence(context.Comp, proof_refl(predicate),
      proof_congruence(boolean.Pair, restored, proof_refl(env))));
  evaluation = proof_trans(evaluation, proof_symm(quant_rebase_at(fresh, predicate, env)));
  guard = proof_trans(guard, ite_rewrite(evaluation, proof_refl(boolean.True), proof_refl(boolean.False)));
  guard = proof_trans(guard, proof_symm(quant_exists_witness(shifted)));
  backward = proof_trans(backward, proof_congruence(boolean.Impl, guard, proof_refl(source)));
  backward = proof_as_application(backward, boolean.Impl, quant_exists(shifted), source);
  return theory_scratch_return(mark, bool_implies_antisymm(forward, backward));
}

static Theorem exists_one_binding(const Symbol *args) {
  ScratchMark mark=theory_scratch_mark();
  Symbol env=ctx_extend(args[1]);
  Theorem inverse=ctx_normalize(context.Tail,env);
  return theory_scratch_return(mark,exists_compose_derive(args[0],env,context.Tail,inverse));
}

static Theorem exists_two_bindings(const Symbol *args) {
  ScratchMark mark=theory_scratch_mark();
  Symbol env=term(boolean.Pair,args[1],ctx_extend(args[2]));
  Symbol inverse=ctx_comp(context.Tail,context.Tail);
  Theorem law=ctx_normalize(inverse,env);
  return theory_scratch_return(mark,exists_compose_derive(args[0],env,inverse,law));
}

static Theorem exists_three_bindings(const Symbol *args) {
  ScratchMark mark=theory_scratch_mark();
  Symbol env=term(boolean.Pair,args[1],term(boolean.Pair,args[2],ctx_extend(args[3])));
  Symbol inverse=ctx_comp(context.Tail,ctx_comp(context.Tail,context.Tail));
  Theorem law=ctx_normalize(inverse,env);
  return theory_scratch_return(mark,exists_compose_derive(args[0],env,inverse,law));
}

static bool binding_pair(Symbol env, Symbol *value, Symbol *tail) {
  Theorem definition=theory_node(env).definition;
  if (!definition) return false;
  ThmBody h=*get_thm(definition);
  if (h.f!=boolean.Pair) return false;
  *value=h.x; *tail=h.y;
  return true;
}

PROFILE_PROOF(quant_exists_compose, (Symbol predicate, Symbol env, Symbol inverse, Theorem left_inverse), (predicate, env, inverse, left_inverse)) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=*get_thm(left_inverse);
  theory_require(h.out==ctx_comp(inverse,env) && h.f==context.Id && h.x==X && h.y==Y,
    "quantifier composition needs a proved left inverse");
  /* Specialize only to environments whose inverse can be derived inside
   * the universal lemma. The caller's supplied inverse is checked even on
   * a schema hit. Predicates remain opaque; no new pointwise law is used. */
  Symbol value,tail,previous,end;
  if (binding_pair(env,&value,&tail)) {
    if (tail==context.Id && inverse==context.Tail) {
      static const ProofRecipe recipe={.library=true,.name="schema exists one binding",.arity=2,
        .equation=true,.derive_many=exists_one_binding};
      const Symbol args[]={predicate,value};
      return theory_scratch_return(mark,proof_recipe_apply_many(&recipe,args));
    }
    if (binding_pair(tail,&previous,&end) && end==context.Id &&
        inverse==ctx_comp(context.Tail,context.Tail)) {
      static const ProofRecipe recipe={.library=true,.name="schema exists two bindings",.arity=3,
        .equation=true,.derive_many=exists_two_bindings};
      const Symbol args[]={predicate,value,previous};
      return theory_scratch_return(mark,proof_recipe_apply_many(&recipe,args));
    }
    Symbol oldest,base;
    if (binding_pair(tail,&previous,&end) && binding_pair(end,&oldest,&base) &&
        base==context.Id && inverse==ctx_comp(context.Tail,ctx_comp(context.Tail,context.Tail))) {
      static const ProofRecipe recipe={.library=true,.name="schema exists three bindings",.arity=4,
        .equation=true,.derive_many=exists_three_bindings};
      const Symbol args[]={predicate,value,previous,oldest};
      return theory_scratch_return(mark,proof_recipe_apply_many(&recipe,args));
    }
  }
  return theory_scratch_return(mark,exists_compose_derive(predicate,env,inverse,left_inverse));
}

PROFILE_PROOF(quant_all_compose, (Symbol predicate, Symbol env, Symbol inverse, Theorem left_inverse), (predicate, env, inverse, left_inverse)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol negated = unary(boolean.Not, predicate);
  Symbol under_binder = term(boolean.Pair, context.Bvar0, ctx_lift(env));
  Theorem result = proof_congruence(context.Comp, quant_all_definition(predicate), proof_refl(env));
  result = proof_trans(result, ctx_congruence_unary(boolean.Not, quant_exists(negated), env));
  Theorem exists = quant_exists_compose(negated, env, inverse, left_inverse);
  Theorem body = ctx_congruence_unary(boolean.Not, predicate, under_binder);
  exists = proof_trans(exists, proof_congruence(quantifiers.Exists, body, body));
  result = proof_trans(result, proof_congruence(boolean.Not, exists, exists));
  return theory_scratch_return(mark,
    proof_trans(result, proof_symm(quant_all_definition(quant_rebase(predicate, env)))));
}

PROFILE_PROOF(quant_let_compose, (Symbol witness, Symbol predicate, Symbol env), (witness, predicate, env)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = proof_trans(let_compose(witness, predicate, env),
    proof_symm(quant_rebase_at(ctx_comp(witness, env), predicate, env)));
  return theory_scratch_return(mark, result);
}

PROFILE_PROOF(quant_rebase_lift, (Symbol value, Symbol env), (value, env)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol shifted = term(boolean.Pair, context.Bvar0, ctx_lift(env));
  Theorem result = proof_congruence(context.Comp,
    proof_expand(context.Lift, value, value), proof_refl(shifted));
  result = proof_trans(result, ctx_associative(value, context.Tail, shifted));
  Theorem tail = proof_trans(ctx_normalize(context.Tail, shifted), proof_expand(context.Lift, env, env));
  result = proof_trans(result, proof_congruence(context.Comp, proof_refl(value), tail));
  result = proof_trans(result, proof_symm(ctx_associative(value, env, context.Tail)));
  return theory_scratch_return(mark,
    proof_trans(result, proof_symm(proof_expand(context.Lift, ctx_comp(value, env), ctx_comp(value, env)))));
}

/* Universals preserve conjunction, with arbitrary (not necessarily rounded)
 * predicate bodies. All evaluation is explicitly rounded. */
static Theorem all_and_at(Symbol witness, Symbol first, Symbol second) {
  ScratchMark mark=theory_scratch_mark();
  Theorem result=ctx_let_congruence(boolean.And,witness,first,second);
  result=ite_rewrite(result,proof_refl(boolean.True),proof_refl(boolean.False));
  return theory_scratch_return(mark,proof_trans(result,
    ite_round_and(ctx_let(witness,first),ctx_let(witness,second))));
}

RECIPE2(quant_all_and) {
  ScratchMark mark=theory_scratch_mark();
  Symbol both=term(boolean.And,a,b);
  Theorem components[2];
  for (unsigned i=0;i<2;++i) {
    Symbol body=i ? b : a, witness=quant_choice(unary(boolean.Not,body));
    Theorem result=logic_rewrite(quant_all_eliminate(witness,both),all_and_at(witness,a,b));
    result=i ? logic_and_right(result) : logic_and_left(result);
    components[i]=logic_rewrite_reverse(result,quant_all_counterexample(body));
  }
  Theorem forward=bool_implications_conjoin(components[0],components[1]);
  Symbol witness=quant_choice(unary(boolean.Not,both));
  Theorem first=bool_implication_transitive(bool_and_projection(quant_all(a),quant_all(b),false),
    quant_all_eliminate(witness,a));
  Theorem second=bool_implication_transitive(bool_and_projection(quant_all(a),quant_all(b),true),
    quant_all_eliminate(witness,b));
  Theorem backward=logic_rewrite_reverse(bool_implications_conjoin(first,second),all_and_at(witness,a,b));
  backward=logic_rewrite_reverse(backward,quant_all_counterexample(both));
  return theory_scratch_return(mark,bool_implies_antisymm(forward,backward));
}

/* Unrestricted quantifier transport, using Choice's context law. */
RECIPE2(quant_exists_context) {
  Symbol p = a, env = b;
  ScratchMark mark = theory_scratch_mark();
  Symbol w = quant_choice(p), shifted = quant_rebase(p, env);
  Theorem result = proof_congruence(context.Comp, quant_exists_witness(p), proof_refl(env));
  result = proof_trans(result, quant_round_compose(ctx_let(w, p), env));
  Theorem evaluate = quant_let_compose(w, p, env);
  evaluate = proof_trans(evaluate, proof_congruence(context.Let,
    quant_choice_context(p, env), proof_refl(shifted)));
  result = proof_trans(result, ite_rewrite(evaluate, proof_refl(boolean.True), proof_refl(boolean.False)));
  result = proof_trans(result, proof_symm(quant_exists_witness(shifted)));
  return theory_scratch_return(mark, result);
}

RECIPE2(quant_all_context) {
  Symbol p = a, env = b;
  ScratchMark mark = theory_scratch_mark();
  Symbol negated = unary(boolean.Not, p);
  Theorem result = proof_congruence(context.Comp, quant_all_definition(p), proof_refl(env));
  result = proof_trans(result, ctx_congruence_unary(boolean.Not, quant_exists(negated), env));
  Theorem exists = quant_exists_context(negated, env);
  Theorem body = ctx_congruence_unary(boolean.Not, p, term(boolean.Pair, context.Bvar0, ctx_lift(env)));
  exists = proof_trans(exists, proof_congruence(quantifiers.Exists, body, body));
  result = proof_trans(result, proof_congruence(boolean.Not, exists, exists));
  result = proof_trans(result, proof_symm(quant_all_definition(quant_rebase(p, env))));
  return theory_scratch_return(mark, result);
}
