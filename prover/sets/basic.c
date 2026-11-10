#include "prover/core/library.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/core/profile.h"
#include "prover/sets/basic.h"
#include "prover/logic/guarded.h"
#include "prover/logic/fol.h"
#include "prover/core/recipes.h"

Symbol set_in(Symbol element, Symbol set) { return term(sets.In, element, set); }
Symbol set_upair(Symbol a, Symbol b) { return term(sets.Upair, a, b); }
Symbol set_iunion(Symbol index_set, Symbol body) { return term(sets.Iunion, index_set, body); }
Symbol set_powerset(Symbol set) { return unary(sets.Powerset, set); }
Symbol set_subset(Symbol a, Symbol b) { return term(sets.Subset, a, b); }
Symbol set_disjoint(Symbol a, Symbol b) { return term(sets.Disjoint, a, b); }
Symbol set_singleton(Symbol a) { return unary(sets.Singleton, a); }
Symbol set_select(Symbol set, Symbol predicate) { return term(prover_select(), set, predicate); }
Symbol set_bigunion(Symbol set) { return unary(sets.Bigunion, set); }
Symbol set_is_transitive(Symbol set) { return unary(sets.IsTransitiveSet, set); }
Symbol set_image(Symbol set, Symbol body) { return term(sets.Image, set, body); }
Symbol set_union2(Symbol a, Symbol b) { return term(sets.Union2, a, b); }
Symbol set_intersect2(Symbol a, Symbol b) { return term(prover_intersection(), a, b); }
Symbol set_difference(Symbol a, Symbol b) {
  return set_select(a, unary(boolean.Not, set_in(context.Bvar0, ctx_lift(b))));
}

/* Instantiate a set schema while preserving unary operation names (notably
 * ctxLift) and the subset/disjoint predicates. This only chooses how far to
 * unfold definitions; every application is proved by kernel substitution.
 * Unlike proof_substitute, it also normalizes redundant unary applications
 * when the supplied arguments are the kernel projections X,Y themselves. */
static Theorem schema_apply(Symbol s, Symbol x, Symbol y) {
  ScratchMark mark = theory_scratch_mark();
  TheoryNode node = theory_node(s);
  if (s < 2 || node.constant || node.unary || !node.definition ||
      s == sets.Subset || s == sets.Disjoint)
    return theory_scratch_return(mark, proof_app(s, x, y));
  ThmBody d = *get_thm(node.definition);
  Theorem first = schema_apply(d.x, x, y);
  Theorem second = d.x == d.y ? first : schema_apply(d.y, x, y);
  Theorem applied = proof_app(d.f, get_thm(first)->out, get_thm(second)->out);
  Theorem result = theory_scratch_reserve(1);
  theory_require(rule_substitute2(node.definition, first, second, applied, result), "set schema application");
  return theory_scratch_return(mark, result);
}

static Theorem instance(Theorem law, Symbol x, Symbol y) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody d = *get_thm(law);
  Theorem first = schema_apply(d.x, x, y);
  Theorem second = d.x == d.y ? first : schema_apply(d.y, x, y);
  Theorem out = schema_apply(d.out, x, y), result = theory_scratch_reserve(1);
  theory_require(rule_substitute1(law, first, second, out, result), "set axiom instance");
  return theory_scratch_return(mark, result);
}

PROFILE_PROOF(set_definition, (Symbol operation, Symbol first, Symbol second), (operation, first, second)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem definition = theory_node(operation).definition;
  theory_require(definition != 0, "set operation needs a definition");
  ThmBody d = *get_thm(definition);
  Theorem x = schema_apply(d.x, first, second);
  Theorem y = d.x == d.y ? x : schema_apply(d.y, first, second);
  Theorem applied = proof_app(d.f, get_thm(x)->out, get_thm(y)->out);
  Theorem expanded = theory_scratch_reserve(1);
  theory_require(rule_substitute2(definition, x, y, applied, expanded), "set definition expansion");
  Theorem original = proof_app(operation, first, second), result = theory_scratch_reserve(3);
  unique_out(original, expanded, result, result + 1);
  return theory_scratch_return(mark, result);
}

PROFILE_PROOF(set_in_proposition, (Symbol element, Symbol set), (element, set)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem law = proof_equation(instance(sets.in_proposition, element, set));
  return theory_scratch_return(mark, proof_trans(law, ite_round_definition(set_in(element, set))));
}

PROFILE_PROOF(set_upair_membership, (Symbol element, Symbol a, Symbol b), (element, a, b)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark,
    proof_equation(instance(sets.upair_membership, term(boolean.Pair, a, b), element)));
}

PROFILE_PROOF(set_iunion_membership, (Symbol element, Symbol index_set, Symbol body), (element, index_set, body)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark,
    proof_equation(instance(sets.indexed_union, term(boolean.Pair, index_set, body), element)));
}

PROFILE_PROOF(set_extensionality, (Symbol a, Symbol b), (a, b)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, proof_equation_symm(instance(sets.extensionality, a, b)));
}

PROFILE_PROOF(set_powerset_membership, (Symbol a, Symbol b), (a, b)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, proof_equation(instance(sets.powerset_membership, a, b)));
}

PROFILE_PROOF(set_empty, (Symbol element), (element)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, proof_equation_symm(instance(sets.empty, element, Y)));
}

PROFILE_PROOF(set_truth, (void), ()) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, proof_equation(sets.truth));
}

PROFILE_PROOF(set_regularity, (Symbol a), (a)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, instance(sets.regularity, a, Y));
}

PROFILE_PROOF(set_transitive_cover, (Symbol a), (a)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, instance(sets.transitive_cover, a, Y));
}

PROFILE_PROOF(set_singleton_contains, (Symbol a), (a)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = proof_congruence(sets.In, proof_refl(a), set_definition(sets.Singleton, a, a));
  result = proof_trans(result, set_upair_membership(a, a, a));
  Theorem reflexive = proof_equation_symm(eq_reflexive(a));
  result = proof_trans(result, proof_congruence(boolean.Or, reflexive, reflexive));
  return theory_scratch_return(mark, proof_trans(result, bool_or_true(boolean.True)));
}

PROFILE_PROOF(set_singleton_membership, (Symbol element, Symbol a), (element, a)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = proof_congruence(sets.In, proof_refl(element), set_definition(sets.Singleton, a, a));
  result = proof_trans(result, set_upair_membership(element, a, a));
  return theory_scratch_return(mark, proof_trans(result, bool_or_idempotent(eq_value(element, a))));
}

PROFILE_PROOF(set_image_membership, (Symbol element, Symbol index_set, Symbol body), (element, index_set, body)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = proof_congruence(sets.In, proof_refl(element), set_definition(sets.Image, index_set, body));
  result = proof_trans(result, set_iunion_membership(element, index_set, set_singleton(body)));
  Theorem selected = proof_congruence(quantifiers.ExistsAnd,
    proof_refl(set_in(context.Bvar0, ctx_lift(index_set))), set_singleton_membership(ctx_lift(element), body));
  return theory_scratch_return(mark, proof_trans(result, selected));
}

static Theorem select_membership_derive(Symbol element, Symbol set, Symbol predicate) {
  ScratchMark mark = theory_scratch_mark();
  Symbol v = context.Bvar0, lifted = ctx_lift(element);
  Symbol member = set_in(v, ctx_lift(set)), selector = eq_value(v, lifted);
  Symbol singleton = set_singleton(v);
  Symbol selected = ite(predicate, singleton, boolean.False);
  Theorem result = proof_congruence(sets.In, proof_refl(element), set_definition(prover_select(), set, predicate));
  result = proof_trans(result, set_iunion_membership(element, set, selected));

  /* Reduce membership of the selected singleton before quantifying. */
  Theorem inside = proof_congruence(sets.In, proof_symm(ite_diagonal(predicate, lifted)), proof_refl(selected));
  inside = proof_trans(inside, ite_congruence(sets.In, predicate, lifted, lifted, singleton, boolean.False));
  Theorem singleton_eq = proof_trans(set_singleton_membership(lifted, v), eq_symmetric_values(lifted, v));
  inside = proof_trans(inside, ite_rewrite(proof_refl(predicate), singleton_eq, set_empty(lifted)));
  inside = proof_trans(inside, ite_boolean_and(predicate, selector));
  result = proof_trans(result, proof_congruence(quantifiers.ExistsAnd, proof_refl(member), inside));

  Symbol rounded = ite_round(predicate), body = term(boolean.And, member, rounded);
  result = proof_trans(result, quant_exists_and_definition(member, term(boolean.And, rounded, selector)));
  Theorem rearrange = proof_equation_symm(proof_instantiate3(boolean.associative, member, rounded, selector));
  rearrange = proof_trans(rearrange, proof_equation(proof_instantiate(boolean.commutative, body, selector)));
  result = proof_trans(result, proof_congruence(quantifiers.Exists, rearrange, rearrange));
  result = proof_trans(result, proof_symm(quant_exists_and_definition(selector, body)));
  result = proof_trans(result, quant_exists_singleton(element, body));

  /* Evaluate the singleton-constrained witness, keeping P arbitrary. */
  Theorem evaluation = ctx_let_congruence(boolean.And, element, member, rounded);
  Symbol values = term(boolean.Pair, boolean.True, boolean.False);
  Theorem round_body = ctx_let_congruence(conditional.Ite, element, predicate, values);
  round_body = proof_trans(round_body, proof_congruence(conditional.Ite,
                           proof_refl(ctx_let(element, predicate)), ctx_assign(element, values)));
  evaluation = proof_trans(evaluation, proof_congruence(boolean.And, ctx_assign(element, member), round_body));
  result = proof_trans(result, ite_rewrite(evaluation, proof_refl(boolean.True), proof_refl(boolean.False)));
  Symbol in_set = set_in(element, set), at_element = ctx_let(element, predicate);
  result = proof_trans(result, ite_round_and(in_set, ite_round(at_element)));
  result = proof_trans(result, proof_congruence(boolean.And,
                 proof_symm(set_in_proposition(element, set)), ite_round_idempotent(at_element)));
  return theory_scratch_return(mark, result);
}

static Theorem select_membership_recipe(const Symbol *args) {
  return select_membership_derive(args[2],args[0],args[1]);
}

PROFILE_PROOF(set_select_membership, (Symbol element, Symbol set, Symbol predicate), (element, set, predicate)) {
  /* The arbitrary predicate is evaluated by let; no pointwise law for it
   * or roundedness assumption is introduced by sharing this theorem. */
  static const ProofRecipe recipe={.name="schema selection membership",.arity=3,
    .equation=true,.derive_many=select_membership_recipe};
  /* The element occurs throughout the evaluated predicate: give it Y
   * directly, packing set and predicate under X. */
  const Symbol args[]={set,predicate,element};
  return proof_recipe_apply_many(&recipe,args);
}

static Symbol subset_body(Symbol a, Symbol b) {
  return term(boolean.Impl, set_in(context.Bvar0, ctx_lift(a)), set_in(context.Bvar0, ctx_lift(b)));
}

static Theorem subset_definition(Symbol a, Symbol b) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = set_definition(sets.Subset, a, b);
  result = proof_trans(result, quant_all_implies_definition(set_in(context.Bvar0, ctx_lift(a)),
                                                           set_in(context.Bvar0, ctx_lift(b))));
  return theory_scratch_return(mark, result);
}

Symbol set_subset_witness(Symbol a, Symbol b) {
  return quant_choice(unary(boolean.Not, subset_body(a, b)));
}

static Theorem subset_counterexample_derive(Symbol a, Symbol b) {
  ScratchMark mark = theory_scratch_mark();
  Symbol body = subset_body(a, b), witness = set_subset_witness(a, b);
  Theorem result = proof_trans(subset_definition(a, b), quant_all_counterexample(body));
  return theory_scratch_return(mark, proof_trans(result, logic_round_result(ctx_assign(witness, body))));
}

static Theorem subset_counterexample_recipe(const Symbol *v) {
  return subset_counterexample_derive(v[0],v[1]);
}
PROFILE_PROOF(set_subset_counterexample, (Symbol a, Symbol b), (a,b)) {
  static const ProofRecipe recipe={.name="schema subset counterexample",.arity=2,
    .equation=true,.derive_many=subset_counterexample_recipe};
  Symbol v[]={a,b};
  return proof_recipe_apply_many(&recipe,v);
}

static Theorem subset_eliminate_derive(Symbol element, Symbol a, Symbol b) {
  ScratchMark mark = theory_scratch_mark();
  Symbol body = subset_body(a, b);
  Theorem result = quant_all_eliminate(element, body);
  result = logic_change_guard(result, proof_symm(subset_definition(a, b)));
  return theory_scratch_return(mark, logic_rewrite(result, logic_round_result(ctx_assign(element, body))));
}

static Theorem subset_eliminate_recipe(const Symbol *v) {
  return subset_eliminate_derive(v[0],v[1],v[2]);
}
PROFILE_PROOF(set_subset_eliminate, (Symbol element, Symbol a, Symbol b), (element,a,b)) {
  static const ProofRecipe recipe={.name="schema subset elimination",.arity=3,.derive_many=subset_eliminate_recipe};
  Symbol v[]={element,a,b};
  return proof_recipe_apply_many(&recipe,v);
}

PROFILE_PROOF(set_subset_intro, (Symbol a, Symbol b, Theorem at_witness), (a, b, at_witness)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark,
    logic_rewrite_reverse(at_witness,set_subset_counterexample(a, b)));
}

PROFILE_PROOF(set_subset_reflexive, (Symbol a), (a)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol witness = set_subset_witness(a, a);
  Theorem point = proof_symm(bool_implies_refl(set_in(witness, a)));
  Theorem result = set_subset_intro(a, a, logic_from_truth(boolean.True, point));
  return theory_scratch_return(mark, logic_close(result));
}

PROFILE_PROOF(set_subset_transitive, (Symbol a, Symbol b, Symbol c), (a, b, c)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol guard = term(boolean.And, set_subset(a, b), set_subset(b, c));
  Symbol witness = set_subset_witness(a, c);
  Theorem hypothesis = logic_assume(guard);
  Theorem ab = bool_implication_transitive(logic_and_left(hypothesis), set_subset_eliminate(witness, a, b));
  Theorem bc = bool_implication_transitive(logic_and_right(hypothesis), set_subset_eliminate(witness, b, c));
  return theory_scratch_return(mark, set_subset_intro(a, c, logic_compose_under(ab, bc)));
}

PROFILE_PROOF(set_select_subset, (Symbol a, Symbol predicate), (a, predicate)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol selected = set_select(a, predicate), witness = set_subset_witness(selected, a);
  Theorem membership = set_select_membership(witness, a, predicate);
  Symbol in_a = set_in(witness, a), test = ite_round(ctx_let(witness, predicate));
  Theorem point = logic_change_guard(bool_and_projection(in_a, test, false), proof_symm(membership));
  Theorem result = set_subset_intro(selected, a, logic_from_truth(boolean.True, proof_equation(point)));
  return theory_scratch_return(mark, logic_close(result));
}

PROFILE_PROOF(set_difference_membership, (Symbol element, Symbol a, Symbol b), (element, a, b)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol predicate = unary(boolean.Not, set_in(context.Bvar0, ctx_lift(b)));
  Theorem result = set_select_membership(element, a, predicate);
  Theorem evaluated = logic_round_result(ctx_assign(element, predicate));
  return theory_scratch_return(mark,
    proof_trans(result, proof_congruence(boolean.And, proof_refl(set_in(element, a)), evaluated)));
}

static Theorem difference_antitone_derive(const Symbol *v) {
  Symbol a=v[0], b=v[1], bound=v[2];
  ScratchMark mark = theory_scratch_mark();
  Symbol source = set_difference(bound, b), target = set_difference(bound, a);
  Symbol witness = set_subset_witness(source, target), guard = set_subset(a, b);
  Symbol member = set_in(witness, source);
  Theorem implication = set_subset_eliminate(witness, a, b);
  implication = logic_rewrite(implication, bool_implies_contrapositive(set_in(witness, a), set_in(witness, b)));
  implication = logic_under(member, implication);
  Theorem source_member = bool_and_projection(guard, member, true);
  Theorem pieces = logic_rewrite(source_member, set_difference_membership(witness, bound, b));
  Theorem not_in_a = logic_apply(implication, logic_and_right(pieces));
  Theorem target_member = bool_implications_conjoin(logic_and_left(pieces), not_in_a);
  target_member = logic_rewrite_reverse(target_member,set_difference_membership(witness, bound, a));
  return theory_scratch_return(mark, set_subset_intro(source, target, logic_curry(target_member)));
}

PROFILE_PROOF(set_difference_antitone, (Symbol a, Symbol b, Symbol bound), (a,b,bound)) {
  static const ProofRecipe recipe={.name="schema difference antitone",.arity=3,
    .derive_many=difference_antitone_derive};
  Symbol args[]={a,b,bound};
  return proof_recipe_apply_many(&recipe,args);
}

PROFILE_PROOF(set_select_predicate_monotone, (Symbol set, Symbol first, Symbol second, Theorem at_witness), (set, first, second, at_witness)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol source = set_select(set, first), target = set_select(set, second);
  Symbol witness = set_subset_witness(source, target), member = set_in(witness, source);
  Symbol p = ite_round(ctx_let(witness, first)), q = ite_round(ctx_let(witness, second));
  ThmBody h = *get_thm(at_witness);
  theory_require(h.out == boolean.True && h.f == boolean.Impl && h.y == term(boolean.Impl, p, q),
                 "selection monotonicity witness mismatch");
  Theorem pieces = logic_rewrite(bool_and_projection(h.x, member, true), set_select_membership(witness, set, first));
  Theorem second_true = logic_apply(logic_under(member, at_witness), logic_and_right(pieces));
  Theorem result = bool_implications_conjoin(logic_and_left(pieces), second_true);
  result = logic_rewrite_reverse(result,set_select_membership(witness, set, second));
  return theory_scratch_return(mark, set_subset_intro(source, target, logic_curry(result)));
}

PROFILE_PROOF(set_image_monotone, (Symbol a, Symbol b, Symbol body), (a, b, body)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol source = set_image(a, body), target = set_image(b, body), guard = set_subset(a, b);
  Symbol element = set_subset_witness(source, target);
  Symbol member_a = set_in(context.Bvar0, ctx_lift(a)), member_b = set_in(context.Bvar0, ctx_lift(b));
  Symbol selector = eq_value(ctx_lift(element), body);
  Symbol source_body = term(boolean.And, member_a, selector), target_body = term(boolean.And, member_b, selector);
  Symbol index = quant_choice(source_body);
  Theorem source_eval = logic_round_result(ctx_assign(index, source_body));
  Theorem target_eval = logic_round_result(ctx_assign(index, target_body));
  Symbol source_value = get_thm(source_eval)->f;
  Theorem point = bool_and_projection(guard, source_value, true);
  Theorem in_b = logic_apply(logic_under(source_value, set_subset_eliminate(index, a, b)), logic_and_left(point));
  Theorem result = logic_curry(bool_implications_conjoin(in_b, logic_and_right(point)));
  result = logic_rewrite(result, proof_congruence(boolean.Impl, proof_symm(source_eval), proof_symm(target_eval)));
  result = quant_exists_monotone(source_body, target_body, result);

  Theorem source_membership = proof_trans(set_image_membership(element, a, body),
                                         quant_exists_and_definition(member_a, selector));
  Theorem target_membership = proof_trans(set_image_membership(element, b, body),
                                         quant_exists_and_definition(member_b, selector));
  result = logic_rewrite(result, proof_congruence(boolean.Impl,
                         proof_symm(source_membership), proof_symm(target_membership)));
  return theory_scratch_return(mark, set_subset_intro(source, target, result));
}

static Theorem union2_membership_derive(Symbol x, Symbol a, Symbol b) {
  ScratchMark mark = theory_scratch_mark();
  Symbol pair = set_upair(a, b), union_set = set_union2(a, b);
  Symbol p = set_in(x, union_set), left = set_in(x, a), right = set_in(x, b);
  Symbol q = term(boolean.Or, left, right);
  Theorem definition = proof_trans(set_definition(sets.Union2, a, b), set_definition(sets.Bigunion, pair, pair));
  Theorem membership = proof_trans(proof_congruence(sets.In, proof_refl(x), definition),
    set_iunion_membership(x, pair, context.Bvar0));
  Symbol exists = get_thm(membership)->f, w = fol_witness(exists, true);
  Theorem parts = fol_exists_eliminate(logic_rewrite(logic_assume(p), membership));
  Theorem choices = logic_rewrite(logic_and_left(parts), set_upair_membership(w, a, b));
  Theorem cases[2];
  Symbol values[] = { a, b };
  for (unsigned i = 0; i < 2; ++i) {
    Symbol guard = term(boolean.And, p, eq_value(w, values[i]));
    ConditionalEquation equality = conditional_equation(logic_extract(guard, eq_value(w, values[i])));
    ConditionalEquation same = conditional_refl(guard, x);
    Theorem member = conditional_truth(logic_weaken(guard, logic_and_right(parts)),
      conditional_congruence(sets.In, same, equality));
    cases[i] = logic_or_intro(member, i == 0 ? right : left, i != 0);
  }
  Theorem forward = logic_or_cases(choices, cases[0], cases[1]);
  for (unsigned i = 0; i < 2; ++i) {
    Symbol v = values[i], guard = term(boolean.And, q, set_in(x, v));
    Theorem reflexive = logic_from_truth(guard, proof_equation(eq_reflexive(v)));
    Theorem pair_member = logic_or_intro(reflexive, i == 0 ? eq_value(a, b) : eq_value(b, a), i != 0);
    pair_member = logic_rewrite_reverse(pair_member,set_upair_membership(v, a, b));
    Theorem at = bool_implications_conjoin(pair_member, logic_extract(guard, set_in(x, v)));
    cases[i] = logic_rewrite_reverse(fol_exists_intro(exists, v, at),membership);
  }
  Theorem backward = logic_or_cases(logic_assume(q), cases[0], cases[1]);
  return theory_scratch_return(mark, bool_implies_antisymm(forward, backward));
}

static Theorem union2_membership_recipe(const Symbol *args) {
  return union2_membership_derive(args[0],args[1],args[2]);
}

PROFILE_PROOF(set_union2_membership, (Symbol x, Symbol a, Symbol b), (x, a, b)) {
  static const ProofRecipe recipe={.name="schema binary union membership",.arity=3,
    .equation=true,.derive_many=union2_membership_recipe};
  const Symbol args[]={x,a,b};
  return proof_recipe_apply_many(&recipe,args);
}
