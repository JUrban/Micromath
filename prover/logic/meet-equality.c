#include "prover/logic/meet-equality.h"
#include "prover/logic/guarded.h"
#include "prover/core/recipes.h"

static ThmBody claim(Theorem t) {
  ThmBody h = *get_thm(t);
  theory_require(h.f == boolean.And && h.out == h.x, "meet equality premise");
  return h;
}
static ThmBody equality(Symbol s) {
  Theorem t = theory_node(s).definition;
  theory_require(t && get_thm(t)->f == equality_axioms.Eq, "equality predicate premise");
  return *get_thm(t);
}
static Theorem left_law(Symbol op, Symbol a, Symbol b, Symbol c) {
  return meet_from_implication(eq_pointwise_congruence(op, a, b, c));
}
static Theorem right_law(Symbol op, Symbol a, Symbol b, Symbol c) {
  return meet_from_implication(eq_right_congruence(op, a, b, c));
}
/* Pair both input equalities first; this keeps the operation parameter out of
 * the recipe's data packing and lets shared meet_chain consume the premise. */
static Theorem binary_law(Symbol op, Symbol pair, Symbol other, Symbol unused) {
  (void)unused;
  return meet_from_implication(
      eq_binary_congruence(op, unary(boolean.P0, pair), unary(boolean.P1, pair),
                           unary(boolean.P0, other), unary(boolean.P1, other)));
}
Theorem meet_eq_congruence(Symbol op, Theorem first, Theorem second) {
  ThmBody p = claim(first), q = claim(second), a = equality(p.y), b = equality(q.y);
  theory_require(p.x == q.x, "meet congruence guard");
  if (op == X || op == Y)
    return op == X ? first : second;
  if (theory_node(op).constant)
    return meet_from_truth(p.x, proof_equation(eq_reflexive(op)));
  ProofRecipe recipe = {.name = "meet equality argument.v1", .arity = 3, .parameter = op};
  Theorem law, premise;
  if (theory_node(op).unary || b.x == b.y) {
    recipe.derive_for = left_law;
    law = proof_recipe_apply(&recipe, a.x, a.y, b.x);
    premise = first;
  } else if (a.x == a.y) {
    recipe.name = "meet equality right argument.v1";
    recipe.derive_for = right_law;
    law = proof_recipe_apply(&recipe, b.x, b.y, a.x);
    premise = second;
  } else {
    recipe.name = "meet equality binary.v1";
    recipe.arity = 2;
    recipe.derive_for = binary_law;
    law =
        proof_recipe_apply(&recipe, term(boolean.Pair, a.x, a.y), term(boolean.Pair, b.x, b.y), Y);
    premise = meet_conjoin(first, second);
  }
  return meet_chain(premise, law);
}
static Theorem rewrite_law(Symbol a, Symbol b, Symbol unused) {
  (void)unused;
  Symbol guard = term(boolean.And, eq_value(a, b), a);
  Theorem e = logic_and_left(logic_assume(guard)), p = logic_and_right(logic_assume(guard));
  return meet_from_implication(logic_eq_rewrite(p, e));
}
Theorem meet_eq_rewrite(Theorem statement, Theorem eq) {
  ThmBody s = claim(statement), e = claim(eq), v = equality(e.y);
  theory_require(s.x == e.x && s.y == v.x, "meet equality rewrite endpoints");
  static const ProofRecipe recipe = {
      .name = "meet equality rewrite.v1", .arity = 2, .derive = rewrite_law};
  Theorem law = proof_recipe_apply(&recipe, v.x, v.y, Y);
  return meet_chain(meet_conjoin(eq, statement), law);
}
