#include "proving-clauses.h"
#include "proving-bool.h"
#include "proof-recipes.h"

static Theorem associative(Symbol a, Symbol b, Symbol c) {
  return proof_equation(proof_instantiate3(boolean.associative, a, b, c));
}

/* (a & b) & b = a & b, and (a & b) & a = a & b. */
static Theorem absorb(Symbol a, Symbol b, bool right) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result;
  if (right) {
    result = associative(a, b, b);
    result = proof_trans(result, proof_congruence(boolean.And, proof_refl(a), bool_and_idempotent(b)));
  } else {
    result = associative(a, b, a);
    Theorem commute = proof_equation(proof_instantiate(boolean.commutative, b, a));
    result = proof_trans(result, proof_congruence(boolean.And, proof_refl(a), commute));
    result = proof_trans(result, proof_symm(associative(a, a, b)));
    result = proof_trans(result, proof_congruence(boolean.And, bool_and_idempotent(a), proof_refl(b)));
  }
  return theory_scratch_return(mark, result);
}

/* Package the entire descent equality, independent of the CNF or clauses:
 * d = c & (a & b) implies the unconditional identity d = d & a (or d & b).
 * No implication is represented in the proof; d is just an abbreviation. */
static Theorem descend_derive(Symbol c, Symbol a, Symbol b, bool right) {
  ScratchMark mark = theory_scratch_mark();
  Symbol ab = term(boolean.And, a, b), d = term(boolean.And, c, ab), child = right ? b : a;
  Theorem result = associative(c, ab, child);
  result = proof_trans(result, proof_congruence(boolean.And, proof_refl(c), absorb(a, b, right)));
  result = proof_as_application(proof_symm(result), boolean.And, d, child);
  return theory_scratch_return(mark, result);
}
static Theorem descend_left(Symbol c, Symbol a, Symbol b) { return descend_derive(c, a, b, false); }
static Theorem descend_right(Symbol c, Symbol a, Symbol b) { return descend_derive(c, a, b, true); }

static Theorem descend(Theorem parent, Symbol a, Symbol b, bool right) {
  static const ProofRecipe left = {"SAT conjunction descent left", .arity=3, .derive=descend_left};
  static const ProofRecipe second = {"SAT conjunction descent right", .arity=3, .derive=descend_right};
  ScratchMark mark = theory_scratch_mark();
  Symbol cnf = get_thm(parent)->out, child = right ? b : a;
  Theorem law = proof_recipe_apply(right ? &second : &left, cnf, a, b);
  Theorem equality = proof_equation(parent); /* cnf = cnf & node */
  law = proof_rewrite_arguments(law, proof_symm(equality), proof_refl(child));
  law = proof_trans(equality, proof_equation(law));
  return theory_scratch_return(mark, proof_as_application(law, boolean.And, cnf, child));
}

static void visit(const SatClauses *s, Symbol node, size_t first, size_t count,
                  Theorem parent, Theorem *results) {
  if (count == 1) {
    theory_require(node == s->clauses[first], "SAT clause leaf");
    results[first] = theory_keep(parent);
    return;
  }
  ThmBody h = *get_thm(s->definitions[node]);
  theory_require(h.out == node && h.f == boolean.And, "SAT conjunction node");
  size_t left = count / 2 + count % 2;
  for (unsigned side = 0; side < 2; ++side) {
    ScratchMark mark = theory_scratch_mark();
    Theorem law = descend(parent, h.x, h.y, side != 0);
    visit(s, side ? h.y : h.x, first + (side ? left : 0),
          side ? count - left : left, law, results);
    theory_scratch_reset(mark);
  }
}

void sat_prove_clauses(const SatClauses *s, Theorem *results) {
  theory_require(s->conjunction == boolean.And, "SAT conjunction operator");
  if (!s->count) return;
  ScratchMark mark = theory_scratch_mark();
  Theorem root = proof_as_application(proof_symm(bool_and_idempotent(s->cnf)),
                                       boolean.And, s->cnf, s->cnf);
  if (s->count == 1) {
    Theorem alias = proof_equation(s->definitions[s->cnf]);
    root = proof_rewrite_arguments(root, proof_refl(s->cnf), alias);
    results[0] = theory_keep(root);
  } else visit(s, s->cnf, 0, s->count, root, results);
  theory_scratch_reset(mark);
}
