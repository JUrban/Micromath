#include "prover/logic/meet-quant.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"

static Theorem elimination_law(Symbol witness, Symbol body, Symbol unused) {
  (void)unused;
  return meet_from_implication(quant_all_eliminate(witness, body));
}
Theorem meet_all_eliminate(Theorem known, Symbol witness) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(known);
  theory_require(h.out == h.x && h.f == boolean.And, "meet universal premise");
  Symbol body = fol_body(h.y, false);
  known = meet_rewrite(known, fol_equal(h.y, quant_all(body)));
  static const ProofRecipe law = {
      .name = "meet forall elimination", .arity = 2, .derive = elimination_law};
  known = meet_chain(known, proof_recipe_apply(&law, witness, body, Y));
  return theory_scratch_return(
      mark, meet_rewrite(known, fol_evaluate(witness, body)));
}

Theorem meet_all_intro(Symbol quantified, Theorem known) {
  ScratchMark mark = theory_scratch_mark();
  Symbol body = fol_body(quantified, false), w = fol_witness(quantified, false);
  Theorem evaluated = fol_evaluate(w, body);
  known =
      meet_rewrite(known, fol_equal(get_thm(known)->y, get_thm(evaluated)->f));
  known = meet_rewrite(known, proof_symm(evaluated));
  known = meet_rewrite(known, proof_symm(quant_all_counterexample(body)));
  known = meet_rewrite(known, fol_equal(quant_all(body), quantified));
  return theory_scratch_return(mark, known);
}

static Theorem existence_law(Symbol witness, Symbol body, Symbol unused) {
  (void)unused;
  return meet_from_implication(quant_exists_intro(witness, body));
}
Theorem meet_exists_intro(Symbol quantified, Symbol witness, Theorem known) {
  ScratchMark mark = theory_scratch_mark();
  Symbol body = fol_body(quantified, true);
  Theorem evaluated = fol_evaluate(witness, body);
  known =
      meet_rewrite(known, fol_equal(get_thm(known)->y, get_thm(evaluated)->f));
  known = meet_rewrite(known, proof_symm(evaluated));
  static const ProofRecipe law = {
      .name = "meet exists introduction", .arity = 2, .derive = existence_law};
  known = meet_chain(known, proof_recipe_apply(&law, witness, body, Y));
  known = meet_rewrite(known, fol_equal(quant_exists(body), quantified));
  return theory_scratch_return(mark, known);
}
