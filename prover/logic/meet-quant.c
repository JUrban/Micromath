#include "prover/logic/meet-quant.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"

Theorem meet_quantifier_mono(Theorem order, bool exists) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=*get_thm(order);
  theory_require(h.out==h.x && h.f==boolean.And,"quantifier body order");
  Symbol a=h.x,b=h.y;
  Theorem equation=proof_equation(order),result;
  if(!exists) {
    result=proof_trans(proof_diagonal_congruence(quantifiers.All,equation),quant_all_and(a,b));
    result=proof_as_application(result,boolean.And,quant_all(a),quant_all(b));
  } else {
    Symbol w=quant_choice(a),left=ite_round(ctx_let(w,a)),right=ite_round(ctx_let(w,b));
    result=proof_congruence(context.Let,proof_refl(w),equation);
    result=proof_trans(result,ctx_let_congruence(boolean.And,w,a,b));
    result=ite_rewrite(result,proof_refl(boolean.True),proof_refl(boolean.False));
    result=proof_trans(result,ite_round_boolean(boolean.And,ctx_let(w,a),ctx_let(w,b)));
    result=bool_implies_intro(left,right,proof_symm(result));
    result=proof_rewrite_arguments(result,proof_symm(quant_exists_witness(a)),proof_refl(right));
    result=bool_implication_transitive(result,quant_exists_intro(w,b));
    result=meet_from_implication(result);
  }
  return theory_scratch_return(mark,result);
}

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
