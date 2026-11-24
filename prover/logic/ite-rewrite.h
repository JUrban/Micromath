#ifndef MICROMATH_PROVER_LOGIC_ITE_REWRITE_H
#define MICROMATH_PROVER_LOGIC_ITE_REWRITE_H
#include "prover/logic/guarded.h"

/* Explicit alternative representations; intermediate operations never switch
 * backends. In ite mode proof is I(gate,left,right)=right, with a separate
 * Boolean support condition -> gate. In predicate mode proof is
 * True=Impl(condition,eq(left,right)). Both handles have scratch lifetime. */
typedef struct {
  Symbol condition, left, right;
  Theorem proof;
  bool selection;
  Symbol gate; /* ite condition; may be smaller than the ambient condition */
  Theorem support; /* True=Impl(condition,gate), or zero when they coincide */
} ConditionalEquation;
/* Ite is the default. Select a backend before starting a proof/recipe scope. */
void conditional_equations_use_ite(bool enabled);
bool conditional_equations_are_ite(void);
/* Preserve BOTH handles when returning from a caller-owned scratch frame. */
ConditionalEquation conditional_return(ScratchMark mark, ConditionalEquation a);
ConditionalEquation conditional_selection(Symbol c, Symbol a, Symbol b, Theorem selection);
/* Start from eq_select(a,b) under eq(a,b); retain guarded as support without
 * converting it to a selection under its (possibly unrounded) ambient guard. */
ConditionalEquation conditional_equation(Theorem guarded);
/* Materialize I(condition,left,right)=right, consuming the checked support
 * implication when the stored selection uses a different gate. No roundedness
 * premise or conversion to the equality predicate is needed. */
Theorem conditional_selection_proof(ConditionalEquation);
ConditionalEquation conditional_refl(Symbol guard, Symbol value);
ConditionalEquation conditional_symmetry(ConditionalEquation a);
ConditionalEquation conditional_transitive(ConditionalEquation a, ConditionalEquation b);
ConditionalEquation conditional_congruence(Symbol op, ConditionalEquation a, ConditionalEquation b);
ConditionalEquation conditional_argument(Symbol op, ConditionalEquation a, Symbol fixed, bool second);
/* Substitution in let's value only. The body may be an arbitrary function. */
ConditionalEquation conditional_let(ConditionalEquation a, Symbol body);
ConditionalEquation conditional_endpoints(ConditionalEquation a, Theorem left, Theorem right);
/* Boolean goals require the selection gate, not the ambient condition, to
 * be rounded. A requested equality goal is proved by native ite propagation
 * through Eq from reflexivity; it is not an intermediate representation. */
Theorem conditional_predicate(ConditionalEquation a);
/* Alternative boundary form: condition=And(condition,eq(left,right)). */
Theorem conditional_predicate_meet(ConditionalEquation a);
Theorem conditional_predicate_meet_with_round(ConditionalEquation a,Theorem proposition);
Theorem conditional_truth(Theorem statement, ConditionalEquation a);
/* Explicit proposition proof must be exactly gate=round(gate). */
Theorem conditional_predicate_with_round(ConditionalEquation a, Theorem proposition);
Theorem conditional_truth_with_round(Theorem statement, ConditionalEquation a, Theorem proposition);
/* Pure structural law used by symmetry and transitivity. */
Theorem ite_same_then(Symbol c, Symbol a, Symbol b, Symbol d);
#endif
