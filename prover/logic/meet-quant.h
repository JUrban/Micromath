#ifndef MICROMATH_PROVER_LOGIC_MEET_QUANT_H
#define MICROMATH_PROVER_LOGIC_MEET_QUANT_H
#include "prover/logic/meet.h"

/* M = M && all(P) -> M = M && round(let(witness,P)).
 * Evaluates the resulting body with the current FOL folding scopes.
 * The quantified claim must have an explicit all/allImpl head. */
Theorem meet_all_eliminate(Theorem known, Symbol witness);
/* Checks the premise at the actual counterexample selected for quantified;
 * M is preserved, so no unrestricted generalization rule is assumed. */
Theorem meet_all_intro(Symbol quantified, Theorem at_counterexample);
Theorem meet_exists_intro(Symbol quantified, Symbol witness,
                          Theorem at_witness);
/* A <= B as an unconditional equation between predicate bodies implies
 * all(A) <= all(B), or exists(A) <= exists(B). Bodies stay opaque. */
Theorem meet_quantifier_mono(Theorem order, bool exists);
#endif
