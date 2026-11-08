#ifndef MICROMATH_MEET_EQUALITY_H
#define MICROMATH_MEET_EQUALITY_H
#include "prover/logic/meet.h"
/* Equality-predicate reasoning with M=And(M,claim) throughout replay.
 * Implication proofs are used only to prepare reusable templates. */
Theorem meet_eq_congruence(Symbol operation, Theorem first, Theorem second);
Theorem meet_eq_rewrite(Theorem statement, Theorem equality);
#endif
