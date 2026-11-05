#ifndef MICROMATH_PROVER_LOGIC_MEET_H
#define MICROMATH_PROVER_LOGIC_MEET_H
#include "prover/logic/bool.h"

/* An order proof is the raw kernel theorem A=And(A,B), expressing A<=B.
 * All operations below keep this form, including for unrounded Booleans. */
Theorem meet_from_implication(Theorem implication); /* prepare a reusable law */
Theorem meet_from_truth(Symbol guard,Theorem truth); /* True=B -> A<=B */
Theorem meet_projection(Symbol a,Symbol b,bool second);
Theorem meet_chain(Theorem ab,Theorem bc);
Theorem meet_conjoin(Theorem ab,Theorem ac);
Theorem meet_rewrite(Theorem ab,Theorem equality); /* A<=B, B=C -> A<=C */
Theorem meet_refute(Theorem positive,Theorem negative); /* A<=B, A<=!B -> True=!A */
Theorem meet_refute_false(Theorem afalse);
#endif
