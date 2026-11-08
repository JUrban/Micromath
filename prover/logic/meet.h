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
Theorem meet_apply(Theorem implication,Theorem argument); /* M<=A->B, M<=A -> M<=B */
Theorem meet_curry(Symbol guard,Symbol assumption,Theorem body); /* (M&A)<=B -> M<=A->B */
Theorem meet_rewrite(Theorem ab,Theorem equality); /* A<=B, B=C -> A<=C */
/* Shared balanced-conjunction descent, also used by SAT clause extraction.
 * Given C=And(C,node) and node=And(a,b), derive both C=And(C,a/b), sharing
 * the packing and substitution work. Results have scratch lifetime. */
typedef struct { Theorem left,right,inner,outer; } MeetDescent;
MeetDescent meet_prepare_descent(void);
Theorem meet_descend_both(const MeetDescent *,Theorem parent,Theorem definition);
/* The second child is in the slot immediately following the returned first. */
Theorem meet_descend_one(const MeetDescent *,Theorem parent,Theorem definition,bool second);
Theorem meet_refute(Theorem positive,Theorem negative); /* A<=B, A<=!B -> True=!A */
Theorem meet_refute_false(Theorem afalse);
#endif
