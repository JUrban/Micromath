#ifndef MICROMATH_PROVER_LOGIC_SIGNED_H
#define MICROMATH_PROVER_LOGIC_SIGNED_H
#include "prover/logic/bool.h"

typedef struct { Symbol pair; Theorem first,second,truth; } SignedPacking;
void signed_packed_arguments(Symbol first,Symbol second,Symbol third,SignedPacking *cache,
                             Theorem *a,Theorem *b,Theorem *m);
void signed_packing_release(SignedPacking *cache);

/* A fact is M=filter(M,A): And for true A, Diff for false A.
 * Diff and the signed clause operators are definitions, never axioms. */
void signed_begin(void);
/* Derive the fixed library inside recording, before problem-specific work. */
void signed_prepare(void);
void signed_end(void);
Symbol signed_filter(bool negative);
Symbol signed_operator(unsigned signs); /* bit 0/1 negates left/right */
Theorem signed_expand(unsigned signs,Symbol a,Symbol b);
/* Retain an imported clause's symbol, proving its alternative signed body. */
Theorem signed_import(unsigned signs,Theorem clause,Symbol a,Symbol b);
/* Eight warm calls for a join or a two-child split; nine for a unit.
 * A unit premise may also be True=clause(X,Y); cache must be non-null. */
Theorem signed_join(unsigned signs,Theorem clause,Theorem left,Theorem right,SignedPacking *cache);
Theorem signed_unit(unsigned signs,Theorem clause,Theorem known,Theorem premise,bool right,SignedPacking *cache);
void signed_split(unsigned signs,Theorem clause,Theorem parent,SignedPacking *cache,Theorem children[2]);
Theorem signed_block(Theorem mask); /* mask=filter(A,B) -> mask=filter(mask,B) */
Theorem signed_weaken(Theorem fact,Theorem mask);
Theorem signed_parent(Theorem mask); /* N=filter(M,A) -> N=And(N,M) */
Theorem signed_chain(Theorem inclusion,Theorem fact); /* N<=M, M=filter(M,A) -> N=filter(N,A) */
Theorem signed_finish(Symbol mask,Symbol value,bool negative,Theorem zero);
Theorem signed_refute(Theorem positive,Theorem negative);
Theorem signed_false(Symbol mask); /* mask=Diff(mask,False) */
Theorem signed_truth(Symbol mask,Theorem truth);
Theorem signed_negative_unit(Theorem fact,Theorem negation);
Theorem signed_exfalso(Theorem zero,Symbol value,bool negative);
#endif
