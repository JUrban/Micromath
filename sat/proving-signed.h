#ifndef SAT_PROVING_SIGNED_H
#define SAT_PROVING_SIGNED_H
#include "equality.h"

/* A fact is M=filter(M,A): And for true A, Diff for false A.
 * Diff and the signed clause operators are definitions, never axioms. */
void sat_signed_begin(void);
/* Derive the fixed library inside recording, before problem-specific work. */
void sat_signed_prepare(void);
void sat_signed_end(void);
Symbol sat_signed_filter(bool negative);
Symbol sat_signed_operator(unsigned signs); /* bit 0/1 negates left/right */
Theorem sat_signed_expand(unsigned signs,Symbol a,Symbol b);
/* Retain an imported clause's symbol, proving its alternative signed body. */
Theorem sat_signed_import(unsigned signs,Theorem clause,Symbol a,Symbol b);
/* Eight warm calls for a join or a two-child split; nine for a unit.
 * A unit premise may also be True=clause(X,Y); cache must be non-null. */
Theorem sat_signed_join(unsigned signs,Theorem clause,Theorem left,Theorem right,SatOrCache *cache);
Theorem sat_signed_unit(unsigned signs,Theorem clause,Theorem known,Theorem premise,bool right,SatOrCache *cache);
void sat_signed_split(unsigned signs,Theorem clause,Theorem parent,SatOrCache *cache,Theorem children[2]);
Theorem sat_signed_block(Theorem mask); /* mask=filter(A,B) -> mask=filter(mask,B) */
Theorem sat_signed_weaken(Theorem fact,Theorem mask);
Theorem sat_signed_finish(Symbol mask,Symbol value,bool negative,Theorem zero);
Theorem sat_signed_refute(Theorem positive,Theorem negative);
Theorem sat_signed_false(Symbol mask); /* mask=Diff(mask,False) */
Theorem sat_signed_truth(Symbol mask,Theorem truth);
Theorem sat_signed_negative_unit(Theorem fact,Theorem negation);
Theorem sat_signed_exfalso(Theorem zero,Symbol value,bool negative);
#endif
