#ifndef SAT_EQUALITY_H
#define SAT_EQUALITY_H
#include "prover/logic/bool.h"

/* All results are raw kernel equalities. False facts use False=And(mask,x).
 * Prepare once inside recording. Per-step routines return scratch handles. */
void sat_equality_prepare(void);
Theorem sat_not(Symbol x);                 /* normalized(x's complement)=Not(x,x) */
Theorem sat_and(Symbol a, Symbol b);        /* normalized product=And(a,b) */
Theorem sat_false_or(Theorem clause, Theorem left, Theorem right);
typedef struct { Symbol pair; Theorem first,second,truth; } SatOrCache;
void sat_packed_arguments(Symbol first,Symbol second,Symbol third,SatOrCache *cache,
                          Theorem *a,Theorem *b,Theorem *m);
void sat_or_cache_release(SatOrCache *cache);
/* Lazily retain the two reusable projection certificates for this OR node.
 * First use normally costs 14 calls; subsequent uses cost 9. */
Theorem sat_false_or_cached(Theorem clause, Theorem left, Theorem right, SatOrCache *cache);
/* A binary clause plus one false literal directly yields the other unit.
 * premise is mask=And(mask,clause), or the globally true clause. */
Theorem sat_unit_binary(Theorem clause,Theorem known,Theorem premise,bool right,SatOrCache *cache);
/* Terminal binary hint: consume both false literals and the clause premise. */
Theorem sat_conflict_binary(Theorem clause,Theorem left,Theorem right,Theorem premise,SatOrCache *cache);
/* Degenerate binary unit (A || A), with no other literal to falsify. */
Theorem sat_unit_duplicate(Theorem clause,Symbol mask,Theorem premise);
Theorem sat_false_split(Theorem clause, Theorem parent, bool right);
/* Both children in consecutive scratch slots; share packing and parent proof.
 * Normally 23 calls per OR node (one fewer if its packing pair already exists). */
Theorem sat_false_split_both(Theorem clause, Theorem parent);
Theorem sat_false_weaken(Theorem fact, Symbol extra);
Theorem sat_absorb_weaken(Theorem fact, Symbol extra);
Theorem sat_block(Symbol mask, Symbol literal, bool negated_first);
/* mask=And(mask,clause) -> False=And(mask,normalized Not(clause)).
 * Separate positive/negative schemas avoid double negation; a single mutable
 * reserved certificate shares False's diagonal instantiation for the mask. */
Theorem sat_unit_global(Theorem absorption);
/* False=And(mask,!clause) -> mask=And(mask,clause). Six warm calls for an
 * existing ordinary complement; one reusable right-identity proof per mask. */
Theorem sat_finish(Symbol cnf, Symbol clause, Theorem false_complement);
Theorem sat_opposites(Theorem positive, Theorem negative, Symbol variable);
Theorem sat_false_alias(Theorem fact, Theorem alias);
Theorem sat_false_collapse(Theorem false_fact, Theorem absorption);
/* False=And(mask,clause), True=clause(X,Y) -> False=mask(X,Y). */
Theorem sat_false_global(Theorem fact, Theorem truth);
/* false=mask(X,Y), plus mask=And(a,b), gives false=And(a,b). */
Theorem sat_false_unfold(Theorem equality, Theorem application);
#endif
