#ifndef SAT_EQUALITY_H
#define SAT_EQUALITY_H
#include "proving-bool.h"

/* All results are raw kernel equalities. False facts use False=And(mask,x).
 * Prepare once inside recording. Per-step routines return scratch handles. */
void sat_equality_prepare(void);
Theorem sat_not(Symbol x);                 /* normalized(x's complement)=Not(x,x) */
Theorem sat_and(Symbol a, Symbol b);        /* normalized product=And(a,b) */
Theorem sat_false_or(Theorem clause, Theorem left, Theorem right);
typedef struct { Symbol pair; Theorem first,second; } SatOrCache;
/* Lazily retain the two reusable projection certificates for this OR node.
 * First use normally costs 14 calls; subsequent uses cost 9. */
Theorem sat_false_or_cached(Theorem clause, Theorem left, Theorem right, SatOrCache *cache);
Theorem sat_false_split(Theorem clause, Theorem parent, bool right);
Theorem sat_false_weaken(Theorem fact, Symbol extra);
Theorem sat_absorb_weaken(Theorem fact, Symbol extra);
Theorem sat_block(Symbol mask, Symbol literal, bool negated_first);
Theorem sat_finish(Symbol cnf, Symbol clause, Theorem false_complement);
Theorem sat_opposites(Theorem positive, Theorem negative, Symbol variable);
Theorem sat_false_alias(Theorem fact, Theorem alias);
Theorem sat_false_collapse(Theorem false_fact, Theorem absorption);
/* False=And(mask,clause), True=clause(X,Y) -> False=mask(X,Y). */
Theorem sat_false_global(Theorem fact, Theorem truth);
/* false=mask(X,Y), plus mask=And(a,b), gives false=And(a,b). */
Theorem sat_false_unfold(Theorem equality, Theorem application);
#endif
