#ifndef MICROMATH_REGULARITY_PROOFS_H
#define MICROMATH_REGULARITY_PROOFS_H
#include "prover/core/theory.h"
/* True = not(and(in(a,b),and(in(b,c),in(c,a)))).
 * A shared regularity proof; no transitive closure or ranks are needed. */
Theorem set_no_three_cycle(Symbol a,Symbol b,Symbol c);
#endif
