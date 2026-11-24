#ifndef MICROMATH_PROVER_SET_PAIRS_H
#define MICROMATH_PROVER_SET_PAIRS_H
#include "definitions/pairs.h"
/* Kernel equality: eq({{a},{a,b}},{{c},{c,d}}) = eq(a,c) && eq(b,d).
 * The set constructors are expanded; no arithmetic prerequisite is needed. */
Theorem set_kuratowski_injective(Symbol a,Symbol b,Symbol c,Symbol d);
/* Kernel equality: kuratowskiUnpair(kuratowskiPair(a,b)) = pair(a,b).
 * Applies only to encoded pairs, never asserting eta on arbitrary objects. */
Theorem set_kuratowski_decode(DefinitionState *,Symbol a,Symbol b);
#endif
