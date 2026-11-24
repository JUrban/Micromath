#ifndef MICROMATH_PROVER_CARDINALS_H
#define MICROMATH_PROVER_CARDINALS_H
#include "definitions/cardinals.h"
bool cardinal_proof_available(const DefinitionChallenge *);
Theorem require_cardinal_theorem(DefinitionState *, const DefinitionChallenge *);
/* injective(g) && (domain(g)=A && image(g)=B) -> card(A)=card(B). */
Theorem cardinal_bijection_cardinality(DefinitionState *,Symbol a,Symbol b,Symbol graph);
/* natural(a) -> card(a)=a. */
Theorem cardinal_natural_value(DefinitionState *,Symbol a);
Theorem cardinal_truth(DefinitionState *,const char *,Symbol,Symbol);
#endif
