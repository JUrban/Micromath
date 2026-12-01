#ifndef MICROMATH_PROVER_CARDINALS_H
#define MICROMATH_PROVER_CARDINALS_H
#include "definitions/cardinals.h"
bool cardinal_proof_available(const DefinitionChallenge *);
Theorem require_cardinal_theorem(DefinitionState *, const DefinitionChallenge *);
/* injective(g) && (domain(g)=A && image(g)=B) -> card(A)=card(B). */
Theorem cardinal_bijection_cardinality(DefinitionState *,Symbol a,Symbol b,Symbol graph);
/* injective(h) && A subset domain(h) -> card(image(A,x. h(x)))=card(A). */
Theorem cardinal_injective_image(DefinitionState *,Symbol h,Symbol a);
/* natural(a) -> card(a)=a. */
Theorem cardinal_natural_value(DefinitionState *,Symbol a);
Theorem cardinal_truth(DefinitionState *,const char *,Symbol,Symbol);
/* card(A)=1 && x in A && y in A -> x=y. */
Theorem cardinal_one_members(DefinitionState *,Symbol a,Symbol x,Symbol y);
/* card(a) subset true, x in a, y in a -> x=y. No finiteness premise. */
Theorem cardinal_subsingleton_members(DefinitionState *,Symbol a,Symbol x,Symbol y);
/* card(A)=0 -> A=0, without a finiteness assumption. */
Theorem cardinal_zero_empty(DefinitionState *,Symbol a);
/* Under the input guard and x != y, natCard({x,y}) = 2. */
Theorem cardinal_distinct_pair_size(DefinitionState *,Symbol x,Symbol y,Theorem distinct);
#endif
