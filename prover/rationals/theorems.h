#ifndef MICROMATH_RATIONAL_THEOREMS_H
#define MICROMATH_RATIONAL_THEOREMS_H
#include "definitions/rationals.h"
bool rational_proof_available(const DefinitionChallenge *);
Theorem require_rational_theorem(DefinitionState *,const DefinitionChallenge *);
/* Instantiate named library results without unfolding arithmetic definitions.
 * equation requires an equality conclusion; implication requires an arrow. */
/* Open only the outer definition, substituting its body composition. */
Theorem rational_open(DefinitionState *,Symbol operation,Symbol x,Symbol y);
Theorem rational_truth(DefinitionState *,const char *name,Symbol x,Symbol y);
Theorem rational_equation(DefinitionState *,const char *name,Symbol x,Symbol y);
Theorem rational_implication(DefinitionState *,const char *name,Symbol x,Symbol y);
/* toRat(op(x,y))=op(x,y), for the standard rational operations. */
Theorem rational_operation_normalized(DefinitionState *,Symbol op,Symbol x,Symbol y);
/* a + -(a+b) = -b, with no type premises. */
Theorem rational_add_negative_sum(DefinitionState *,Symbol a,Symbol b);
/* neg(a*b)=neg(a)*b, with no type premises. */
Theorem rational_negative_product(DefinitionState *,Symbol a,Symbol b);
/* Explicit witnesses for z < a+b; all facts retain the input guard. */
typedef struct {
  Symbol first,second;
  Theorem rational_first,rational_second,first_bound,second_bound,below;
} RationalSumApproximation;
RationalSumApproximation rational_sum_approximate(DefinitionState *,Symbol a,Symbol b,Symbol z,Theorem below);
/* op(toRat(a),toRat(b))=op(a,b), for ratLe and ratLess. */
Theorem rational_comparison_normalized(DefinitionState *,Symbol op,Symbol a,Symbol b);
/* less(a-b,c) = less(a,c+b), unconditionally. */
Theorem rational_less_subtract(DefinitionState *,Symbol a,Symbol b,Symbol c);
/* op(-b,-a)=op(a,b), for ratLe and ratLess. */
Theorem rational_comparison_negated(DefinitionState *,Symbol op,Symbol a,Symbol b);
/* op(toRat(a),b)=op(a,b), for ratLe and ratLess. */
Theorem rational_comparison_normalize_first(DefinitionState *,Symbol op,Symbol a,Symbol b);
/* op(a,-b)=op(b,-a), for ratLe and ratLess. */
Theorem rational_comparison_negative_swap(DefinitionState *,Symbol op,Symbol a,Symbol b);
/* ratMax(a,0)=ratPos(a). */
Theorem rational_maximum_zero(DefinitionState *,Symbol a);
/* True=le(a,ratMax(a,b)). */
Theorem rational_maximum_upper(DefinitionState *,Symbol a,Symbol b);
/* True=le(a,ratPos(a)); guarded nonnegative scaling and product bounds. */
Theorem rational_positive_part_upper(DefinitionState *,Symbol a);
Theorem rational_scale_nonnegative(DefinitionState *,Symbol a,Symbol b,Symbol c,Theorem order,Theorem nonnegative);
/* ua: u<=a, vb: v<=b, nonnegative_v: 0<=v; concludes u*v<=pos(a)*pos(b). */
Theorem rational_product_upper(DefinitionState *,Symbol a,Symbol b,Symbol u,Symbol v,Theorem ua,Theorem vb,Theorem nonnegative_v);
Theorem rational_positive_product_nonnegative(DefinitionState *,Symbol a,Symbol b);
/* Prepare the bound recipes before opening local formula-folding scopes. */
void rational_prepare_product_bounds(DefinitionState *);
/* Under 0<=a, ratPos(a)=toRat(a); preserves the supplied guard. */
Theorem rational_positive_part_identity(DefinitionState *,Symbol a,Theorem nonnegative);
Theorem rational_positive_part_nonnegative(DefinitionState *,Symbol a);
/* Strict positivity implies toRat(a) != 0, preserving the guard. */
Theorem rational_positive_nonzero(DefinitionState *,Symbol a,Theorem positive);
/* Guarded strict inequality scaled by a strictly positive value. */
Theorem rational_scale_positive(DefinitionState *,Symbol a,Symbol b,Symbol c,Theorem order,Theorem positive);
/* op(a,toRat(b))=op(a,b), for rational comparisons. */
Theorem rational_comparison_normalize_second(DefinitionState *,Symbol op,Symbol a,Symbol b);
/* A guarded natural-number fact implies rationality, through the saved
 * natural-to-integer and integer-to-rational embeddings. */
Theorem rational_natural_embedding(DefinitionState *,Theorem natural);
#endif
