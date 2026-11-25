#ifndef MICROMATH_FOUR_COLOR_COLOR_BITS_PROOFS_H
#define MICROMATH_FOUR_COLOR_COLOR_BITS_PROOFS_H
#include "definitions/definition.h"
/* Prepared native templates. Borrowed scratch handles: keep the preparation
 * scope alive through all instances. No per-instance metadata lookup or fold.
 * Each template concludes one exact DiagramInput clause, under inequality
 * (edge) or equality (contract). Extract rows once, never at graph runtime. */
typedef struct { Theorem edge[4],contract[4][2]; } FourColorClauseLemmas;
FourColorClauseLemmas four_color_clauses_prepare(DefinitionState *);
Theorem four_color_clauses_instance(Theorem schema,Symbol a,Symbol b);
/* Exact one-hot clauses: the right-associated four-color disjunction, then
 * the six negative pairs in lexicographic order. These are Boolean theorems
 * about the two rounded bits; they need no ordinal/color-case preparation. */
void four_color_onehot_prepare(DefinitionState *,Theorem rows[7]);
/* Native kernel equations bitAtom(X,k) = eq(toColor(X),k). */
void four_color_codec_prepare(DefinitionState *,Theorem rows[4]);
/* Native digit = toColor(digit,digit), for the four fixed digits only. */
void four_color_clamp_prepare(DefinitionState *,Theorem rows[4]);
#endif
