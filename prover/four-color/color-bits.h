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
Theorem four_color_decoded_codec(DefinitionState *,unsigned);
Theorem four_color_decoded_codecs(DefinitionState *);
/* If both observed bits are rounded, the raw color test itself equals the
 * equality predicate for the decoded color (not merely after roundBool). */
Theorem four_color_rounded_codec(DefinitionState *,unsigned);
Theorem four_color_rounded_codecs(DefinitionState *);
Theorem four_color_support_codec(DefinitionState *,unsigned);
Theorem four_color_support_codecs(DefinitionState *);
Theorem four_color_support_edge(DefinitionState *);
Theorem four_color_support_boundary(DefinitionState *);
/* True = in(diagramSupportColor(paths,input),fourColors), without hypotheses. */
Theorem four_color_support_member(DefinitionState *,Symbol paths,Symbol input);
Theorem four_color_support_disjoint(DefinitionState *);
Theorem four_color_decoded_member(DefinitionState *,Symbol paths,Symbol bits);
Theorem four_color_xor_diagonal(DefinitionState *,Symbol value);
Theorem four_color_bit_reconstruction(DefinitionState *);
Theorem four_color_xor_bits(DefinitionState *);
Theorem four_color_xor_cancel(DefinitionState *);
Theorem four_color_xor_clamp(DefinitionState *); /* toColor(xor(X,Y))=xor(X,Y) */
Theorem four_color_xor_commutative(DefinitionState *);
/* X=(a,b),Y=c. Both equations hold on arbitrary objects, through toColor. */
Theorem four_color_xor_associative(DefinitionState *);
Theorem four_color_xor_zero(DefinitionState *); /* xor(X,0)=toColor(X) */
/* Shared fixed four-color tables, independent of graph data. */
Theorem four_color_digit_equal(DefinitionState *,unsigned,unsigned);
Theorem four_color_clamp_digit(DefinitionState *,unsigned);
Theorem four_color_xor_digit(DefinitionState *,unsigned,unsigned);
Theorem four_color_cases(DefinitionState *,Symbol);
/* True = in(toColor(value),fourColors). */
Theorem four_color_member(DefinitionState *,Symbol value);
/* Exact in(x,nonzeroColors) = eq(x,1) || (eq(x,2) || eq(x,3)). */
Theorem four_color_nonzero_membership(DefinitionState *,Symbol);
/* Exact !(eq(x,i) && eq(x,j)) = True for distinct four-color digits. */
Theorem four_color_tests_exclusive(DefinitionState *,Symbol,unsigned,unsigned);
/* X=(a,b),Y=c: if b,c are clamped, eq(xor(a,b),c)=eq(b,xor(a,c)). */
Theorem four_color_xor_target(DefinitionState *);
#endif
