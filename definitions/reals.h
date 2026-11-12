#ifndef MICROMATH_REALS_DEFINITIONS_H
#define MICROMATH_REALS_DEFINITIONS_H
#include "definition.h"
/* Requires at least one universe, including on metadata cache hits. */
/* rationalCut normalizes its input with rational comparison. Cuts are
 * proper nonempty downward-closed subsets of rationals without a maximum. */
Symbol require_rational_cut(DefinitionState *);
Symbol require_dedekind_cut(DefinitionState *);
Symbol require_dedekind_cuts(DefinitionState *);
Symbol require_cut_rational(DefinitionState *);
/* Encode valid cuts, preserving rational values literally; invalid cuts -> 0. */
Symbol require_real_encode(DefinitionState *);
Symbol require_real(DefinitionState *);
Symbol require_to_real(DefinitionState *);
/* Decode toReal(X), so invalid objects decode to the zero cut. */
Symbol require_real_cut(DefinitionState *);
Symbol require_real_set(DefinitionState *);
/* Actual lower unions of the rational approximation families. Their
 * validity lemmas require cuts (and strict positivity for reciprocal). */
Symbol require_real_sum_lower_set(DefinitionState *);
Symbol require_real_neg_lower_set(DefinitionState *);
Symbol require_real_product_lower_set(DefinitionState *);
Symbol require_real_inverse_lower_set(DefinitionState *);
Symbol require_real_add(DefinitionState *);
Symbol require_real_min(DefinitionState *);
Symbol require_real_max(DefinitionState *);
Symbol require_real_neg(DefinitionState *);
Symbol require_real_sub(DefinitionState *);
Symbol require_real_pos(DefinitionState *);
Symbol require_real_positive_mul(DefinitionState *);
Symbol require_real_mul(DefinitionState *);
Symbol require_real_le(DefinitionState *);
Symbol require_real_less(DefinitionState *);
Symbol require_real_inv(DefinitionState *);
Symbol require_real_div(DefinitionState *);
Symbol require_real_upper_bound(DefinitionState *);
Symbol require_real_sup_defined(DefinitionState *);
/* Encode the union of normalized input cuts. This is the supremum for
 * nonempty bounded real sets; an invalid union (empty or unbounded) gives zero.
 * Non-real members are normalized by realCut, rather than rejected. */
Symbol require_real_sup(DefinitionState *);
/* Indexed supremum of image(A,F); F binds one context variable. */
Symbol require_real_sup_over(DefinitionState *);
const DefinitionChallenge *real_challenges(size_t *);
const DefinitionChallenge *real_challenge(const char *);

/* Rational approximation families used by negation and reciprocal suprema. */
Symbol require_real_neg_family(DefinitionState *s);
Symbol require_real_inverse_family(DefinitionState *s);

#endif
