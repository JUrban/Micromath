#ifndef MICROMATH_RATIONAL_DEFINITIONS_H
#define MICROMATH_RATIONAL_DEFINITIONS_H
#include "arithmetic.h"
#include "pairs.h"
Symbol require_positive_natural(DefinitionState *);
/* Raw fraction codes: numerator is integer, denominator is positive natural.
 * Denominator one is represented by the integer itself. */
Symbol require_rational_pair(DefinitionState *);
Symbol require_rational_unpair(DefinitionState *);
Symbol require_rational_numerator(DefinitionState *);
Symbol require_rational_denominator(DefinitionState *);
Symbol require_rational_pair_valid(DefinitionState *);
Symbol require_rational_equivalent(DefinitionState *);
/* Arithmetic on raw fraction codes, before choosing a representative. */
Symbol require_rational_pair_add(DefinitionState *);
Symbol require_rational_pair_mul(DefinitionState *);
Symbol require_rational_pair_neg(DefinitionState *);
Symbol require_rational_pair_inv(DefinitionState *);
Symbol require_rational_pair_pos(DefinitionState *);
Symbol require_rational_least_denominator(DefinitionState *);
/* normalize is specified on valid raw codes; toRat accepts only canonical
 * rationals and returns zero outside them. Construct fractions by division. */
Symbol require_rational_normalize(DefinitionState *);
Symbol require_rational(DefinitionState *);
Symbol require_to_rat(DefinitionState *);
Symbol require_rational_neg(DefinitionState *);
Symbol require_rational_add(DefinitionState *);
Symbol require_rational_sub(DefinitionState *);
Symbol require_rational_mul(DefinitionState *);
Symbol require_rational_inv(DefinitionState *);
Symbol require_rational_div(DefinitionState *);
Symbol require_rational_pos(DefinitionState *);
Symbol require_rational_min(DefinitionState *);
Symbol require_rational_max(DefinitionState *);
/* Totalized order: compare toRat(X) and toRat(Y). Both return propositions. */
Symbol require_rational_le(DefinitionState *);
Symbol require_rational_less(DefinitionState *);
const DefinitionChallenge *rational_challenges(size_t *);
const DefinitionChallenge *rational_challenge(const char *);
Symbol require_rational_midpoint(DefinitionState *);
#endif
