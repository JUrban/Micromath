#ifndef MICROMATH_ARITHMETIC_DEFINITIONS_H
#define MICROMATH_ARITHMETIC_DEFINITIONS_H
#include "set-theory.h"
Symbol require_natural_parity(DefinitionState *);
Symbol require_integer(DefinitionState *);
Symbol require_to_int(DefinitionState *);
Symbol require_negative_natural(DefinitionState *);
Symbol require_integer_abs(DefinitionState *);
Symbol require_integer_neg(DefinitionState *);
Symbol require_integer_successor(DefinitionState *);
Symbol require_integer_predecessor(DefinitionState *);
Symbol require_integer_nat_add(DefinitionState *);
Symbol require_integer_add(DefinitionState *);
/* X=count, Y=offset: function i -> toNat(Y)+i on toNat(X). */
Symbol require_natural_shift(DefinitionState *);
Symbol require_integer_sub(DefinitionState *);
Symbol require_integer_nat_mul(DefinitionState *);
Symbol require_integer_mul(DefinitionState *);
Symbol require_integer_square(DefinitionState *);
Symbol require_integer_pow(DefinitionState *);
Symbol require_integer_less(DefinitionState *);
Symbol require_integer_le(DefinitionState *);
Symbol require_integer_min(DefinitionState *);
Symbol require_integer_max(DefinitionState *);
/* Components of the combined ordered-ring challenge, in construction order. */
const char *const *arithmetic_ordered_ring_laws(size_t *count);
const DefinitionChallenge *arithmetic_challenges(size_t *count);
const DefinitionChallenge *arithmetic_challenge(const char *name);
Symbol require_integer_finite_sum(DefinitionState *);
#endif
