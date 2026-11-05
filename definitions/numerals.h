#ifndef MICROMATH_NUMERAL_DEFINITIONS_H
#define MICROMATH_NUMERAL_DEFINITIONS_H
#include "definition.h"

/* Canonical nonnegative integer terms. Decimal input is nonempty digits only;
 * leading zeros are allowed. Uses false/true for 0/1 and set.Two for 2.
 * For n>=2, split at the largest power-of-two bit position k<=floor(log2 n):
 * n=a*2^k+b, 0<a<2^k, 0<=b<2^k. The radix is square^log2(k)(two).
 * Omit multiplication by 1 and addition of 0. Definitions only, shared through
 * DefinitionState; no proof rules or additional axioms are used. */
Symbol definition_numeral(DefinitionState *, const char *decimal);
Symbol definition_numeral_u64(DefinitionState *, uint64_t);
#endif
