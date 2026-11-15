#ifndef MICROMATH_NUMERAL_DEFINITIONS_H
#define MICROMATH_NUMERAL_DEFINITIONS_H
#include "definition.h"

/* Canonical nonnegative integer terms. Decimal input is nonempty digits only;
 * leading zeros are allowed. Uses false/true for 0/1 and set.Two for 2.
 * For n>=2, split at the largest power-of-two bit position k<=floor(log2 n):
 * n=a*2^k+b, 0<a<2^k, 0<=b<2^k. The radix is square^log2(k)(two).
 * Encode the digits as digiCons_r(a,b), with digiCons_r(1,0) sharing r.
 * Definitions only, shared through
 * DefinitionState; no proof rules or additional axioms are used. */
Symbol definition_numeral(DefinitionState *, const char *decimal);
Symbol definition_numeral_u64(DefinitionState *, uint64_t);
/* digiCons_r(X,Y) = intAdd(intMul(X,r),Y). digiCons3 has radix
 * square^3(Two)=256. The (1,0) block shares the existing radix node.
 * Zero and one use their Boolean constants. No additional axioms. */
Symbol definition_numeral_digicons(DefinitionState *, Symbol radix);
/* Structural recognition. Zero means
 * no match. Callers must also validate that the returned radix is a power. */
Symbol definition_numeral_digicons_radix(DefinitionState *, Symbol constructor);
#endif
