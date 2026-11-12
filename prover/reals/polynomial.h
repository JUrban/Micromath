#ifndef MICROMATH_REAL_POLYNOMIAL_H
#define MICROMATH_REAL_POLYNOMIAL_H
#include "definitions/reals.h"
/* Prove an identity using only real ring laws. Leaves must be zero or listed
 * atoms, with checked equations toReal(atom)=atom. Recognizes add/sub/mul/neg;
 * never unfolds a leaf or the real-number representation. All results are
 * scratch. The normalizer is intended for small algebraic library identities,
 * not large sparse linear arithmetic instances. */
Theorem real_polynomial_equal(DefinitionState *,Symbol left,Symbol right,
                             size_t count,const Symbol *atoms,const Theorem *normalized);
#endif
