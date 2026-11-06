#ifndef MICROMATH_LRA_NORMALIZE_H
#define MICROMATH_LRA_NORMALIZE_H
#include "lra-encoding.h"
#include "prover/rationals/calculation.h"
typedef struct LraNormalizer LraNormalizer;
LraNormalizer *lra_normalizer_begin(DefinitionState *);
void lra_normalizer_end(LraNormalizer *);
RationalCalculator *lra_normalizer_calculator(LraNormalizer *);
/* Proved once per source variable or operation result, never assumed from
 * SMT sorts or metadata: toRat(expression)=expression. */
Theorem lra_rational_identity(LraNormalizer *,Symbol);
/* Collect a balanced linear sum by moving each variable to the root and
 * combining its coefficients. Expected to be constant at a conflict's end. */
Theorem lra_linear_constant(LraNormalizer *,Symbol expression,RationalNumber *);
#endif
