#ifndef MICROMATH_LIA_NORMALIZE_H
#define MICROMATH_LIA_NORMALIZE_H
#include "linear-normalize.h"
#include "prover/arithmetic/linear.h"
typedef struct { DefinitionState *s;NumeralProver *numbers;LinearNormalizer *linear; } LiaNormalizer;
LiaNormalizer *lia_normalizer_begin(DefinitionState *);
void lia_normalizer_end(LiaNormalizer *);
Theorem lia_equal(LiaNormalizer *,Symbol a,Symbol b);
#endif
