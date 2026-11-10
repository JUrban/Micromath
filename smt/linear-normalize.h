#ifndef MICROMATH_LINEAR_NORMALIZE_H
#define MICROMATH_LINEAR_NORMALIZE_H
#include "lra-encoding.h"
typedef struct { Symbol numerator,denominator; } LinearNumber;
typedef struct LinearNormalizer LinearNormalizer;
/* Ring-specific proofs and numeric calculation. The balanced collection
 * algorithm itself knows neither rationals nor integers. */
typedef struct {
  void *data;
  Symbol add,mul,sub,div,neg,inv,to,numeral_neg;
  const char *exchange_key,*shuffle_key,*collect_key;
  Theorem (*equation)(void *,const char *,Symbol,Symbol);
  Theorem (*open)(void *,Symbol,Symbol,Symbol);
  Theorem (*normalized)(void *,Symbol,Symbol,Symbol);
  Theorem (*negative_factor)(void *,Symbol,Symbol); /* neg(a*b)=neg(a)*b */
  Symbol (*value)(void *,LinearNumber);
  Theorem (*number_normalized)(void *,LinearNumber);
  Theorem (*add_numbers)(void *,LinearNumber,LinearNumber,LinearNumber *);
  Theorem (*mul_numbers)(void *,LinearNumber,LinearNumber,LinearNumber *);
  Theorem (*negate_number)(void *,LinearNumber,LinearNumber *);
  bool (*read_number)(void *,Symbol,LinearNumber *);
  bool (*constant_is_zero)(void *,Symbol); /* untrusted planning only */
  Theorem (*inverse_number)(void *,LinearNumber,LinearNumber *);
} LinearArithmetic;
LinearNormalizer *linear_normalizer_begin(const LinearArithmetic *);
void linear_normalizer_end(LinearNormalizer *);
Theorem linear_identity(LinearNormalizer *,Symbol);
/* Collect coefficients, allowing uncancelled variables in the result. */
Theorem linear_polynomial_expression(LinearNormalizer *,Symbol);
/* Cancel variables exactly, retaining unevaluated constant arithmetic. */
Theorem linear_constant_expression(LinearNormalizer *,Symbol);
Theorem linear_constant(LinearNormalizer *,Symbol,LinearNumber *);
#endif
