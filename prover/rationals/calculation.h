#ifndef MICROMATH_RATIONAL_CALCULATION_H
#define MICROMATH_RATIONAL_CALCULATION_H
#include "definitions/rationals.h"
/* A concrete fraction. The numerator is a signed canonical integer numeral;
 * the denominator is a nonzero canonical natural numeral. Denominator one
 * uses the numerator itself, and zero always uses false. */
typedef struct { Symbol numerator,denominator; } RationalNumber;
typedef struct RationalCalculator RationalCalculator;
typedef struct {
  uint64_t requests,hits,builds,loaded,full;
  size_t entries;
} RationalCalculationStats;
RationalCalculator *rational_calculator_begin(DefinitionState *);
void rational_calculator_end(RationalCalculator *);
/* Up to 256 exact calculations whose input |numerators| and denominators
 * are below 16. Entries are unconditional and can be reused across conflicts.
 * Named entries also survive an explicitly saved prover state. */
void rational_calculator_cache_small(RationalCalculator *,bool enabled);
RationalCalculationStats rational_calculator_stats(const RationalCalculator *);
Symbol rational_number_value(RationalCalculator *,RationalNumber);
/* Exact operation(input values) = output value, all replayed by the kernel.
 * Addition plans an LCM denominator; multiplication cross-cancels before
 * evaluating products. Results are reduced by checked factorizations.
 * For compact numerals exceeding the expansion budget, structural arithmetic
 * remains available and a result may be an unreduced exact fraction.
 * Numerator arithmetic shares the existing small numeral caches. */
Theorem rational_calculate_add(RationalCalculator *,RationalNumber,RationalNumber,RationalNumber *out);
Theorem rational_calculate_negate(RationalCalculator *,RationalNumber,RationalNumber *out);
Theorem rational_calculate_mul(RationalCalculator *,RationalNumber,RationalNumber,RationalNumber *out);
Theorem rational_calculate_inverse(RationalCalculator *,RationalNumber,RationalNumber *out);
Theorem rational_calculate_div(RationalCalculator *,RationalNumber,RationalNumber,RationalNumber *out);
Theorem rational_number_normalized(RationalCalculator *,RationalNumber); /* toRat(value)=value */
Theorem rational_number_times_denominator(RationalCalculator *,RationalNumber); /* value*d=n */
/* Canonical natural coefficients: positive part is identity; the latter
 * two results require n>0 and prove nonzero / not(n<=0), respectively. */
Theorem rational_natural_positive_part(RationalCalculator *,Symbol n);
Theorem rational_natural_nonzero(RationalCalculator *,Symbol n);
Theorem rational_natural_not_le_zero(RationalCalculator *,Symbol n);
/* Untrusted syntax/zero planning; these functions grant no theorem. */
bool rational_number_read(RationalCalculator *,Symbol,RationalNumber *);
bool rational_expression_is_zero(RationalCalculator *,Symbol);
/* Exact True = not(value <= 0), for positive numerator and denominator. */
Theorem rational_number_not_le_zero(RationalCalculator *,RationalNumber);
/* Optional checked True = not(expression <= 0), or 0 for the exact path. */
Theorem rational_expression_positive(RationalCalculator *,Symbol);
#endif
