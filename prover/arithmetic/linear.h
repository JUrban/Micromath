#ifndef MICROMATH_INTEGER_LINEAR_H
#define MICROMATH_INTEGER_LINEAR_H
#include "theorems.h"
#include "numerals.h"
Theorem integer_equation(DefinitionState *,const char *,Symbol,Symbol);
Theorem integer_open(DefinitionState *,Symbol,Symbol,Symbol);
Theorem integer_normalized(DefinitionState *,Symbol);
Theorem integer_add_cancel(DefinitionState *,Symbol a,Symbol b); /* (a-b)+b=toInt(a) */
/* All comparisons use normalized integer inputs. */
Theorem integer_le_add(DefinitionState *,Symbol a,Symbol b,Symbol c,Symbol d);
Theorem integer_le_scale(DefinitionState *,Symbol a,Symbol b,Symbol n);
Theorem integer_le_translate(DefinitionState *,Symbol a,Symbol b,Symbol c);
Theorem integer_eq_order(DefinitionState *,Symbol a,Symbol b);
Theorem integer_less_discrete(DefinitionState *,Symbol a,Symbol b);
/* le(e*d,b) && natural(d) && less(b,(q+1)*d) -> le(e,q). */
Theorem integer_round_cut(DefinitionState *,Symbol e,Symbol d,Symbol q,Symbol b);
/* Signed canonical numerals; comparison follows from a positive difference. */
Theorem integer_numeral_less(DefinitionState *,NumeralProver *,Symbol a,Symbol b);
#endif
