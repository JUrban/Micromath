#ifndef MICROMATH_INTEGER_LINEAR_H
#define MICROMATH_INTEGER_LINEAR_H
#include "theorems.h"
#include "numerals.h"
Theorem integer_equation(DefinitionState *,const char *,Symbol,Symbol);
Theorem integer_open(DefinitionState *,Symbol,Symbol,Symbol);
Theorem integer_normalized(DefinitionState *,Symbol);
Theorem integer_add_cancel(DefinitionState *,Symbol a,Symbol b); /* (a-b)+b=toInt(a) */
/* Exact equality of two expressions with the same additive normal form. */
Theorem integer_additive_equation(DefinitionState *,Symbol a,Symbol b);
/* All comparisons use normalized integer inputs. */
Theorem integer_le_add(DefinitionState *,Symbol a,Symbol b,Symbol c,Symbol d);
Theorem integer_le_scale(DefinitionState *,Symbol a,Symbol b,Symbol n);
Theorem integer_le_translate(DefinitionState *,Symbol a,Symbol b,Symbol c);
/* All premises have the same guard. A cached schema per length composes
 * endpoints[i] <= endpoints[i+1] without constructing intermediate bounds. */
Theorem integer_le_chain_many(DefinitionState *,size_t count,const Symbol *endpoints,const Theorem *premises);
/* a <= b+offset, b <= c -> a <= c+offset. An optional exact addition proof
 * c+offset=result is consumed during specialization (not rewritten afterward). */
Theorem integer_le_chain_offset(DefinitionState *,Theorem first,Theorem second,
                               Symbol a,Symbol b,Symbol c,Symbol offset,Theorem addition);
Theorem integer_eq_order(DefinitionState *,Symbol a,Symbol b);
Theorem integer_less_discrete(DefinitionState *,Symbol a,Symbol b);
/* Exact equality less(a,b) = le(add(a,1),b), also for unnormalized inputs. */
Theorem integer_less_discrete_equal(DefinitionState *,Symbol a,Symbol b);
/* le(e*d,b) && natural(d) && less(b,(q+1)*d) -> le(e,q). */
Theorem integer_round_cut(DefinitionState *,Symbol e,Symbol d,Symbol q,Symbol b);
/* Signed canonical numerals; comparison follows from a positive difference. */
Theorem integer_numeral_less(DefinitionState *,NumeralProver *,Symbol a,Symbol b);
/* Prove bound < a*b using a cheaper lower bound on positive b. The exact
 * product a*b is not evaluated. All proposed bounds are checked by proofs. */
Theorem integer_numeral_product_above(DefinitionState *,NumeralProver *,Symbol bound,Symbol a,Symbol b,Symbol lower_b);
#endif
