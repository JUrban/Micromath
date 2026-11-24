#ifndef MICROMATH_REAL_THEOREMS_H
#define MICROMATH_REAL_THEOREMS_H
#include "definitions/reals.h"
bool real_proof_available(const DefinitionChallenge *);
Theorem require_real_theorem(DefinitionState *,const DefinitionChallenge *);
/* Exact equations and truth facts from the named library. */
Theorem real_truth(DefinitionState *,const char *name,Symbol a,Symbol b);
Theorem real_equation(DefinitionState *,const char *name,Symbol a,Symbol b);
/* toReal(op(a,b)) = op(a,b), for the standard real operations. */
Theorem real_operation_normalized(DefinitionState *,Symbol op,Symbol a,Symbol b);
/* neg(neg(a)) = toReal(a); neg(0) = 0. */
Theorem real_negation_twice(DefinitionState *,Symbol a);
Theorem real_negative_zero(DefinitionState *);
/* Removing toReal from inputs of addition and negation. */
Theorem real_add_inputs_normalized(DefinitionState *,Symbol a,Symbol b);
Theorem real_sub_inputs_normalized(DefinitionState *,Symbol a,Symbol b);
Theorem real_neg_input_normalized(DefinitionState *,Symbol a);
Theorem real_mul_inputs_normalized(DefinitionState *,Symbol a,Symbol b);
/* sub(a,0)=toReal(a); toReal(1)=1. */
Theorem real_subtract_zero(DefinitionState *,Symbol a);
Theorem real_one_normalized(DefinitionState *);
/* pos(a*a)=a*a; pos(pos(a)+pos(b))=pos(a)+pos(b). */
Theorem real_square_positive_part(DefinitionState *,Symbol a);
Theorem real_positive_sum_fixed(DefinitionState *,Symbol a,Symbol b);
/* (a*a+b*b=0) implies toReal(a)=0. */
Theorem real_sum_squares_zero_first(DefinitionState *,Symbol a,Symbol b);
Theorem real_inverse_input_normalized(DefinitionState *,Symbol a);
/* Guarded a<=b -> -b<=-a / a+c<=b+c, retaining the guard. */
Theorem real_order_negated(DefinitionState *,Symbol a,Symbol b,Theorem order);
Theorem real_order_add(DefinitionState *,Symbol a,Symbol b,Symbol c,Theorem order);
/* max(toReal(a),b)=max(a,b). */
Theorem real_max_normalized_first(DefinitionState *,Symbol a,Symbol b);
/* le/less(toReal(a),toReal(b)) = le/less(a,b). */
Theorem real_comparison_inputs_normalized(DefinitionState *,Symbol op,Symbol a,Symbol b);
Theorem real_one_positive(DefinitionState *); /* True = realLess(0,1). */
/* Multiplication preserves weak/strict order under a nonnegative/positive
 * multiplier, respectively. Arguments use totalized real arithmetic. */
void real_ordered_product_prepare(DefinitionState *);
Theorem real_order_multiply(DefinitionState *,Symbol a,Symbol b,Symbol c,Theorem order,Theorem nonnegative);
Theorem real_strict_multiply(DefinitionState *,Symbol a,Symbol b,Symbol c,Theorem order,Theorem positive);
/* c*inv(c) = 1, under 0<c. */
Theorem real_positive_inverse_product(DefinitionState *,Symbol c,Theorem positive);
/* (a*c)*inv(c) = toReal(a), under 0<c. */
Theorem real_positive_product_cancel(DefinitionState *,Symbol a,Symbol c,Theorem positive);
#endif
