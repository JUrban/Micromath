#ifndef MICROMATH_ARITHMETIC_THEOREMS_H
#define MICROMATH_ARITHMETIC_THEOREMS_H
#include "definitions/arithmetic.h"
bool arithmetic_proof_available(const DefinitionChallenge *);
Theorem require_arithmetic_theorem(DefinitionState *,const DefinitionChallenge *);
/* Transport a guarded equality through an arithmetic operation's first
 * argument, retaining the named operation rather than its unfolded body. */
Theorem arithmetic_congruence_first(DefinitionState *,Symbol operation,Theorem equality,Symbol fixed);
/* Evaluate a binder body while retaining the arithmetic operators needed
 * by that body as named applications. */
Theorem arithmetic_equal(DefinitionState *,Symbol first,Symbol second,Symbol operation);
Theorem arithmetic_evaluate(DefinitionState *,Symbol witness,Symbol body,Symbol operation);
Theorem arithmetic_exists_intro(DefinitionState *,Symbol quantified,Symbol witness,Theorem at_witness,Symbol operation);
Theorem arithmetic_exists_eliminate(DefinitionState *,Theorem guarded,Symbol operation);
/* Expose intSub(a,b) as intAdd(a,intNeg(b)), without expanding operands. */
Theorem arithmetic_difference_as_sum(DefinitionState *,Symbol a,Symbol b);
/* natural(n) && natural(k) && !(n<k) implies natural(n-k) && !(n<n-k). */
Theorem arithmetic_natural_difference_bounds(DefinitionState *,Symbol n,Symbol k);
/* n-(n-k) = toInt(k), without hypotheses. */
Theorem arithmetic_reflection_twice(DefinitionState *,Symbol n,Symbol k);
/* (n-(k+1))+1 = n-k. */
Theorem arithmetic_reflection_step(DefinitionState *,Symbol n,Symbol k);
/* (n+k)-n = toInt(k). */
Theorem arithmetic_translation_cancel(DefinitionState *,Symbol n,Symbol k);
/* k+(n-k) = toInt(n). */
Theorem arithmetic_difference_restore(DefinitionState *,Symbol n,Symbol k);
/* Connect the set-theoretic one to successor arithmetic. */
Theorem arithmetic_successor_zero(DefinitionState *);
Theorem arithmetic_successor_one(DefinitionState *); /* ordSucc(True) = two */
/* Under natural(n), ordSucc(n) = intAdd(n,1). */
Theorem arithmetic_natural_successor_add(DefinitionState *,Theorem natural_fact);
/* natural(n) -> eq(ordSucc(ordSucc(n)),intAdd(2,n)), under the input guard. */
Theorem arithmetic_natural_add_two(DefinitionState *,Theorem natural_fact);
/* General integer-product identities also used by rational cross products. */
Theorem arithmetic_product_exchange(DefinitionState *,Symbol a,Symbol b,Symbol c);
/* (a*b)*(c*d) = (a*c)*(b*d), and (a+b)*c = a*c+b*c. */
Theorem arithmetic_product_shuffle(DefinitionState *,Symbol a,Symbol b,Symbol c,Symbol d);
Theorem arithmetic_product_distribute_right(DefinitionState *,Symbol a,Symbol b,Symbol c);
/* (a*b)+0 = a*b. */
Theorem arithmetic_product_add_zero(DefinitionState *,Symbol a,Symbol b);
Theorem arithmetic_product_normalized(DefinitionState *,Symbol a,Symbol b);
/* Absolute value as a sign selection, and nonzero magnitude of an integer. */
Theorem arithmetic_absolute_sign(DefinitionState *,Symbol x);
Theorem arithmetic_absolute_nonzero(DefinitionState *,Theorem integer_fact,Theorem nonzero);
/* x * ite(natural(toInt x),y,-y) = abs(x) * y. */
Theorem arithmetic_signed_product(DefinitionState *,Symbol x,Symbol y);
/* op(toInt x,toInt y)=op(x,y), or op(toInt x)=op(x). */
Theorem arithmetic_normalize_inputs(DefinitionState *,Symbol op,Symbol x,Symbol y,bool binary);
/* P(P(x)+P(y))=P(x)+P(y), and P(x)*P(-x)=0. */
Theorem arithmetic_positive_sum(DefinitionState *,Symbol x,Symbol y);
Theorem arithmetic_positive_disjoint(DefinitionState *,Symbol x);
/* min(a*P(c),b*P(c)) = min(a,b)*P(c). */
Theorem arithmetic_minimum_positive_scale(DefinitionState *,Symbol a,Symbol b,Symbol c);
/* True = eq(min(a,b),toInt(a)) or eq(min(a,b),toInt(b)). */
Theorem arithmetic_minimum_cases(DefinitionState *,Symbol a,Symbol b);
/* min/max(a,b) = ite(less(a,b),N(a)/N(b),N(b)/N(a)). */
Theorem arithmetic_extremum_selection(DefinitionState *,Symbol a,Symbol b,bool maximum);
/* min/max(P(a),P(b)) selected by membership P(a) in P(b). */
Theorem arithmetic_natural_extremum_selection(DefinitionState *,Symbol a,Symbol b,bool maximum);
/* Weak natural induction for a proposition body. The step receives guarded
 * natural(n) and P(n), and must return P(ordSucc(n)) under the same guard.
 * base is an unconditional proof of P(0). Arithmetic operators through
 * fold_operation retain their names during binder evaluation. */
typedef Theorem (*ArithmeticNaturalStep)(Symbol,Theorem,Theorem);
Theorem arithmetic_natural_induction(DefinitionState *,Symbol predicate,Theorem base,
                                    ArithmeticNaturalStep step,Symbol fold_operation);
/* Same induction interface, retaining explicit roundBool wrappers. Use for
 * predicates containing guards not already known to be rounded propositions. */
Theorem arithmetic_natural_induction_rounded(DefinitionState *,Symbol predicate,Theorem base,
                                            ArithmeticNaturalStep step,Symbol fold_operation);
#endif
