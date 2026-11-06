#ifndef MICROMATH_RATIONAL_THEOREMS_H
#define MICROMATH_RATIONAL_THEOREMS_H
#include "definitions/rationals.h"
bool rational_proof_available(const DefinitionChallenge *);
Theorem require_rational_theorem(DefinitionState *,const DefinitionChallenge *);
/* Instantiate named library results without unfolding arithmetic definitions.
 * equation requires an equality conclusion; implication requires an arrow. */
/* Open only the outer definition, substituting its body composition. */
Theorem rational_open(DefinitionState *,Symbol operation,Symbol x,Symbol y);
Theorem rational_truth(DefinitionState *,const char *name,Symbol x,Symbol y);
Theorem rational_equation(DefinitionState *,const char *name,Symbol x,Symbol y);
Theorem rational_implication(DefinitionState *,const char *name,Symbol x,Symbol y);
/* toRat(op(x,y))=op(x,y), for the standard rational operations. */
Theorem rational_operation_normalized(DefinitionState *,Symbol op,Symbol x,Symbol y);
/* neg(a*b)=neg(a)*b, with no type premises. */
Theorem rational_negative_product(DefinitionState *,Symbol a,Symbol b);
#endif
