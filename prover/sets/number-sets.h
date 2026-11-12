#ifndef MICROMATH_NUMBER_SET_PROOFS_H
#define MICROMATH_NUMBER_SET_PROOFS_H
#include "definitions/number-sets.h"
/* Exact equations in(X,omega)=natural(X), and analogously for the other
 * two carriers. Requires a configuration with at least one universe. */
Theorem number_set_natural_membership(DefinitionState *);
Theorem number_set_integer_membership(DefinitionState *);
Theorem number_set_rational_membership(DefinitionState *);
#endif
