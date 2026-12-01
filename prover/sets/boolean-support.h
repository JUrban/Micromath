#ifndef MICROMATH_BOOLEAN_SUPPORT_PROOFS_H
#define MICROMATH_BOOLEAN_SUPPORT_PROOFS_H
#include "definitions/definition.h"
/* finite(X) && Y!=0 -> exists m. booleanSupport(X,m) && m&&Y=m. */
Theorem boolean_finite_support(DefinitionState *);
Theorem boolean_support_and(void);
Theorem boolean_support_or_zero(void);
Theorem boolean_support_not(void);
Theorem boolean_support_rounded(void);
#endif
