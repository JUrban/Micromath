#ifndef MICROMATH_BOOLEAN_SUPPORT_DEFINITIONS_H
#define MICROMATH_BOOLEAN_SUPPORT_DEFINITIONS_H
#include "definition.h"
/* X is a set of Boolean-algebra values, Y a nonzero common support.
 * For each b in X, Y && b is either zero or Y. No roundedness is assumed. */
Symbol require_boolean_support(DefinitionState *);
#endif
