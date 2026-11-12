#ifndef MICROMATH_NUMBER_SETS_H
#define MICROMATH_NUMBER_SETS_H
#include "definition.h"
/* Sets obtained by selection from univ(0). Every getter checks that the
 * foundation guarantees a universe, including when reusing a loaded symbol. */
Symbol require_natural_set(DefinitionState *); /* omega */
Symbol require_integer_set(DefinitionState *); /* integers */
Symbol require_rational_set(DefinitionState *); /* rationals */
#endif
