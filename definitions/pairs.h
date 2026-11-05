#ifndef MICROMATH_SET_PAIR_DEFINITIONS_H
#define MICROMATH_SET_PAIR_DEFINITIONS_H
#include "definition.h"
/* Set-theoretic ordered pairs, independent of the opaque logical pair. */
Symbol require_kuratowski_pair(DefinitionState *);
/* Returns the logical pair of coordinates on the range of kuratowskiPair.
 * Outside that range it is unspecified. No pair-eta assumption is used. */
Symbol require_kuratowski_unpair(DefinitionState *);
#endif
