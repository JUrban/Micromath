#ifndef MICROMATH_JORDAN_EDGE_PARITY_H
#define MICROMATH_JORDAN_EDGE_PARITY_H
#include "definitions/definition.h"
/* X is a geometric edge family; Y=(grid,point). */
Symbol require_edge_crossings(DefinitionState *);
Symbol require_edge_parity(DefinitionState *);
#endif
