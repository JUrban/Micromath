#ifndef MICROMATH_JORDAN_PRUNING_H
#define MICROMATH_JORDAN_PRUNING_H
#include "definitions/definition.h"
/* X=edge family, Y=(polygon,grid). Delete open-edge interiors inside polygon. */
Symbol require_grid_interior_prune(DefinitionState *);
#endif
