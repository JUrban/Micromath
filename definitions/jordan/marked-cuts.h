#ifndef MICROMATH_JORDAN_MARKED_CUTS_H
#define MICROMATH_JORDAN_MARKED_CUTS_H
#include "definitions/definition.h"
/* X=(a,b), Y=(edge family,grid). Includes the zero-edge path. */
Symbol require_grid_family_joined(DefinitionState *);
/* X=walk, Y=(available edges,(boundary edges,(grid,retained edges))). */
Symbol require_grid_component_bridge(DefinitionState *);
#endif
