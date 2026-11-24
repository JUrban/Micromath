#ifndef MICROMATH_JORDAN_CHAIN_H
#define MICROMATH_JORDAN_CHAIN_H
#include "definitions/definition.h"
/* X=polygon; Y=(edge family,(grid,point)). */
Symbol require_grid_trapping_cycle(DefinitionState *);
Symbol require_polygon_cut_indices(DefinitionState *);
Symbol require_grid_joined_class(DefinitionState *);
Symbol require_finite_family_union(DefinitionState *);
Symbol require_grid_chain_state(DefinitionState *);
#endif
