#ifndef MICROMATH_FOUR_COLOR_PART_MAP_H
#define MICROMATH_FOUR_COLOR_PART_MAP_H
#include "definitions/definition.h"
/* The map-facing adapter for the flat degree boxes in parts.h. All map/list/
 * natural arguments are totalized by the existing operations. No universes.
 * A sector is [spoke,hat,fan1,fan2,fan3] at an anchor dart x. Locations are
 * edge x, edge(face^2(edge x)), ..., edge(face^5(edge x)), as in part.v.
 * Sectors advance by face. Nonexistent/unconstrained fans are simply ignored
 * by their [0,infinity) range; explicit fans in the importer fix spoke degree. */
Symbol require_map_degree_sector(DefinitionState *); /* X=map,Y=anchor */
Symbol require_map_degree_observations(DefinitionState *); /* X=map,Y=(anchor,n) */
/* X=degree box, Y=(map,(anchor,number of sectors)). Requires length box=5*n.
 * Partial fit does not constrain hub arity. Exact fit also sets hub arity=n. */
Symbol require_part_map_fit(DefinitionState *);
Symbol require_part_map_exact_fit(DefinitionState *);
#endif
