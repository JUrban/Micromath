#ifndef MICROMATH_JORDAN_CROSSCUTS_H
#define MICROMATH_JORDAN_CROSSCUTS_H
#include "definitions/definition.h"
/* X=finite walk, Y=(polygon,grid). A nontrivial vertex-simple grid walk
 * meeting the polygon trace exactly in its two endpoints. */
Symbol require_grid_crosscut(DefinitionState *);
/* The walk trace with its two endpoints deleted. */
Symbol require_walk_interior(DefinitionState *);
/* Polygon, pair of walks: their open traces share one complementary component. */
Symbol require_same_polygon_side(DefinitionState *);
#endif
