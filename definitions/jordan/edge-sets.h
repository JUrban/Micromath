#ifndef MICROMATH_JORDAN_EDGE_SETS_H
#define MICROMATH_JORDAN_EDGE_SETS_H
#include "definitions/definition.h"
/* Geometric edges are closed segment SETS, not ordered endpoint records.
 * These images forget orientation, multiplicity and traversal order.
 * A zero-length walk has no edges: retain its start separately. */
Symbol require_walk_edge_set(DefinitionState *);
Symbol require_polygon_edge_set(DefinitionState *);
/* Edges in family X incident on point Y. On a common elementary grid,
 * membership of a grid vertex means endpoint incidence. */
Symbol require_edge_star(DefinitionState *);
#endif
