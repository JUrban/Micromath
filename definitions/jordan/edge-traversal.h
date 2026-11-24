#ifndef MICROMATH_JORDAN_EDGE_TRAVERSAL_H
#define MICROMATH_JORDAN_EDGE_TRAVERSAL_H
#include "definitions/definition.h"
/* Closed elementary segments on one common grid. */
Symbol require_grid_edge_family(DefinitionState *);
/* Choice of an oriented endpoint record for a segment on grid Y. */
Symbol require_grid_edge_endpoints(DefinitionState *);
/* Finite endpoint carrier, built as two images, not as a subset of the
 * (usually infinite) geometric support. */
Symbol require_grid_edge_vertices(DefinitionState *);
/* Edge connectivity: every nonempty subset closed under intersecting edges
 * is the whole family. No traversal appears in this definition. */
Symbol require_edge_family_connected(DefinitionState *);
/* At every incident grid vertex the star is an unordered pair of distinct
 * edges. This is a local degree condition, not a cycle-existence predicate. */
Symbol require_grid_edge_degree_two(DefinitionState *);
/* Every incident grid vertex has at least two incident edges. */
Symbol require_grid_edge_no_leaves(DefinitionState *);
Symbol require_grid_edge_cycle(DefinitionState *);
Symbol require_grid_edge_path(DefinitionState *); /* nonzero simple walk; Y=(edges,grid) */
#endif
