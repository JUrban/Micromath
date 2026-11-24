#ifndef MICROMATH_JORDAN_TWO_CONNECTED_H
#define MICROMATH_JORDAN_TWO_CONNECTED_H
#include "definitions/definition.h"
/* X=oriented edge; Y=(family,(grid,forbidden vertex)). */
Symbol require_grid_avoiding_edge(DefinitionState *);
/* X=(a,b); Y=(family,(grid,forbidden vertex)). A simple walk may have
 * length zero. Both endpoints must differ from the forbidden vertex. */
Symbol require_grid_avoiding_joined(DefinitionState *);
/* X=vertex, Y=(family,grid). */
Symbol require_grid_family_vertex(DefinitionState *);
/* Finite elementary family, at least three vertices, connected after deleting
 * any one vertex. Quantification over a,b permits a=b (zero-edge paths). */
Symbol require_grid_two_connected(DefinitionState *);
#endif
