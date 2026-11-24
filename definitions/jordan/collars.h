#ifndef MICROMATH_JORDAN_COLLARS_H
#define MICROMATH_JORDAN_COLLARS_H
#include "definitions/definition.h"
/* Six right-nested obstacle sets, in A0,A1,A2,B0,B1,B2 order.
 * X=(A,B), Y=F. Incident arcs contribute their remote closed half; all other
 * arcs and the other five vertices contribute their full images/points. */
Symbol require_k33_vertex_obstacles(DefinitionState *);
/* X=(A,B), Y=(F,r): a common positive radius, pairwise disjoint closed
 * squares, and containment in each obstacle complement. */
Symbol require_k33_vertex_collars(DefinitionState *);
#endif
