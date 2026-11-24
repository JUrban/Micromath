#ifndef MICROMATH_JORDAN_ACCESS_FAMILY_H
#define MICROMATH_JORDAN_ACCESS_FAMILY_H
#include "definitions/definition.h"
/* X=boundary, Y=triple of pairwise non-path-joined complement points. */
Symbol require_three_complement_points(DefinitionState *);
/* X=(boundary,(start,(window,mark))), Y=access arc. */
Symbol require_boundary_access(DefinitionState *);
/* X=(closed curve,point triple), Y=triple of triples of access arcs. */
Symbol require_three_component_access(DefinitionState *);
#endif
