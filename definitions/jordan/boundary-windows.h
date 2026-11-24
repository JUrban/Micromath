#ifndef MICROMATH_JORDAN_BOUNDARY_WINDOWS_H
#define MICROMATH_JORDAN_BOUNDARY_WINDOWS_H
#include "definitions/definition.h"
/* Triple (a0,(a1,a2)), from [1/8,2/8], [3/8,4/8], [5/8,6/8]. */
Symbol require_closed_curve_windows(DefinitionState *);
/* X=boundary set, Y=triple of arcs, each marked at parameter 1/2. */
Symbol require_three_boundary_windows(DefinitionState *);
#endif
