#ifndef MICROMATH_JORDAN_ORIENTED_LINES_H
#define MICROMATH_JORDAN_ORIENTED_LINES_H
#include "definitions/definition.h"

/* Sign of det(b-a, point-a) gives the side of the directed line (a,b). */
Symbol require_plane_side_value(DefinitionState *);
/* p + t(q-p) + w J(q-p), where J is counterclockwise quarter-turn. */
Symbol require_plane_line_offset(DefinitionState *);
/* Total graph of the straight traversal between two complex endpoints. */
Symbol require_plane_segment_curve(DefinitionState *);
/* Complex points with strictly positive oriented side value. */
Symbol require_plane_left_side(DefinitionState *);
#endif
