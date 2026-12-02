#ifndef MICROMATH_JORDAN_DRAWN_FACES_H
#define MICROMATH_JORDAN_DRAWN_FACES_H
#include "definitions/definition.h"

Symbol require_drawn_darts(DefinitionState *); /* all vertex labels, retained edges */
Symbol require_drawn_edge_trace_union(DefinitionState *); /* embedding, edges */
Symbol require_drawn_dart_trace_union(DefinitionState *); /* embedding, darts */
/* X=((graph,embedding),retained edges), Y=(finite map, orbit-to-region graph). */
Symbol require_drawn_face_walk_state(DefinitionState *);
Symbol require_drawn_euler_face_state(DefinitionState *);
Symbol require_drawn_ear(DefinitionState *); /* (graph,retained edges), (last edge index, vertex sequence) */

#endif
