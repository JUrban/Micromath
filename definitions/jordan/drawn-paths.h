#ifndef MICROMATH_JORDAN_DRAWN_PATHS_H
#define MICROMATH_JORDAN_DRAWN_PATHS_H
#include "definitions/definition.h"
Symbol require_drawn_word_path(DefinitionState *); /* vertex list to ordered ear path */

Symbol require_oriented_drawn_edge(DefinitionState *); /* embedding, ordered tail/head */
Symbol require_drawn_vertex_path(DefinitionState *); /* graph, (last edge index, vertex sequence) */
Symbol require_drawn_path_edges(DefinitionState *); /* (last edge index, vertex sequence) */
Symbol require_drawn_path_trace(DefinitionState *); /* embedding, (last edge index, vertex sequence) */

#endif
