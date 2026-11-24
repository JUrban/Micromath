#ifndef MICROMATH_RECTILINEAR_DEFINITIONS_H
#define MICROMATH_RECTILINEAR_DEFINITIONS_H
#include "definition.h"
Symbol require_axis_aligned(DefinitionState *); /* coordinates agree on at least one axis */
Symbol require_axis_curve(DefinitionState *); /* selected horizontal/vertical graph */
Symbol require_axis_trace(DefinitionState *);
Symbol require_walk_count(DefinitionState *); /* number of edges: predecessor of listLength */
Symbol require_rectilinear_walk(DefinitionState *); /* bare nonempty list of vertices */
Symbol require_walk_start(DefinitionState *);
Symbol require_walk_end(DefinitionState *);
Symbol require_walk_trace(DefinitionState *);
/* An arc with the same endpoints and exact trace; no walk validity premise. */
Symbol require_walk_arc(DefinitionState *);
Symbol require_walk_in(DefinitionState *);
Symbol require_rectilinear_joined(DefinitionState *);
Symbol require_zero_walk(DefinitionState *);
Symbol require_edge_walk(DefinitionState *); /* one edge, normalized vertices */
Symbol require_append_walk(DefinitionState *); /* append a normalized vertex */
Symbol require_rectilinear_component(DefinitionState *);
/* Predicate Y binds the pair of consecutive vertices of walk X. */
Symbol require_walk_edges(DefinitionState *);
/* Map vertex values with a binder body; geometric validity is separate. */
Symbol require_map_walk(DefinitionState *);
Symbol require_horizontal_walk(DefinitionState *);
Symbol require_vertical_walk(DefinitionState *);
Symbol require_reverse_walk(DefinitionState *); /* reverse finite vertex indices */
Symbol require_concat_walk(DefinitionState *); /* concatenate finite vertex graphs */
/* Reindex a contiguous interval; Y=(offset,count), both normalized to naturals. */
Symbol require_slice_walk(DefinitionState *);
/* Y=(first,last): concatenate the prefix and suffix around that interval. */
Symbol require_erase_walk_loop(DefinitionState *);
Symbol require_vertex_simple_walk(DefinitionState *); /* valid with no repeated vertices */
#endif
