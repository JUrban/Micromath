#ifndef MICROMATH_FOUR_COLOR_SNIP_H
#define MICROMATH_FOUR_COLOR_SNIP_H

#include "definitions/definition.h"

/* Ring arguments use the existing list normalization. */
Symbol require_map_simple_rlink_ring(DefinitionState *); /* X=map, Y=ring */
/* On a simple disk edge cycle, adjacency among seam faces only at neighbors. */
Symbol require_map_chordless_edge_boundary(DefinitionState *); /* X=map, Y=ring */
Symbol require_map_chordless_rlink_ring(DefinitionState *); /* X=map, Y=ring */
/* At least two positions, and the ring is not a single ambient edge pair. */
Symbol require_map_proper_ring(DefinitionState *);
Symbol require_ring_cyclic_successor(DefinitionState *); /* X=ring */
Symbol require_map_disk_contour_step(DefinitionState *); /* X=map, Y=ring */
Symbol require_map_disk_contour(DefinitionState *); /* X=(map,ring), Y=departing boundary dart */
Symbol require_map_contour_exterior_reach(DefinitionState *); /* X=map, Y=contour */
Symbol require_map_disk_link(DefinitionState *); /* X=(map,ring), Y=(from,to) */
Symbol require_map_disk_node_region(DefinitionState *); /* X=map, Y=ring */
Symbol require_map_disk_edge_interior(DefinitionState *);
Symbol require_map_snip_disk(DefinitionState *); /* X=ambient map, Y=ring */
Symbol require_map_snip_remainder(DefinitionState *);
/* X=ambient map, Y=(embedded node region,oriented rim). */
Symbol require_map_perimeter_complement(DefinitionState *);
Symbol require_map_snip_patch(DefinitionState *);
Symbol require_map_snip_reverse_representative(DefinitionState *); /* X=(ambient,ring), Y=dart in the opposite remainder */
Symbol require_map_snip_reverse_extend_coloring(DefinitionState *); /* X=(ambient,ring), Y=disk coloring */
Symbol require_map_disk_face_interior(DefinitionState *);
Symbol require_map_disk_face_exterior(DefinitionState *);
Symbol require_map_nontrivial_ring(DefinitionState *); /* X=(map,ring), Y=threshold */

#endif
