#ifndef MICROMATH_FOUR_COLOR_EMBEDDING_H
#define MICROMATH_FOUR_COLOR_EMBEDDING_H
#include "definitions/definition.h"
/* No universes. Map/list arguments use the existing totalizations. */
Symbol require_map_region(DefinitionState *); /* X=map,Y=set: Y intersect darts */
Symbol require_map_face_closure(DefinitionState *); /* X=map,Y=set */
Symbol require_map_rlink(DefinitionState *); /* X=map,Y=(x,y): cface(edge x,y) */
/* X=map,Y=(start,destination list); each successive step is an R-link.
 * Includes carrier membership for the start and every destination. */
Symbol require_map_rlink_path(DefinitionState *);
/* X=map,Y=region. For each x,y in the region, a path starts at node(face x),
 * ends at y, and has all intervening darts in the region (reference contract).
 * This is NOT defined as ordinary reachability starting at x. */
Symbol require_map_rlink_connected(DefinitionState *);
Symbol require_map_connected(DefinitionState *);
Symbol require_map_simple_ring(DefinitionState *); /* X=map,Y=ring */
Symbol require_map_quasicubic(DefinitionState *);
Symbol require_map_ring_arities(DefinitionState *);
Symbol require_map_radius_two(DefinitionState *); /* X=map,Y=region */
Symbol require_map_patch_geometry(DefinitionState *); /* X=map,Y=ring */
Symbol require_map_embeddable(DefinitionState *);
/* X=(source,target),Y=map data h. h is evaluated with graphApply; no
 * injectivity is assumed. The preembedding internally checks its codomain. */
Symbol require_map_edge_central(DefinitionState *);
/* For all five field predicates and preembedding itself:
 * X=(source,(target,region)),Y=h. Region is intersected with source darts. */
Symbol require_map_preembedding_typed(DefinitionState *);
Symbol require_map_preembedding_faces(DefinitionState *);
Symbol require_map_preembedding_arities(DefinitionState *);
Symbol require_map_preembedding_cover(DefinitionState *);
Symbol require_map_preembedding_connected(DefinitionState *);
Symbol require_map_preembedding(DefinitionState *);
/* X=(configuration map,ring),Y=(ambient map,h). Embeddability plus the
 * reference's preembedding on the kernel; no reducibility/minimality assumed. */
Symbol require_map_configuration_occurs(DefinitionState *);
#endif
