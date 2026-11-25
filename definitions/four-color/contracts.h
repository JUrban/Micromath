#ifndef MICROMATH_FOUR_COLOR_CONTRACTS_H
#define MICROMATH_FOUR_COLOR_CONTRACTS_H
#include "definitions/definition.h"
/* All operations read toFiniteMap/toList and clamp coloring values toColor.
 * Orbits are sets of darts, not chosen representatives. */
Symbol require_map_face_orbit(DefinitionState *); /* X=map,Y=dart */
Symbol require_map_node_orbit(DefinitionState *);
Symbol require_map_face_band(DefinitionState *); /* X=map,Y=dart list */
Symbol require_map_ring_kernel(DefinitionState *); /* carrier minus face band */
Symbol require_map_face_adjacent(DefinitionState *); /* X=map,Y=(dart,dart) */
Symbol require_map_sparse(DefinitionState *); /* X=map,Y=dart list, node-simple */
/* Interleaved [d0,edge(d0),d1,edge(d1),...], preserving multiplicities. */
Symbol require_map_contract_darts(DefinitionState *); /* X=map,Y=contract list */
Symbol require_contract_size(DefinitionState *); /* X=list, length in 1..4 */
Symbol require_map_contract_off_ring(DefinitionState *); /* X=(map,ring),Y=contract */
Symbol require_map_contract_sparse(DefinitionState *); /* X=map,Y=contract */
/* Triad X=(map,endpoint list), Y=dart: its face has >2 incidences with the
 * endpoint face band, but is not adjacent to every endpoint face. */
Symbol require_map_contract_triad(DefinitionState *);
Symbol require_map_contract_triad_exists(DefinitionState *); /* X=(map,ring),Y=contract */
/* Typed finite carriers are enforced internally. The four reference fields
 * are off-ring, sparse, size 1..4, and a kernel triad if the size is four.
 * This predicate does NOT certify that the ring bounds an embeddable patch. */
Symbol require_map_valid_contract(DefinitionState *); /* X=(map,ring),Y=contract */
/* Exact equality across selected edges and inequality across every other
 * edge, together with face invariance. X=(map,contract),Y=color data. */
Symbol require_map_contract_coloring(DefinitionState *);
#endif
