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
/* Map the selected-edge word by the actual disk extension.
 * X=occurrence record, Y=source contract list. */
Symbol require_map_occurrence_contract(DefinitionState *);
/* X=occurrence, Y=ambient contract coloring. Read a perimeter dart's
 * color through the edge mate of its perimeter successor. */
Symbol require_map_occurrence_contract_source_coloring(DefinitionState *);
/* A simple proper rlink ring whose tail lies in the selected endpoint set.
 * X=(map,contract list), Y=ring. */
Symbol require_map_contract_ring(DefinitionState *);
Symbol require_map_no_contract_ring(DefinitionState *); /* X=map, Y=contract list */
/* WalkupF at the dart, then at its original edge mate. X=map,Y=dart. */
Symbol require_map_contract_edge(DefinitionState *);
Symbol require_map_contract_residual(DefinitionState *);
/* The whole old face class, joining the two contracted incident faces.
 * X=(map,contracted dart), Y=old dart. */
Symbol require_map_contract_face_class(DefinitionState *);
/* Read the clamped color at a surviving member of a class, or 0 for an
 * empty survivor set. X=(surviving carrier,coloring), Y=old face class. */
Symbol require_map_contract_class_color(DefinitionState *);
/* X=(map,contracted dart), Y=contract coloring on the contracted map. */
Symbol require_map_contract_lift(DefinitionState *);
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
