#ifndef MICROMATH_FOUR_COLOR_FINITARY_H
#define MICROMATH_FOUR_COLOR_FINITARY_H
#include "definitions/definition.h"
/* No universe assumptions. All records use logical pair, not pair eta.
 * A map is (darts,(edge,(node,face))). Raw validation is separate from
 * operations, which read toFiniteMap. An invalid map becomes the empty map. */
Symbol require_permutation_on(DefinitionState *); /* X=set, Y=graph */
Symbol require_closed_under(DefinitionState *); /* X=set, Y=graph */
Symbol require_finite_orbit(DefinitionState *); /* X=(carrier,graph), Y=start */
/* X=(carrier,graph), Y=(start,(end,word)). A nonempty simple path. */
Symbol require_finite_orbit_path(DefinitionState *);
/* X=(D,f). A return path starts at f(x), stops at g(x), and meets C only there.
 * Segment Y=((C,g),(x,w)); first returns Y=(C,g); saturation Y=((C,g),B). */
Symbol require_finite_orbit_return_segment(DefinitionState *);
Symbol require_finite_orbit_first_returns(DefinitionState *);
Symbol require_finite_orbit_return_saturation(DefinitionState *);
Symbol require_orbit_family(DefinitionState *); /* X=carrier,Y=graph */
/* Public proof access to existing definitions; metadata keys stay unchanged. */
Symbol require_map_closed(DefinitionState *); /* X=map,Y=subset */
Symbol require_map_restriction_on(DefinitionState *); /* Valid map with a closed carrier subset. */
Symbol require_map_restriction(DefinitionState *); /* X=map, Y=restricted dart carrier. */
Symbol require_map_component(DefinitionState *); /* X=map,Y=start */
Symbol require_empty_finite_map(DefinitionState *);
Symbol require_is_finite_map(DefinitionState *);
Symbol require_map_from_edge_node(DefinitionState *); /* X=(carrier,(edge,node)) */
Symbol require_to_finite_map(DefinitionState *);
/* X=raw map, Y=carrier bijection. Fields are defined for all inputs. */
Symbol require_map_relabel(DefinitionState *);
Symbol require_map_mirror(DefinitionState *);
Symbol require_map_darts(DefinitionState *);
Symbol require_map_edge(DefinitionState *);
Symbol require_map_node(DefinitionState *);
Symbol require_map_face(DefinitionState *);
Symbol require_map_components(DefinitionState *);
Symbol require_map_planar(DefinitionState *);
Symbol require_map_plain(DefinitionState *);
Symbol require_map_precubic(DefinitionState *);
Symbol require_map_bridgeless(DefinitionState *);
Symbol require_map_eligible(DefinitionState *);
Symbol require_map_coloring(DefinitionState *); /* X=map, Y=color data */
Symbol require_map_xor_coloring(DefinitionState *); /* X=map, Y=(shift,color data) */
Symbol require_map_palette_coloring(DefinitionState *); /* X=map, Y=(palette,color data). */
Symbol require_map_colorable(DefinitionState *);
Symbol require_map_component_color_choice(DefinitionState *); /* X=map, Y=component. */
/* Existence of a raw valid eligible noncolorable map of the supplied size. */
Symbol require_map_bad_at_size(DefinitionState *);
/* Bad sizes selected from the ordinary set successor of the supplied bound. */
Symbol require_map_bad_sizes(DefinitionState *);
Symbol require_map_minimal_counterexample(DefinitionState *);

Symbol require_to_four_color(DefinitionState *);
Symbol require_nonzero_colors(DefinitionState *);
Symbol require_four_color_xor(DefinitionState *);
/* Packed four two-bit outputs. Lookup defaults to entry 3 outside 0,1,2;
 * relabel first clamps its argument. Palette returns the finite graph. */
Symbol define_four_color_lookup(DefinitionState *,unsigned);
Symbol define_four_color_relabel(DefinitionState *,unsigned);
Symbol define_four_color_palette(DefinitionState *,unsigned);
Symbol require_is_color_word(DefinitionState *);
Symbol require_to_color_word(DefinitionState *);
Symbol require_color_trace(DefinitionState *); /* XOR cyclic neighbors */
/* XOR adjacent entries of toList(X), with Y as the terminal color. */
Symbol require_color_path_trace(DefinitionState *);
/* Incoming XOR steps into each entry of X, with previous color Y at its head. */
Symbol require_color_incoming_from(DefinitionState *);
/* The incoming trace uses the last entry as the previous color at the head. */
Symbol require_color_incoming_trace(DefinitionState *);
Symbol require_color_words(DefinitionState *); /* X=length, all four-color words */
Symbol require_trace_space(DefinitionState *); /* X=length, proper closed traces */
Symbol require_map_trace_family(DefinitionState *); /* X=map,Y=normalized perimeter argument. */
Symbol require_map_trace_realized(DefinitionState *); /* X=(map,perimeter),Y=trace. */
Symbol require_map_incoming_trace_family(DefinitionState *);
Symbol require_map_incoming_trace_realized(DefinitionState *);
Symbol require_ring_rotate_back(DefinitionState *); /* Right cyclic rotation of a normalized list. */
Symbol require_cyclic_index_graph(DefinitionState *); /* X=ordinal carrier, values are cyclic successors. */
Symbol require_list_active_indices(DefinitionState *); /* X=list, Y=direction, with no closed-trace check. */
Symbol require_list_active_rank(DefinitionState *); /* X=list, Y=(direction,ordinal prefix). */
Symbol require_trace_rotate_mask(DefinitionState *); /* X=source trace, Y=(direction, rotated mask). */
Symbol require_trace_rotate_matching(DefinitionState *); /* X=source trace, Y=(direction, source matching). */
Symbol require_trace_switch_witness(DefinitionState *); /* X=trace family, Y=(trace,direction). */
Symbol require_list_port_flip(DefinitionState *); /* X=list, Y=(direction,selection), including open suffixes. */
Symbol require_list_tail_mask(DefinitionState *); /* X=tail port count, Y=original mask. */
Symbol require_to_trace(DefinitionState *); /* invalid -> empty */
Symbol require_trace_active(DefinitionState *); /* X=word, Y=direction */
/* Internal totalization, exposed for its proved identity on nonzero colors. */
Symbol require_kempe_direction_private(DefinitionState *);
Symbol require_trace_flip(DefinitionState *); /* X=word, Y=(direction,port mask) */
Symbol require_trace_palette(DefinitionState *); /* X=word, Y=permutation graph */
Symbol require_color_palette_private(DefinitionState *); /* invalid permutation -> identity */
Symbol define_color_palette_trace_claim(DefinitionState *,unsigned palette);
Symbol require_noncrossing_matching(DefinitionState *); /* X=port count, Y=graph */
Symbol require_matching_prepend_pair(DefinitionState *); /* X=tail port count, Y=tail matching. */
Symbol require_matching_smooth_interval(DefinitionState *); /* X=original port count, Y=original matching. */
Symbol require_matching_smooth_leading(DefinitionState *); /* X=surviving port count, Y=original matching. */
/* Arbitrary carrier, preserving port labels; does not assert finite/ordinal. */
Symbol require_noncrossing_matching_on(DefinitionState *);
Symbol require_matching_selection(DefinitionState *); /* X=matching, Y=set of ports */
Symbol require_matching_cover(DefinitionState *); /* X=port count, Y=set of masks */
Symbol require_kempe_closed(DefinitionState *); /* X=length, Y=set of traces */
/* A diagram is (simple graph,ring list). These operations totalize ring,
 * colors and traces; shape/occurrence conditions are separate mathematics. */
Symbol require_diagram_trace(DefinitionState *); /* X=diagram, Y=color data */
Symbol require_diagram_extends(DefinitionState *); /* X=diagram, Y=trace */
/* Low-level predicate on an actual trace, including its validity condition.
 * The public operation above supplies toTrace(Y). */
Symbol require_diagram_extension_at_trace(DefinitionState *);
Symbol require_diagram_good_at_trace(DefinitionState *); /* raw valid trace */
Symbol require_diagram_good(DefinitionState *);
const DefinitionChallenge *four_color_finitary_challenges(size_t *);
const DefinitionChallenge *four_color_finitary_challenge(const char *);
/* Compare the complete theorem inventory and stable identifiers with a
 * fresh finitary definition build. Takes over the kernel and axiom globals,
 * so call in a standalone process before initializing a prover. */
bool four_color_audit_combinatorial_challenge(FILE *);
#endif
