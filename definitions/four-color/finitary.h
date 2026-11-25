#ifndef MICROMATH_FOUR_COLOR_FINITARY_H
#define MICROMATH_FOUR_COLOR_FINITARY_H
#include "definitions/definition.h"
/* No universe assumptions. All records use logical pair, not pair eta.
 * A map is (darts,(edge,(node,face))). Raw validation is separate from
 * operations, which read toFiniteMap. An invalid map becomes the empty map. */
Symbol require_permutation_on(DefinitionState *); /* X=set, Y=graph */
Symbol require_closed_under(DefinitionState *); /* X=set, Y=graph */
Symbol require_finite_orbit(DefinitionState *); /* X=(carrier,graph), Y=start */
Symbol require_empty_finite_map(DefinitionState *);
Symbol require_is_finite_map(DefinitionState *);
Symbol require_to_finite_map(DefinitionState *);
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
Symbol require_map_colorable(DefinitionState *);
Symbol require_map_minimal_counterexample(DefinitionState *);

Symbol require_to_four_color(DefinitionState *);
Symbol require_nonzero_colors(DefinitionState *);
Symbol require_four_color_xor(DefinitionState *);
Symbol require_is_color_word(DefinitionState *);
Symbol require_to_color_word(DefinitionState *);
Symbol require_color_trace(DefinitionState *); /* XOR cyclic neighbors */
Symbol require_color_words(DefinitionState *); /* X=length, all four-color words */
Symbol require_trace_space(DefinitionState *); /* X=length, proper closed traces */
Symbol require_to_trace(DefinitionState *); /* invalid -> empty */
Symbol require_trace_active(DefinitionState *); /* X=word, Y=direction */
Symbol require_trace_flip(DefinitionState *); /* X=word, Y=(direction,port mask) */
Symbol require_trace_palette(DefinitionState *); /* X=word, Y=permutation graph */
Symbol require_noncrossing_matching(DefinitionState *); /* X=port count, Y=graph */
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
#endif
