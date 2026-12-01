#ifndef MICROMATH_FOUR_COLOR_INTERPRETERS_H
#define MICROMATH_FOUR_COLOR_INTERPRETERS_H
#include "definitions/definition.h"
/* Path is a list of projection bits; False selects p0, True selects p1.
 * Non-list paths are empty; other entries select p0. The result is an object,
 * not rounded: rounding belongs at the supplied Boolean-data boundary. */
Symbol require_diagram_bit_at(DefinitionState *);
Symbol require_diagram_edge_check(DefinitionState *);
Symbol require_diagram_interior_check(DefinitionState *);
Symbol require_diagram_color_test(DefinitionState *, unsigned);
Symbol require_diagram_neighbor_color(DefinitionState *, unsigned);
/* X=list of (boundary vertex paths, interior neighbor list).
 * Y=(interior data,boundary data). */
Symbol require_diagram_collision_row(DefinitionState *);
Symbol require_diagram_seed_row(DefinitionState *);
Symbol require_diagram_boundary_collision(DefinitionState *);
/* Runtime: compatibility (interiorBits,trace); observation
 * (boundaryBits,(guard,trace)); seed evaluation (graph,(unused,trace)).
 * Palette is a permutation of 0..3 packed in four two-bit fields. */
/* Shared four-state Boolean-semiring scan: X=weight rows, Y=(trace,vector). */
Symbol require_diagram_state_view(DefinitionState *);
Symbol require_diagram_state_scale(DefinitionState *);
Symbol require_diagram_weighted_step(DefinitionState *);
Symbol require_diagram_weighted_run(DefinitionState *);
Symbol require_diagram_weighted_scan(DefinitionState *);
/* Scalar simulation state: (remainingTrace,(color,rawCoefficient)). */
Symbol require_diagram_deterministic_embed(DefinitionState *);
Symbol require_diagram_deterministic_step(DefinitionState *);
Symbol require_diagram_deterministic_run(DefinitionState *);
Symbol require_diagram_deterministic_accept(DefinitionState *);
Symbol require_diagram_color_scan(DefinitionState *);
/* Raw row coefficient at a clamped color; no rounding of the coefficient. */
Symbol require_diagram_color_weight(DefinitionState *);
/* X=rows, Y=(color word,support): valid word of matching length, with the
 * same support below every selected row coefficient. */
Symbol require_diagram_weighted_word(DefinitionState *);
/* X=list of rows, Y=(trace,(initial color,support)). The list hypothesis is
 * explicit; no roundedness of the row coefficients is required. */
Symbol require_diagram_scan_claim(DefinitionState *);
Symbol require_diagram_compatibility_weights(DefinitionState *);
Symbol require_diagram_observer(DefinitionState *);
Symbol require_diagram_observation_weights(DefinitionState *);
Symbol require_diagram_seed_compatibility(DefinitionState *, unsigned color);
Symbol require_diagram_observation(DefinitionState *, unsigned palette, unsigned color);
Symbol define_diagram_palette_vector(DefinitionState *,unsigned palette);
Symbol define_diagram_observation_point_claim(DefinitionState *,unsigned palette);
Symbol define_diagram_observation_trace_claim(DefinitionState *,unsigned palette);
Symbol define_diagram_nonempty_code(DefinitionState *); /* X stores (head,tail) instead of groups */
Symbol define_diagram_observation_excluded(DefinitionState *,unsigned palette);
Symbol require_diagram_seed_evaluation(DefinitionState *);
#endif
