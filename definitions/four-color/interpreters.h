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
Symbol require_diagram_boundary_collision(DefinitionState *);
/* Runtime: compatibility (interiorBits,trace); observation
 * (boundaryBits,(guard,trace)); seed evaluation (graph,(unused,trace)).
 * Palette is a permutation of 0..3 packed in four two-bit fields. */
Symbol require_diagram_seed_compatibility(DefinitionState *, unsigned color);
Symbol require_diagram_observation(DefinitionState *, unsigned palette, unsigned color);
Symbol require_diagram_seed_evaluation(DefinitionState *);
#endif
