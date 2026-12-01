#ifndef MICROMATH_FOUR_COLOR_ASSEMBLY_H
#define MICROMATH_FOUR_COLOR_ASSEMBLY_H
#include "definitions/definition.h"
/* Half-open natural degree intervals. Endpoints are totalized with toNat. */
Symbol require_excluded_degree_interval(DefinitionState *);
Symbol require_excluded_degree_outside(DefinitionState *);
Symbol require_all_degrees_excluded(DefinitionState *);
/* Explicit mathematical obligation; its truth is NOT built into assembly. */
Symbol require_minimal_positive_charge(DefinitionState *);
Symbol require_no_minimal_map(DefinitionState *);
/* Face colorability of eligible finite maps (plain, bridgeless, precubic,
 * Euler-planar), not vertex colorability of arbitrary plane drawings. */
Symbol require_combinatorial_four_color(DefinitionState *);
Symbol four_color_empty_degree_interval_body(DefinitionState *);
Symbol four_color_extend_degree_interval_body(DefinitionState *);
Symbol four_color_cover_degrees_body(DefinitionState *);
Symbol four_color_eliminate_positive_hub_body(DefinitionState *);
Symbol four_color_minimal_charge_baseline_body(DefinitionState *);
#endif
