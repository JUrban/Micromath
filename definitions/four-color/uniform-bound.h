#ifndef MICROMATH_FOUR_COLOR_UNIFORM_BOUND_H
#define MICROMATH_FOUR_COLOR_UNIFORM_BOUND_H
#include "source-bound.h"
/* X=(lo,hi,bound,cases), half-open arity range [lo,hi).
 * Check EVERY rule's arity lies in this range, and exactly one initial-part
 * source-bound case for each arity. The result bounds all outgoing transfers,
 * not merely the sampled arities. Configuration exclusions remain explicit. */
enum { UB_SUPPORT_ROW=SB_OPS,UB_SUPPORT_ALL,UB_SUPPORT,UB_CASE_ROW,UB_CASE_ALL,
 UB_CHECK,UB_LOCAL_ROW,UB_LOCAL_ALL,UB_PREMISE,UB_SAFE_ROW,UB_SAFE_ALL,
 UB_INSTANCE,UB_CONCLUSION,UB_RANGE,UB_CAP_PREMISE,UB_CAP_CONCLUSION,
 UB_INITIAL_ROW,UB_INITIAL_ALL,UB_OPS };
Symbol four_color_uniform_bound_require(DefinitionState*,unsigned);
const char*four_color_uniform_bound_name(unsigned);
bool four_color_uniform_bound_fold(unsigned,unsigned*,unsigned*);
Symbol four_color_map_discharge_charge_cap_body(DefinitionState *);
Symbol four_color_uniform_charge_range_body(DefinitionState *);
Symbol four_color_uniform_source_unsupported_body(DefinitionState *);
Symbol four_color_map_discharge_source_at_anchor_body(DefinitionState *);
Symbol four_color_uniform_source_case_index_body(DefinitionState *);
Symbol four_color_uniform_source_coverage_body(DefinitionState *);
#endif
