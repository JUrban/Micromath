#ifndef MICROMATH_FOUR_COLOR_SCALAR_COUNT_H
#define MICROMATH_FOUR_COLOR_SCALAR_COUNT_H
#include "definitions/definition.h"
// Pointwise natural upper bound. Neither input is a list or a search program.
Symbol require_pattern_count_upper(DefinitionState *);
Symbol require_local_pattern_count(DefinitionState *);
Symbol require_local_pattern_miss_count(DefinitionState *);
Symbol require_local_pattern_count_below(DefinitionState *);
Symbol require_local_mixed_pattern_count(DefinitionState *);
Symbol require_local_mixed_count_upper(DefinitionState *);
Symbol require_local_mixed_pattern_witness(DefinitionState *);
Symbol require_local_pattern_witness(DefinitionState *);
Symbol require_local_pattern_apart(DefinitionState *);
Symbol require_local_guarded_pattern_witness(DefinitionState *);
Symbol require_local_pattern_excluded(DefinitionState *);
Symbol require_local_pattern_listed(DefinitionState *);
Symbol require_local_state_empty_at(DefinitionState *);
Symbol require_local_state_excluded_at(DefinitionState *);
#endif
