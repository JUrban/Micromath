#ifndef MICROMATH_FOUR_COLOR_LOCAL_FIT_COUNT_H
#define MICROMATH_FOUR_COLOR_LOCAL_FIT_COUNT_H
#include "definitions/definition.h"
Theorem four_color_local_fit_count_theorem(DefinitionState *,const char *,Symbol);
Theorem four_color_fit_count_constructor(DefinitionState *,bool concat,Symbol lhs,Symbol rhs);
Theorem four_color_map_fit_count_constructor(DefinitionState *,bool concat,Symbol lhs,Symbol rhs);
Theorem four_color_count_increments_commute(DefinitionState *,Symbol a,Symbol b,Symbol accumulator);
#endif
