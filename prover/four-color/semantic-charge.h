#ifndef MICROMATH_FOUR_COLOR_SEMANTIC_CHARGE_H
#define MICROMATH_FOUR_COLOR_SEMANTIC_CHARGE_H
#include "definitions/definition.h"
bool four_color_semantic_charge_available(const char *name);
Theorem four_color_semantic_charge(DefinitionState *,const char *,Symbol);
bool four_color_native_scalar_available(const char *name);
Theorem four_color_native_scalar(DefinitionState *,const char *,Symbol lhs,Symbol rhs);
bool four_color_native_count_close_available(const char *name);
Theorem four_color_native_count_close(DefinitionState *,const char *,Symbol lhs,Symbol rhs);
bool four_color_native_miss_available(const char *name);
Theorem four_color_native_miss(DefinitionState *,const char *,Symbol lhs,Symbol rhs);
#endif
