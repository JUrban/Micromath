#ifndef MICROMATH_FOUR_COLOR_SEMANTIC_POINTWISE_H
#define MICROMATH_FOUR_COLOR_SEMANTIC_POINTWISE_H
#include "definitions/definition.h"
bool four_color_native_predicate_available(const char *name);
Theorem four_color_native_predicate(DefinitionState *,const char *,Symbol lhs,Symbol rhs);
bool four_color_semantic_pointwise_available(const char *name);
Theorem four_color_semantic_pointwise(DefinitionState *,const char *,Symbol);
#endif
