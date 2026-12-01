#ifndef MICROMATH_FOUR_COLOR_SEMANTIC_BOUNDS_H
#define MICROMATH_FOUR_COLOR_SEMANTIC_BOUNDS_H
#include "definitions/definition.h"

/* Fit-count and semantic-bound results used by the finitary builder and by
 * the native evaluator's fixed equation providers. */
bool four_color_semantic_bound_law_available(const char *name);
Theorem four_color_semantic_bound_theorem(DefinitionState *,const char *,Symbol);
Theorem four_color_semantic_bound_law(DefinitionState *,const char *,Symbol lhs,Symbol rhs);
Theorem four_color_count_cardinality_operations(DefinitionState *,Symbol count,Symbol row,
                                               bool intersection,Symbol target);
Theorem four_color_fit_count_limit(DefinitionState *,Symbol list,Symbol observation);
#endif
