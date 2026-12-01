#ifndef MICROMATH_FOUR_COLOR_NATURAL_FOLD_H
#define MICROMATH_FOUR_COLOR_NATURAL_FOLD_H
#include "definitions/definition.h"
/* Exact equations for a defined natural-recursion fold. These specialize
 * the existing recursion theorems; no assumptions or new recursion engine.
 * The step's left argument must be natSucc(X), as in its generic law. */
Theorem four_color_natural_fold_zero(DefinitionState *,Symbol lhs);
Theorem four_color_natural_fold_step(DefinitionState *,Symbol lhs,Symbol rhs);
#endif
