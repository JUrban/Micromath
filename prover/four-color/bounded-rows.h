#ifndef MICROMATH_FOUR_COLOR_BOUNDED_ROWS_H
#define MICROMATH_FOUR_COLOR_BOUNDED_ROWS_H
#include "definitions/definition.h"
/* The native fold is the raw natural conjunction of the specified rows. */
Theorem four_color_raw_bounded_conjunction(DefinitionState *,Symbol operation,Symbol left,Symbol right,
  Symbol end,Symbol body,Theorem natural_end);
/* Native conjunction = bounded forall, under natural(end). An explicit
 * equation row(bvar0,ctxLift(data)) = roundBool(row(bvar0,ctxLift(data)))
 * handles rows whose proposition proof uses another mathematical theorem.
 * Pass zero to use the ordinary structural proposition derivation. */
Theorem four_color_bounded_row_law_with_round(DefinitionState *,Symbol operation,
  Symbol row,Symbol end,Symbol data,Theorem natural_end,Theorem row_rounding);
/* The inline body binds the index. The operation folds it up to end, and
 * row_rounding proves body = roundBool(body). */
Theorem four_color_bounded_conjunction_law(DefinitionState *,Symbol operation,Symbol left,Symbol right,
  Symbol end,Symbol body,Theorem natural_end,Theorem row_rounding);
#endif
