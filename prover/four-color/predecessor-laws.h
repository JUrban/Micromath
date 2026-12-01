#ifndef MICROMATH_FOUR_COLOR_PREDECESSOR_LAWS_H
#define MICROMATH_FOUR_COLOR_PREDECESSOR_LAWS_H
#include "definitions/definition.h"
/* G is the actual goodness operation, G(model,(trace,trace)). These getters
 * assert no property of G and retain the raw unrounded predecessor fold. */
Theorem four_color_predecessors_empty(DefinitionState *,unsigned direction,Symbol goodness);
Theorem four_color_predecessors_fold(DefinitionState *,unsigned direction,Symbol goodness);
Theorem four_color_predecessors_round(DefinitionState *,unsigned direction,Symbol goodness);
/* For a defined proposition-valued goodness operation, prove the raw fold
 * equals the bounded universal directly. Roundedness is proved, not assumed. */
Theorem four_color_predecessors_semantic(DefinitionState *,unsigned direction,Symbol goodness);
Theorem four_color_predecessors_semantics(DefinitionState *);
Theorem four_color_predecessors_rounds(DefinitionState *);
/* Raw constructor equations. Cons uses X=data,Y=(move,tail); append uses
 * X=(left,right),Y=data, matching the compiler's three-argument packing. */
Theorem four_color_predecessors_cons(DefinitionState *,unsigned direction,Symbol goodness);
Theorem four_color_predecessors_append(DefinitionState *,unsigned direction,Symbol goodness);
Theorem four_color_predecessors_constructors(DefinitionState *,bool append);
/* X=data,Y=(mask,tail): cons of this palette becomes the compiled-run
 * goodness obligation and the remaining predecessor fold. */
Theorem four_color_predecessors_palette(DefinitionState *,unsigned direction,Symbol goodness,unsigned palette);
Theorem four_color_predecessors_palettes(DefinitionState *);
/* Native compiler packing, including its explicit model argument. kind=0
 * empty, 1 append, 2 palette; the full application statement is checked. */
Theorem four_color_predecessors_native(DefinitionState *,unsigned direction,Symbol goodness,unsigned kind,unsigned palette,ThmBody expected);
#endif
