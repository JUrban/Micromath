#ifndef MICROMATH_FOUR_COLOR_SUFFICIENT_LAWS_H
#define MICROMATH_FOUR_COLOR_SUFFICIENT_LAWS_H
#include "definitions/definition.h"
/* One semantic Kempe inference, shared across graphs. The compiler composes
 * these native equations directly; no execution-history predicate is used.
 * X=(model,(word,(lengthTicks,(activeTicks,moves)))), Y is dummy data.
 * good is the defined view diagramCodeGood(p0(X),p0(Y)); no property of an
 * arbitrary opaque goodness symbol is assumed. Every adapter validates the
 * exact requested kernel theorem. */
Theorem four_color_sufficient(DefinitionState *,unsigned direction,Symbol good);
Theorem four_color_sufficient_tables(DefinitionState *);
Theorem four_color_sufficient_native(DefinitionState *,unsigned direction,
                                     Symbol good,ThmBody expected);
#endif
