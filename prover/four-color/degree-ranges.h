#ifndef MICROMATH_FOUR_COLOR_DEGREE_RANGES_H
#define MICROMATH_FOUR_COLOR_DEGREE_RANGES_H
#include "definitions/definition.h"

/* A fitting-degree implication at every degree gives padded containment. */
Theorem four_color_range_containment_from_fits(DefinitionState *,Symbol inner,Symbol outer);
/* lt(toNat(degree),toNat(natSucc(endpoint))) =
 * lt(toNat(degree),toNat(endpoint)) || eq(toNat(degree),toNat(endpoint)). */
Theorem four_color_degree_successor_membership(DefinitionState *,Symbol degree,Symbol endpoint);
#endif
