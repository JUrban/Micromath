#ifndef MICROMATH_FOUR_COLOR_PART_SPLIT_H
#define MICROMATH_FOUR_COLOR_PART_SPLIT_H
#include "discharge.h"
/* Reference typed refinement. Spec=(sector,location,cut,high), False terminated;
 * location 0..4 = spoke,hat,fan1,fan2,fan3; high=0 means <=cut, high=1 >cut.
 * Good checks a strict split and constructor availability. Split totalizes its
 * part with toDischargePart and returns it unchanged for an invalid spec.
 * Newly exposed fans use [5,infinity), not unconstrained observations: the
 * geometric exhaustiveness theorem requires a valid minimal-counterexample hub.
 */
enum { TS_TAG=DR_OPS,TS_GOOD_SECTOR,TS_GOOD,TS_SECTOR_SPLIT,TS_ROW,TS_ALL,
 TS_SPLIT,TS_TEST,TS_OPS };
Symbol four_color_part_split_require(DefinitionState*,unsigned);
Symbol require_typed_split_opposite(DefinitionState *);
const char *four_color_part_split_name(unsigned);
bool four_color_part_split_fold(unsigned,unsigned*,unsigned*);
#endif
