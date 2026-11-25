#ifndef MICROMATH_FOUR_COLOR_DISCHARGE_H
#define MICROMATH_FOUR_COLOR_DISCHARGE_H
#include "parts.h"
/* Reference syntax sector=(tag,[spoke,hat,fan1,fan2,fan3]). Tags 0..3
 * distinguish Pcons/Pcons6/Pcons7/Pcons8. Inactive fans are (5,infinity).
 * All scalar/list operations totalize. Validation checks canonical syntax.
 * This is intentionally distinct from the flat observation box in parts.h. */
enum { DR_RANGE_VALID=PT_OPS,DR_FIELDS_ROW,DR_FIELDS_ALL,DR_SECTOR_VALID,
 DR_VALID_ROW,DR_VALID_ALL,DR_VALID,DR_FIELD_EQ_ROW,DR_FIELD_EQ_ALL,DR_SECTOR_SAME,
 DR_EQ_ROW,DR_EQ_ALL,DR_SAME,DR_RULE_EQ_ROW,DR_RULE_EQ_ALL,DR_RULE_SAME,
 DR_SECTOR_AT,DR_MIRROR_ROW,DR_MIRROR_ALL,DR_MIRROR,
 DR_REFLECT_ROW,DR_REFLECT_ALL,DR_REFLECT,
 DR_CMP_SECTOR,DR_CMP_ROW,DR_SUB_ROW,DR_SUB_ALL,DR_DIS_ROW,DR_DIS_COUNT,DR_CMP,
 DR_C4_OK,DR_C4_H,DR_C4,DR_C5,DR_C12_OK,DR_C12_H,DR_C12,DR_C3,DR_CONVERSE,
 DR_SYM_ROW,DR_SYM_ALL,DR_SYM,DR_SOURCE_ROW,DR_SOURCE_ALL,DR_SOURCE,
 DR_TARGET_ROW,DR_TARGET_ALL,DR_TARGET,DR_FORCED_ROW,DR_FORCED_COUNT,
 DR_REMAIN_ROW,DR_REMAIN_ALL,DR_CLASSIFY,DR_RULE_VALID_ROW,DR_RULE_VALID_ALL,DR_BOX_ROW,DR_BOX_ALL,DR_BOX,DR_CHECK,DR_OPS };
Symbol four_color_discharge_require(DefinitionState *,unsigned);
const char *four_color_discharge_name(unsigned);
bool four_color_discharge_fold(unsigned,unsigned*,unsigned*);
/* Exact 38-entry reference multiset, including duplicate drule1. */
Symbol require_discharge_base_rules(DefinitionState *);
/* Public semantic interface: malformed syntax becomes the empty part. */
Symbol require_to_discharge_part(DefinitionState *);
Symbol require_discharge_part_fit(DefinitionState *); /* X=part,Y=degree vector */
Symbol require_discharge_map_fit(DefinitionState *); /* X=part,Y=(map,anchor) */
Symbol require_discharge_map_exact_fit(DefinitionState *);
#endif
