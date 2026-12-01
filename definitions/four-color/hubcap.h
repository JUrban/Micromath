#ifndef MICROMATH_FOUR_COLOR_HUBCAP_H
#define MICROMATH_FOUR_COLOR_HUBCAP_H
#include "definitions/definition.h"
/* H=(hubSize, rows). Each row=(sites,(weight,(positive,negative))).
 * Sites is a list of one or two zero-based positions (multiplicity matters).
 * The bound is toNat(positive)-toNat(negative); weights are checked as 1 or 2.
 * The conclusion quantifies all score lists, normalizing their entries to Int. */
enum { HC_WEIGHT_ROW,HC_WEIGHT_SUM,HC_COVER_ROW,HC_COVER_ALL,
 HC_ENTRY_ROW,HC_ENTRY_ALL,HC_POS_ROW,HC_POS_SUM,HC_NEG_ROW,HC_NEG_SUM,
 HC_CHECK,HC_PREMISE_ROW,HC_PREMISES,HC_TOTAL,HC_CHARGE,HC_CONCLUSION,HC_OPS };
Symbol four_color_hubcap_require(DefinitionState *,unsigned);
const char *four_color_hubcap_name(unsigned);
bool four_color_hubcap_fold(unsigned,unsigned *row,unsigned *mode);
Symbol four_color_hubcap_weight_sum_body(DefinitionState *);
Symbol four_color_hubcap_positive_sum_body(DefinitionState *);
Symbol four_color_hubcap_negative_sum_body(DefinitionState *);
Symbol four_color_hubcap_total_sum_body(DefinitionState *);
Symbol four_color_hubcap_weighted_aggregation_body(DefinitionState *);
#endif
