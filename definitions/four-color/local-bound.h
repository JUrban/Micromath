#ifndef MICROMATH_FOUR_COLOR_LOCAL_BOUND_H
#define MICROMATH_FOUR_COLOR_LOCAL_BOUND_H
#include "discharge.h"
/* C=(hub,typedPart,sites,positive,negative,nodes), False-tailed tuples.
 * node=(box,excludedTargetIndices,kind,pivot,yesChild,noChild).
 * Postorder DAG: kind 0 arithmetic, 1 incompatible, 2 split on target fit.
 * No reducibility leaf. All scalar/list operations use totalization.
 * Sites are zero-based positions in the ORIGINAL part, not rule-aligned ones. */
enum { LB_ALIGN_ROW=DR_OPS,LB_ALIGN_ALL,LB_ALIGN,LB_TABLE_ROW,LB_TABLE_ALL,LB_TABLE,
 LB_SITE_S_ROW,LB_SITE_S_ALL,LB_SITE_T_ROW,LB_SITE_T_ALL,LB_SOURCES,LB_TARGETS,
 LB_ID_ROW,LB_ID_COUNT,LB_BOX_EQ_ROW,LB_BOX_EQ_ALL,LB_BOX_EQ,
 LB_SUB_ROW,LB_SUB_ALL,LB_SUB,LB_COMPAT_ROW,LB_COMPAT_ALL,LB_DIS,
 LB_EMPTY_ROW,LB_EMPTY_COUNT,LB_E_VALID_ROW,LB_E_VALID_ALL,
 LB_BAD_ROW,LB_BAD_COUNT,LB_POSS_ROW,LB_POSS_COUNT,LB_FORCE_ROW,LB_FORCE_COUNT,
 LB_MEET_ROW,LB_MEET_ALL,LB_MEET,LB_EX_EQ_ROW,LB_EX_EQ_ALL,LB_EX_EQ,
 LB_NODE_ROW,LB_NODE_ALL,LB_SITE_VALID_ROW,LB_SITE_VALID_ALL,LB_CHECK,
 LB_FIT_ROW,LB_FIT_COUNT,LB_INSTANCE,LB_CONCLUSION,LB_SAMPLE,LB_OPS };
Symbol four_color_local_bound_require(DefinitionState *,unsigned);
const char *four_color_local_bound_name(unsigned);
bool four_color_local_bound_fold(unsigned,unsigned*,unsigned*);
/* Whole-list wrapper, keeping the indexed recurrence for arbitrary prefixes. */
Symbol four_color_local_index_count_require(DefinitionState *);
Symbol four_color_part_fit_native_alignment_body(DefinitionState *);
Symbol four_color_local_bound_site_list(DefinitionState *,Symbol local);
#endif
