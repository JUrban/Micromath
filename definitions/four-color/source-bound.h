#ifndef MICROMATH_FOUR_COLOR_SOURCE_BOUND_H
#define MICROMATH_FOUR_COLOR_SOURCE_BOUND_H
#include "guarded-bound.h"
/* C=(local, matches), local=(degree,part,unusedSites,bound,unusedNeg,nodes).
 * Same postorder node grammar as guarded bounds. Here the upper table is the
 * source-rule table at the unrotated anchor and there is NO lower table.
 * The conclusion retains actual source exclusions, not catalog identifiers. */
enum { SB_TABLE=GB_OPS,SB_E_VALID_ROW,SB_E_VALID_ALL,SB_BAD_ROW,SB_BAD_COUNT,
 SB_POSS_ROW,SB_POSS_COUNT,SB_NODE_ROW,SB_NODE_ALL,SB_CHECK,
 SB_INSTANCE,SB_VECTOR_INSTANCE,SB_VECTOR_CONCLUSION,SB_INTERMEDIATE,
 SB_MAP_INSTANCE,SB_MAP_CONCLUSION,SB_ACTIVE_INSTANCE,SB_ACTIVE_VECTOR,SB_OPS };
/* Active-instance data is (C, selected matches). The quantified vector bound
 * is binary in C and selected matches. Safety of these matches is discharged
 * separately using the indices in the original input. */
Symbol four_color_source_bound_require(DefinitionState*,unsigned);
const char*four_color_source_bound_name(unsigned);
bool four_color_source_bound_fold(unsigned,unsigned*,unsigned*);
#endif
