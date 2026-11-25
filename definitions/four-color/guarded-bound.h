#ifndef MICROMATH_FOUR_COLOR_GUARDED_BOUND_H
#define MICROMATH_FOUR_COLOR_GUARDED_BOUND_H
#include "local-bound.h"
#include "quiz-match.h"
/* C=(localBoundData,matchList). Existing DAG node kinds 0..2 retain their
 * meaning. Kind 3: pivot indexes a checked match whose box contains this
 * node's box, at the same hub. Kind 4: pivot=(cell,cut), children cover <=cut
 * and >cut with unchanged exclusions. No forbidden-box premise is discharged.
 * Vector theorem keeps those premises; map theorem keeps configuration
 * exclusions. See prover/four-color/GuardedBounds.md. */
enum { GB_QM_BASE=LB_OPS,GB_MATCH_ROW=LB_OPS+QM_OPS,GB_MATCH_ALL,
 GB_NODE_ROW,GB_NODE_ALL,GB_CHECK,GB_AVOID_ROW,GB_AVOID_ALL,
 GB_VECTOR_INSTANCE,GB_VECTOR_CONCLUSION,GB_INTERMEDIATE,
 GB_EXCLUDED,GB_SAFE_ROW,GB_SAFE_ALL,GB_MAP_INSTANCE,GB_MAP_CONCLUSION,
 GB_SAMPLE,GB_OPS };
Symbol four_color_guarded_bound_require(DefinitionState *,unsigned);
const char *four_color_guarded_bound_name(unsigned);
bool four_color_guarded_bound_fold(unsigned,unsigned*,unsigned*);
#endif
