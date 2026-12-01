#ifndef MICROMATH_FOUR_COLOR_HUBCAP_ASSEMBLY_H
#define MICROMATH_FOUR_COLOR_HUBCAP_ASSEMBLY_H
#include "guarded-bound.h"
#include "hubcap.h"
/* A=(H,(part,bounds)), H=(hub,weightedRows). Each bound is a full GB input.
 * Alignment, local conclusions and U1's conclusion are distinct premises.
 * The final map charge bound retains every configuration exclusion. */
enum { HA_HC_BASE=GB_OPS,HA_ALIGN_ROW=GB_OPS+HC_OPS,HA_ALIGN_ALL,HA_ALIGN,
 HA_LOCAL_ROW,HA_LOCAL_ALL,HA_SAFE_ROW,HA_SAFE_ALL,HA_PREMISE,
 HA_SCORE_INSTANCE,HA_SCORE_CONCLUSION,HA_SCORE_STAGE,
 HA_FINAL_INSTANCE,HA_CONCLUSION,HA_OPS };
Symbol four_color_hubcap_assembly_require(DefinitionState *,unsigned);
const char *four_color_hubcap_assembly_name(unsigned);
bool four_color_hubcap_assembly_fold(unsigned,unsigned*,unsigned*);
Symbol require_map_discharge_outgoing(DefinitionState *); /* G,dart */
Symbol require_map_discharge_score(DefinitionState *); /* G,dart */
Symbol require_map_discharge_scores(DefinitionState *); /* G,(anchor,n) */
Symbol require_map_discharge_charge(DefinitionState *); /* G,anchor */
Symbol four_color_hubcap_score_map_body(DefinitionState *);
Symbol four_color_hubcap_count_score_body(DefinitionState *);
#endif
