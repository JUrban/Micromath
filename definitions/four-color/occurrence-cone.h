#ifndef MICROMATH_FOUR_COLOR_OCCURRENCE_CONE_H
#define MICROMATH_FOUR_COLOR_OCCURRENCE_CONE_H
#include "finitary.h"

/* In the dual, the second coordinate is the side of the triangle at an
 * original dart. Tag zero is the side belonging to the original edge. */
Symbol require_occurrence_cone_dual(DefinitionState *);
Symbol require_occurrence_cone_dual_fields(DefinitionState *);
Symbol four_color_occurrence_cone_fields_body(DefinitionState *);
Symbol four_color_occurrence_cone_node_body(DefinitionState *);
Symbol four_color_occurrence_cone_faces_body(DefinitionState *);
Symbol four_color_occurrence_cone_geometry_body(DefinitionState *);
Symbol four_color_occurrence_cone_component_body(DefinitionState *);
Symbol four_color_occurrence_cone_counts_body(DefinitionState *);
Symbol four_color_occurrence_cone_eligible_body(DefinitionState *);

#endif
