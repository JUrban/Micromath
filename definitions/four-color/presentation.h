#ifndef MICROMATH_FOUR_COLOR_PRESENTATION_H
#define MICROMATH_FOUR_COLOR_PRESENTATION_H
#include "hubcap-assembly.h"
/* P=(hub,rootPart,nodes,hubcaps,matches), False terminated.
 * Node=(box,kind,pivot,low,high), False terminated; last node is root.
 * Kinds: 0 checked hubcap, 1 complementary <=cut/>cut split,
 * 2 checked match. All exclusions remain in the conclusion. */
enum { PP_NODE_ROW=HA_OPS,PP_NODE_ALL,PP_CHECK,
 PP_HUB_ROW,PP_HUB_ALL,PP_SAFE_HUB_ROW,PP_SAFE_HUB_ALL,
 PP_PREMISE,PP_INSTANCE,PP_CONCLUSION,PP_OPS };
Symbol four_color_presentation_require(DefinitionState *,unsigned);
const char *four_color_presentation_name(unsigned);
bool four_color_presentation_fold(unsigned,unsigned*,unsigned*);
#endif
