#ifndef MICROMATH_FOUR_COLOR_PRESENTATION_SCOPE_H
#define MICROMATH_FOUR_COLOR_PRESENTATION_SCOPE_H
#include "presentation.h"
#include "part-split.h"
/* P=(hub,rootPart,nodes,hubcaps,matches,rootBase).
 * Node=(box,kind,pivot,first,second,base,labels).
 * Labels are node indices whose BASE is assumed successful in this scope.
 * Kinds 0/2: hubcap/match as in presentation.h.
 * 1: pivot=(cell,cut,firstHigh,otherBase); children are in proof order.
 * 3: identity label reuse, pivot=offset in labels.
 * 4: rotation reuse, pivot=(labelOffset,rotatedBox,sectorShift).
 * 5: mirror then rotation, pivot=(labelOffset,rotatedBox,sectorShift,typedSource).
 * 6/7: rotation/mirror of an earlier CLOSED node; first pivot field is its
 * index. Its labels must be empty and its base must equal its concrete box.
 * 8: typed reference split, pivot=(sector,location,cut,high,typedPart,typedBase).
 * First base is split(typedBase) when good, otherwise the first concrete child.
 * Root labels must be empty. Conclusion retains forced(rootBase,rootBox).
 */
enum { PS_SPLIT_BASE=PP_OPS,PS_LABEL_ROW=PP_OPS+TS_OPS-DR_OPS,PS_LABEL_ALL,PS_NODE_ROW,PS_NODE_ALL,PS_CHECK,
 PS_VALID,PS_FIT,PS_SUCCESS,PS_FORCED,PS_HYP_ROW,PS_HYP_ALL,PS_CLAIM,
 PS_PREMISE,PS_CONCLUSION,
 PS_LOCAL_ROW,PS_HEADER,PS_OBLIGATION,PS_PROVED_CLAIM,PS_STEP,PS_DIRECT_ROOT,PS_OPS };
Symbol four_color_presentation_scope_require(DefinitionState *,unsigned);
const char *four_color_presentation_scope_name(unsigned);
bool four_color_presentation_scope_fold(unsigned,unsigned*,unsigned*);
#endif
