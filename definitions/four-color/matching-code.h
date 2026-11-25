#ifndef MICROMATH_FOUR_COLOR_MATCHING_CODE_H
#define MICROMATH_FOUR_COLOR_MATCHING_CODE_H
#include "definitions/definition.h"
/* Unary port-list polynomial; each port is (mask bit, triangular chord row).
 * These preserve arbitrary Boolean values, not merely rounded propositions. */
Symbol require_color_matching_factor(DefinitionState *);
/* X=first port, Y=(remaining ports, already traversed inside ports). */
Symbol require_color_matching_partners(DefinitionState *);
/* X=port-count tick list, Y=(moves, triangular chord data). */
Symbol require_color_move_coverage(DefinitionState *);
Symbol require_color_move_cover(DefinitionState *);
/* Parametric in an explicit goodness operation G(model,(trace,trace)).
 * X=(model,trace), Y=moves. Does not assert any property of G. The experiment
 * currently supplies its still-uninterpreted goodness interface here. */
Symbol define_color_move_predecessors(DefinitionState *,unsigned direction,Symbol goodness);
#endif
