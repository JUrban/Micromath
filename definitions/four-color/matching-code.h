#ifndef MICROMATH_FOUR_COLOR_MATCHING_CODE_H
#define MICROMATH_FOUR_COLOR_MATCHING_CODE_H
#include "definitions/definition.h"
/* Unary port-list polynomial; each port is (mask bit, triangular chord row).
 * These preserve arbitrary Boolean values, not merely rounded propositions. */
Symbol require_color_matching_factor(DefinitionState *);
/* Semantic index set of matchings on toNat(X), and the raw chord product
 * for port list X and matching Y. These are the factor's existing definitions. */
Symbol require_color_matching_set(DefinitionState *);
Symbol require_color_matching_product(DefinitionState *);
/* X=(port list,matching), Y=index. Each chord contributes once, at its lower
 * endpoint; the other endpoint contributes True. */
Symbol require_color_matching_chord(DefinitionState *);
/* Semantic raw first-chord disjunction.
 * X=first port, Y=(remaining ports, preceding inside ports). */
Symbol require_color_matching_choices(DefinitionState *);
/* X=port-count tick list, Y=(moves, triangular chord data). */
Symbol require_color_move_coverage(DefinitionState *);
Symbol require_color_move_cover(DefinitionState *);
/* Mathematical selections and coverage, independent of a counterexample.
 * Cover arguments: X=port-count ticks, Y=moves (mask,palette token). */
Symbol require_color_mask_selection(DefinitionState *);
Symbol require_color_move_selections(DefinitionState *);
Symbol require_color_semantic_move_cover(DefinitionState *);
Symbol require_color_closed_move_cover(DefinitionState *);
/* X=word, Y=mask. Active-port ranks select letters to XOR by direction,
 * followed by the zero-fixing palette. Invalid letters are preserved (the
 * compiler's zero output instruction means copy, not clamp). */
Symbol define_color_mask_action(DefinitionState *,unsigned direction,unsigned palette);
Symbol define_color_mask_trace_claim(DefinitionState *,unsigned direction,unsigned palette);
/* Native six-field packing: X=(model,(word,(lengthTicks,(activeTicks,moves)))),
 * Y=the unused second argument of goodness. */
Symbol define_color_sufficient_claim(DefinitionState *,unsigned direction,Symbol goodness);
/* Parametric in an explicit goodness operation G(model,(trace,trace)).
 * X=(model,trace), Y=moves. Does not assert any property of G. The experiment
 * supplies semantic goodness. The AND fold deliberately stays unrounded. */
/* Semantic one-move condition; the fold and quantified view share it.
 * roundBool(predecessors) = allPredecessors, not the raw equality for
 * arbitrary unrounded G. No rounding is inserted in the compiler fold. */
Symbol define_color_move_condition(DefinitionState *,unsigned direction,Symbol goodness);
Symbol define_color_all_predecessors(DefinitionState *,unsigned direction,Symbol goodness);
Symbol define_color_move_predecessors(DefinitionState *,unsigned direction,Symbol goodness);
#endif
