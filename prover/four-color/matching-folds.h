#ifndef MICROMATH_FOUR_COLOR_MATCHING_FOLDS_H
#define MICROMATH_FOUR_COLOR_MATCHING_FOLDS_H
#include "definitions/definition.h"
/* Raw, unrounded equations in the compiler's argument layouts.
 * Empty: X=ticks,Y=rows. Cons/concat: X=(ticks,(head/tail or left/right)),
 * Y=rows. Cover: X=(ticks,moves),Y=rows. */
enum FourColorCoverageLaw { FC_COVERAGE_EMPTY,FC_COVERAGE_CONS,FC_COVERAGE_CONCAT,FC_COVERAGE_DEFINITION };
enum { FC_MATCHING_PARTNERS_EMPTY=4,FC_MATCHING_FACTOR_EMPTY=5,FC_MATCHING_PARTNER_LAST=6,FC_MATCHING_PARTNER_NEXT=7,FC_MATCHING_FACTOR_CONS=8,FC_COVERAGE_REFLECTION=9 };
Theorem four_color_coverage_equation(DefinitionState *,unsigned kind);
Theorem four_color_coverage_native(DefinitionState *,unsigned kind,ThmBody expected);
/* factor(X) = finiteOrFold(matchingSet(length(X)), b. product(X,b)). */
Theorem four_color_matching_factor_fold(DefinitionState *);
Theorem four_color_matching_factor_bound(DefinitionState *);
Theorem four_color_matching_factor_weighted_bound(DefinitionState *);
Theorem four_color_matching_factor_cons_bound(DefinitionState *);
Theorem four_color_matching_factor_cons(DefinitionState *);
Theorem four_color_matching_product_round(DefinitionState *);
Theorem four_color_matching_factor_round(DefinitionState *);
Theorem four_color_coverage_round(DefinitionState *);
Theorem four_color_mask_selection_member(DefinitionState *);
Theorem four_color_mask_bit_member(DefinitionState *);
Theorem four_color_mask_valid_selection(DefinitionState *);
Theorem four_color_matching_chord_round(DefinitionState *);
Theorem four_color_chord_rows_realize(DefinitionState *);
Theorem four_color_chord_matrix_realize(DefinitionState *);
Theorem four_color_chord_valuation(DefinitionState *);
Theorem four_color_matching_factor_selected(DefinitionState *,Symbol target);
Theorem four_color_matching_coverage_reflection(DefinitionState *,Symbol target);
Theorem four_color_matching_factor_empty(DefinitionState *);
/* product(X,Y) is the raw bounded conjunction of its chord weights. */
Theorem four_color_matching_product_fold(DefinitionState *);
/* X=(ports,matching), Y=(m,n): length(ports)=toNat(m)+toNat(n) implies
 * splitting the raw chord product into the two adjacent intervals. */
Theorem four_color_matching_product_interval(DefinitionState *);
/* X=(ports,matching), Y=(restricted domain,index). Function/domain premises
 * ensure that restriction preserves the observed mate and hence its weight. */
Theorem four_color_matching_chord_restrict(DefinitionState *);
/* A chord returning to index zero contributes the neutral factor. */
Theorem four_color_matching_chord_zero_mate(DefinitionState *);
/* X=(word,permutation), Y=(count,(offset,index)): evaluating a chord
 * in a sliced word agrees with translating both endpoints and the graph. */
Theorem four_color_matching_chord_shift(DefinitionState *);
Theorem four_color_matching_product_shift(DefinitionState *);
Theorem four_color_matching_product_cut(DefinitionState *);
Theorem four_color_matching_product_subgraph(DefinitionState *);
Theorem four_color_matching_product_join(DefinitionState *);
Theorem four_color_matching_product_decomposition(DefinitionState *,Symbol target);
/* Internal semantic recipe: a guarded equality of observed mates implies
 * equality of the two chord weights at that index. */
Theorem four_color_matching_chord_mates(DefinitionState *,Symbol word,Symbol index,
                                      Symbol first,Symbol second,Theorem mates);
Theorem four_color_matching_choices_empty(DefinitionState *);
Theorem four_color_matching_choices_last(DefinitionState *);
/* X=(head,tail), Y in length(tail): shifted suffix after cons. */
Theorem four_color_matching_suffix_cons(DefinitionState *);
Theorem four_color_matching_first_weight(DefinitionState *);
Theorem four_color_matching_first_offset(DefinitionState *);
Theorem four_color_matching_cons_slices(DefinitionState *);
Theorem four_color_matching_cons_join(DefinitionState *);
Theorem four_color_matching_choices_shift(DefinitionState *);
Theorem four_color_matching_choices_next(DefinitionState *);
/* 0: chord, 1: product, 2: factor depend only on normalized ports. */
Theorem four_color_matching_normalized(DefinitionState *,unsigned kind);
#endif
