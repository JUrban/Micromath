#ifndef MICROMATH_FOUR_COLOR_STRUCTURAL_LAWS_H
#define MICROMATH_FOUR_COLOR_STRUCTURAL_LAWS_H
#include "definitions/definition.h"
/* No assumptions: these providers use the ordinary finitary library only.
 * Supported schemas are built during recording, never in the input snapshot. */
bool four_color_structural_law_available(const char *name);
Theorem four_color_structural_law(DefinitionState *,const char *name,Symbol lhs,Symbol rhs);
bool four_color_intersection_law_available(const char *name);
Theorem four_color_intersection_law(DefinitionState *,const char *,Symbol,Symbol);
bool four_color_range_law_available(const char *name);
Theorem four_color_range_law(DefinitionState *,const char *,Symbol,Symbol);
bool four_color_scalar_law_available(const char *name);
Theorem four_color_scalar_law(DefinitionState *,const char *name,Symbol lhs,Symbol rhs);
Theorem four_color_bit_transitive(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_bit_cons(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_subtract_successors(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_subtract_from_zero(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_list_equality(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_list_present_at(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_list_present_head(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_list_absent_concat(DefinitionState *,Symbol lhs,Symbol rhs,bool reverse);
Theorem four_color_list_count_concat(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_projected_edge_count(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_projected_group_count(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_normalized_index_count(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_list_count_cons(DefinitionState *,Symbol lhs,Symbol rhs);
/* The occurrence count of a totalized list is always natural. */
Theorem four_color_list_count_natural(DefinitionState *,Symbol list,Symbol item);
Theorem four_color_orbit_count_law(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_euler_cardinality_law(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_intersection_constructor(DefinitionState *,bool concat,Symbol lhs,Symbol rhs);
Theorem four_color_at_concat(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_at_concat_right(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_at_tail(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_length_concat(DefinitionState *,Symbol lhs,Symbol rhs);
/* Specialize the two explicit generic bulk-fold equations. This provider
 * admits nothing; its returned theorem depends on the supplied kernel law. */
bool four_color_bulk_law_available(const char *name);
Theorem four_color_bulk_law(DefinitionState *,const char *name,Symbol lhs,Symbol rhs,Theorem fold_law);
/* Ordinary list-map constructor equations are specialized to the two key maps.
 * Empty, cons and concat are all proved in the list/function library. */
const char *four_color_map_law_premise(const char *name);
Theorem four_color_map_law(DefinitionState *,const char *,Symbol,Symbol,Theorem);
/* Reindexing intersection on the right is derived from count preservation.
 * The supplied theorem is retained as an explicit dependency. */
const char *four_color_reindex_law_premise(const char *);
Theorem four_color_reindex_count(DefinitionState *,Symbol lhs,Symbol rhs,bool intersection);
Theorem four_color_reindex_law(DefinitionState *,const char *,Symbol,Symbol,Theorem);
/* Shared adjacent-summary fold specialized to numeric, edge and name keys. */
const char *four_color_summary_law_premise(const char *name);
Theorem four_color_summary_law(DefinitionState *,const char *,Symbol,Symbol,Theorem);
Theorem four_color_summary_associative(DefinitionState *,Symbol,Symbol);
Theorem four_color_range_count(DefinitionState *,Symbol lhs,Symbol rhs,bool full);
Theorem four_color_range_prefix_normalized(DefinitionState *,Symbol word,Symbol n,Theorem natural_n);
Theorem four_color_range_associative_at(DefinitionState *,Symbol a,Symbol b,Symbol c,Theorem normal_a,Theorem normal_b,Theorem normal_c);
Theorem four_color_numeric_range_concat(DefinitionState *,Symbol,Symbol);
Theorem four_color_summary_concat(DefinitionState *,Symbol,Symbol);
Theorem four_color_summary_suffix(DefinitionState *,Symbol,Symbol);
Theorem four_color_summary_prefix(DefinitionState *,Symbol,Symbol);
/* natural(p1(X)) implies the two raw prefix endpoints for word p0(X), model Y. */
Theorem four_color_summary_endpoint_law(DefinitionState *);
Theorem four_color_summary_endpoints(DefinitionState *,Symbol,Symbol);
Theorem four_color_numeric_sorted_summary(DefinitionState *,Symbol,Symbol);
Theorem four_color_range_from_sorted(DefinitionState *,Symbol,Symbol);
Theorem four_color_summary_inter_right(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_summary_inter_zero(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_summary_count_one(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_summary_count_zero(DefinitionState *,Symbol,Symbol);
/* Query adapters require both the generic guarded law and an actual theorem
 * certifying the chosen fixed model. Neither metadata nor the kind is proof. */
const char *four_color_query_law_premise(const char *name);
Theorem four_color_query_law(DefinitionState *,const char *,Symbol,Symbol,Theorem,Theorem);
/* An in-range entry is present; strict summary uniqueness makes its count
 * one. Both supplied kernel interfaces remain explicit dependencies. */
Theorem four_color_sorted_count_at(DefinitionState *,Symbol,Symbol,Theorem uniqueness,Theorem sorted_summary);
/* Leaf faithfulness uses ordinary equality laws. Model validity combines it
 * with an explicit strict-order premise, never an unchecked host claim. */
bool four_color_model_law_available(const char *);
Theorem four_color_model_law(DefinitionState *,const char *,Symbol,Symbol,Theorem,Theorem);
/* Natural/edge orders and all irreflexivity use ordinary proofs. Name order
 * consumes a checked bit-transitivity premise; no other case uses a premise. */
bool four_color_order_law_available(const char *);
Theorem four_color_order_law(DefinitionState *,const char *,Symbol,Symbol,Theorem);
/* Checked replacement of a subterm in an open first-order expression. */
Theorem four_color_replace_structural_term(Symbol value,Theorem equation);
#endif
