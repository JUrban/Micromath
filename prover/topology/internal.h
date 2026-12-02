/* Private interface for separately compiled topology/Jordan proof modules.
 * The current definition state is scoped/restored by the theorem loader.
 * These helpers only construct ordinary kernel proofs; this is not a public
 * mathematics API. Keep module-specific helpers static. */
#ifndef MICROMATH_TOPOLOGY_INTERNAL_H
#define MICROMATH_TOPOLOGY_INTERNAL_H
#include <string.h>
#include "prover/topology/theorems.h"
#include "definitions/plane-topology.h"
#include "definitions/rectilinear.h"
#include "definitions/grid.h"
#include "prover/sets/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "definitions/auxiliary.h"
#include "definitions/complex.h"
#include "definitions/reals.h"
#include "definitions/rationals.h"
#include "prover/complex/theorems.h"
#include "prover/reals/theorems.h"
#include "prover/reals/polynomial.h"
#include "prover/core/setup.h"
#include "prover/core/load-axioms.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/algebra.h"
#include "prover/sets/graphs.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/context.h"
#include "definitions/set-theory.h"


extern DefinitionState *topology_state;
typedef Theorem (*TopologyDerivation)(void);

Theorem le_reflexive(Symbol x);
Theorem complex_fixed(Symbol p,Theorem member);
Theorem topology_curve_image_monotone(Symbol f,Symbol a,Symbol b,Theorem subset);
Theorem topology_curve_preimage_member(Symbol p,Symbol f,Symbol a);
Theorem topology_curve_map_output(Symbol f,Symbol p,Theorem continuous,Theorem realmember);
Theorem topology_concat_selected(Symbol pair,Symbol t,Theorem valid,Theorem condition,bool right);
Theorem topology_concat_two_positive(Symbol guard);
TopologyDerivation topology_component_count_derivation(const char *name);
TopologyDerivation topology_local_separation_derivation(const char *name);
TopologyDerivation topology_graph_paths_derivation(const char *name);
TopologyDerivation topology_five_arcs_k33_derivation(const char *name);
TopologyDerivation topology_theta_derivation(const char *name);
TopologyDerivation topology_theta_regions_derivation(const char *name);
TopologyDerivation topology_regions_derivation(const char *name);
TopologyDerivation topology_curve_chains_derivation(const char *name);
TopologyDerivation topology_drawn_paths_derivation(const char *name);
TopologyDerivation topology_drawn_finitary_derivation(const char *name);
TopologyDerivation topology_ear_splice_derivation(const char *name);
TopologyDerivation topology_five_arcs_derivation(const char *name);
TopologyDerivation topology_two_crosscuts_derivation(const char *name);
TopologyDerivation topology_outer_crosscut_derivation(const char *name);
TopologyDerivation topology_arc_surgery_derivation(const char *name);
TopologyDerivation topology_accessibility_derivation(const char *name);
TopologyDerivation topology_first_contact_derivation(const char *name);
Theorem curve_image_member(Symbol p,Symbol f,Symbol s);
Theorem interval_subset_reals(Symbol a,Symbol b);
Theorem topology_trapped_member(Symbol p,Symbol obstacle);
TopologyDerivation topology_trapped_derivation(const char *name);
TopologyDerivation topology_two_connected_derivation(const char *name);
TopologyDerivation topology_cycle_surgery_derivation(const char *name);
Theorem topology_connected_closed_cover(void);
TopologyDerivation topology_complementary_arcs_derivation(const char *name);
TopologyDerivation topology_subarcs_derivation(const char *name);
TopologyDerivation topology_affine_clearance_derivation(const char *name);
TopologyDerivation topology_oriented_lines_derivation(const char *name);
TopologyDerivation topology_signed_segments_derivation(const char *name);
TopologyDerivation topology_arc_exterior_derivation(const char *name);
TopologyDerivation topology_arc_complement_derivation(const char *name);

ThmBody topology_application(Symbol v,Symbol f);
void topology_axis_end(FolFold folds[12],FolFold coordinate[8],FolFold extra[3]);
void topology_axis_scopes(FolFold folds[12],FolFold coordinate[8],FolFold extra[3]);
Theorem topology_axis_trace_selected(Symbol x,Symbol y,bool vertical,Theorem condition);
Theorem topology_chain(Theorem a,Theorem b);
Theorem topology_component_member(Symbol p,Symbol a,Symbol s);
Theorem topology_complement_member(Symbol p,Symbol a);
void topology_coordinate_segment_end(FolFold folds[12],FolFold extra[8]);
void topology_coordinate_segment_scopes(FolFold folds[12],FolFold extra[8]);
void topology_coordinate_walk_end(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold walk[6],FolFold edges[3],FolFold extra[5]);
void topology_coordinate_walk_scopes(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold walk[6],FolFold edges[3],FolFold extra[5]);
Theorem topology_equal_chain(Theorem first,Theorem second);
Theorem topology_exact_truth(Theorem t);
Theorem topology_exact_under(Symbol g,Theorem t);
void topology_finite_index_bounds(Symbol n,Symbol k,Theorem nn,Theorem member,Theorem *oldBound,Theorem *nextBound);
Theorem topology_finite_label_value(Symbol domain,Symbol body,Symbol index,Theorem member);
Theorem topology_guarded_argument(Symbol op,Theorem equality,Symbol fixed,bool second);
Symbol topology_walk_prefix(Symbol n,Symbol graph);
Theorem topology_prefix_start(Symbol n,Symbol graph);
Theorem topology_prefix_end(Symbol n,Symbol graph,Theorem natural);
Theorem topology_prefix_trace_open(Symbol n,Symbol graph);
Theorem topology_indexed_trace_definition(Symbol w,Symbol i);
Theorem topology_interval_member(Symbol p,Symbol a,Symbol b);
Theorem topology_matched(Theorem t,Symbol v);
Theorem topology_natural_zero_successor(Symbol n,Theorem natural);
Theorem topology_negate_after_contradiction(Theorem contradiction);
Theorem topology_opened(Symbol f,Symbol x,Symbol y);
Theorem topology_rectangle_open_closed_inclusion(Symbol horizontal,Symbol vertical,Symbol guard);
Theorem topology_ordinal_self_successor_member(Symbol n,Symbol guard);
Theorem topology_paste_selection(Symbol test,Symbol a,Symbol b,bool yes);
void topology_polygon_end_scopes(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold walk[6],FolFold more[6],FolFold extra[11]);
Theorem topology_polygon_last_value(Theorem natural);
Theorem topology_polygon_natural(Theorem simple);
void topology_polygon_scopes(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold walk[6],FolFold more[6],FolFold extra[11]);
Theorem topology_connected_subset_side(Symbol p,Symbol s,Symbol ambient,Symbol side,Symbol other,Theorem conn,Theorem sub,Theorem member,Theorem self,Theorem sep);
Theorem topology_partition_path_component(Symbol p, Symbol ambient, Symbol side, Symbol other,
    Theorem ambientOpen, Theorem connected, Theorem subset, Theorem onSide, Theorem separation);
TopologyDerivation topology_filled_blocks_derivation(const char *name);
TopologyDerivation topology_bounded_region_derivation(const char *name);
Symbol topology_separation(Symbol a,Symbol b,Symbol s);
Theorem topology_minimum_bound(Symbol a,Symbol b,bool second);
Theorem topology_minimum_positive(Symbol a,Symbol b,Theorem pa,Theorem pb);
Theorem topology_ball_radius_monotone(Symbol a,Symbol r,Symbol s,Theorem order);
Theorem topology_strict_to_weak(Symbol a,Symbol b,Theorem strict);
Theorem topology_add_positive_above(Symbol c,Symbol r,Theorem positive);
Theorem topology_subtract_positive_below(Symbol c,Symbol r,Theorem positive);
Theorem topology_subtract_add_cancel(Symbol a,Symbol b);
Theorem topology_strict_first_normalized(Symbol a,Symbol b);
Theorem topology_subtract_compare(Symbol a,Symbol b,Symbol c);
Theorem topology_subtract_swap(Symbol a,Symbol b);
Theorem topology_strict_negation(Symbol a,Symbol b,Theorem strict);
Theorem topology_strict_add(Symbol a,Symbol b,Symbol c,Theorem strict);
Theorem topology_strict_unequal(Symbol a,Symbol b,Theorem order);
Theorem topology_strict_weak(Symbol a,Symbol b,Symbol c,Theorem ab,Theorem bc);
Theorem topology_subset_chain(Symbol a,Symbol b,Symbol c,Theorem ab,Theorem bc);
Theorem topology_subset_member(Symbol p,Symbol a,Symbol b,Theorem subset,Theorem member);
Theorem topology_cardinal_truth(const char *name,Symbol a,Symbol b);
Theorem topology_implication(const char *name,Symbol a,Symbol b,Theorem premise);
Theorem topology_truth(const char *name,Symbol a,Symbol b);
Theorem topology_transitive(Symbol a,Symbol b,Symbol c,Theorem ab,Theorem bc);
void topology_uniform_end(FolFold *folds);
void topology_uniform_scopes(FolFold *folds);
Symbol topology_walk_count(Symbol walk);
Theorem topology_edge_walk_count(Symbol a,Symbol b);
Theorem topology_edge_walk_length(void);
Theorem topology_walk_count_natural(Symbol walk);
Theorem topology_walk_graph_count(Symbol n,Symbol body,Theorem natural);
Theorem topology_walk_structure(Symbol walk);
Theorem topology_walk_singleton_count(Symbol value);
Theorem topology_walk_snoc_count(Symbol walk,Symbol value,Theorem valid);
Theorem topology_walk_append_count(Symbol walk,Symbol value,Theorem valid);
Theorem topology_walk_vertex_list(Symbol walk,Theorem valid);
Theorem topology_walk_fixed_natural(Symbol n,Theorem natural);
Theorem topology_walk_natural_next(Symbol n);
Theorem topology_walk_next_as_successor(Symbol n,Theorem natural);
Theorem topology_walk_next_member(Symbol n,Symbol k,Theorem natn,Theorem member);
Theorem topology_walk_set_apply(const char *name,Symbol a,Symbol b,Theorem premise);
Theorem topology_walk_set_truth(const char *name,Symbol a,Symbol b);
Theorem topology_walk_successor_member(Symbol n,Symbol k,Theorem natural,Theorem either);
Theorem topology_weak_strict(Symbol a,Symbol b,Symbol c,Theorem ab,Theorem bc);

TopologyDerivation topology_vertex_sides_derivation(const char *name);
TopologyDerivation topology_edge_labels_derivation(const char *name);
TopologyDerivation topology_row_traversal_derivation(const char *name);
TopologyDerivation topology_grid_integration_derivation(const char *name);
TopologyDerivation topology_boundary_derivation(const char *name);
TopologyDerivation topology_polygon_witness_derivation(const char *name);
TopologyDerivation topology_uniform_grid_derivation(const char *name);
TopologyDerivation topology_sequence_order_derivation(const char *name);
TopologyDerivation topology_finite_chains_derivation(const char *name);
TopologyDerivation topology_crossings_derivation(const char *name);
TopologyDerivation topology_vertical_crossings_derivation(const char *name);
TopologyDerivation topology_cyclic_parity_derivation(const char *name);
TopologyDerivation topology_component_separation_derivation(const char *name);
TopologyDerivation topology_separator_crossing_derivation(const char *name);
TopologyDerivation topology_simple_transform_derivation(const char *name);
TopologyDerivation topology_short_arms_derivation(const char *name);
TopologyDerivation topology_embeddings_derivation(const char *name);
TopologyDerivation topology_k33_derivation(const char *name);
TopologyDerivation topology_crosscut_derivation(const char *name);
TopologyDerivation topology_edge_sets_derivation(const char *name);
TopologyDerivation topology_edge_parity_derivation(const char *name);
Theorem topology_polygon_trace_as_axis(Symbol w,Symbol k);
TopologyDerivation topology_edge_traversal_derivation(const char *name);
TopologyDerivation topology_path_parity_derivation(const char *name);
/* Ordered a in b in c: natural difference c-a, restoration, and length >=2. */
void topology_subarc_span(Symbol a,Symbol b,Symbol c,Theorem nc,Theorem ab,Theorem bc,Theorem *na,Theorem *nd,Theorem *restore,Theorem *large);
TopologyDerivation topology_sample_blocks_derivation(const char *name);
Theorem topology_real_ball_bounds(Symbol point,Symbol center,Symbol radius);
Theorem topology_absolute_upper(Symbol value,Symbol bound,Theorem upper,Theorem negativeUpper);
Theorem topology_absolute_bound(Symbol value,bool negative);
Theorem topology_affine_coordinates(Symbol endpoints,Symbol parameter);
Theorem topology_affine_projection(Theorem coordinates,bool imaginary);
Theorem topology_left_member(Symbol line,Symbol point);
Theorem topology_side_fixed(Symbol line,Symbol point);
TopologyDerivation topology_sample_grid_derivation(const char *name);
Theorem topology_closed_rectangle_member(Symbol horizontal,Symbol vertical,Symbol point);
Theorem topology_ball_membership(Symbol point,Symbol center,Symbol radius);
Theorem topology_distance_self(Symbol);
Theorem topology_zero_normalized(void);
TopologyDerivation topology_neighborhood_chain_derivation(const char *);
Theorem topology_distance_coordinates(Symbol a,Symbol b);
Theorem topology_maximum_upper(Symbol a,Symbol b,Symbol upper,Theorem first,Theorem second);
Theorem topology_maximum_bound(Symbol a,Symbol b,bool second);
TopologyDerivation topology_subdivision_derivation(const char *name);
TopologyDerivation topology_rectilinear_joining_derivation(const char *name);
TopologyDerivation topology_corridors_derivation(const char *name);
TopologyDerivation topology_metric_family_derivation(const char *name);
TopologyDerivation topology_curve_sampling_derivation(const char *name);
/* Metric closure/open-neighborhood elimination, sharing the existing recipes. */
Theorem topology_closure_member(Symbol point, Symbol set);
Theorem topology_open_radius(Symbol set, Symbol point, Theorem open, Theorem member);

TopologyDerivation topology_annulus_derivation(const char *);
TopologyDerivation topology_square_boundary_derivation(const char *);
Theorem topology_real_weak_ball_bounds(Symbol point,Symbol center,Symbol radius,Theorem bound);
Theorem topology_real_weak_ball_bound(Symbol point,Symbol center,Symbol radius,Theorem lower,Theorem upper);
Theorem topology_minimum_lower(Symbol a,Symbol b,Symbol c,Theorem ca,Theorem cb);
Theorem topology_minimum_strict_lower(Symbol c,Symbol a,Symbol b,Theorem ca,Theorem cb);
Theorem topology_absolute_nonnegative(Symbol);
Theorem topology_absolute_triangle(Symbol,Symbol);
Theorem topology_sum_order(Symbol a,Symbol b,Symbol c,Symbol d,Theorem ab,Theorem cd);
Theorem topology_unit_member(Symbol);
Theorem topology_real_graph_value(Symbol body,Symbol point,Theorem real);
Theorem topology_actual_real_distance(Symbol a,Symbol b,Theorem ar,Theorem br);
Theorem topology_interpolation_convex(Symbol a,Symbol b,Symbol t);
Theorem topology_weak_strict_sum(Symbol a,Symbol b,Symbol c,Symbol d,Theorem ab,Theorem cd);
#endif
