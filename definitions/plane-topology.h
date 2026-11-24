#ifndef MICROMATH_PLANE_TOPOLOGY_H
#define MICROMATH_PLANE_TOPOLOGY_H
#include "definition.h"
/* All definitions require at least one universe. Functions are set graphs,
 * not binder bodies; graphApply is used only behind the map typing premise. */
Symbol require_real_abs(DefinitionState *);
Symbol require_real_least(DefinitionState *); /* real X is an attained minimum of Y */
Symbol require_real_set_minimum(DefinitionState *); /* choice of a least real member, when one exists */
Symbol require_plane_distance(DefinitionState *); /* sup metric, normalized inputs */
Symbol require_plane_ball(DefinitionState *);
Symbol require_plane_complement(DefinitionState *);
Symbol require_plane_closure(DefinitionState *); /* positive-radius ball closure, restricted to C */
Symbol require_plane_open(DefinitionState *);
Symbol require_plane_open_in(DefinitionState *); /* openInC(A,S), includes A subset S */
Symbol require_plane_connected(DefinitionState *);
Symbol require_real_complex_map(DefinitionState *); /* domain exactly R, image in C */
Symbol require_real_complex_continuous_at(DefinitionState *); /* (graph, real point) */
Symbol require_real_complex_nonexpansive(DefinitionState *); /* includes map typing */
Symbol require_real_complex_uniform(DefinitionState *); /* graph, real domain subset */
Symbol require_real_complex_continuous(DefinitionState *); /* includes map typing */
Symbol require_real_interval(DefinitionState *); /* closed interval, totalized endpoints */
Symbol require_real_unit_interval(DefinitionState *);
Symbol require_real_half_unit_interval(DefinitionState *);
Symbol require_real_axis_curve(DefinitionState *); /* arity-zero symbol: graph of t -> toReal(t) */
Symbol require_constant_curve(DefinitionState *); /* R -> C with value toCpx(X) */
Symbol require_curve_preimage(DefinitionState *); /* graph, target set; restricted to reals */
Symbol require_curve_image_on(DefinitionState *); /* image of the given domain subset */
Symbol require_horizontal_curve(DefinitionState *);
Symbol require_vertical_curve(DefinitionState *);
Symbol require_plane_open_cover(DefinitionState *); /* subset, family */
Symbol require_plane_finite_subcover(DefinitionState *); /* finite subfamily covering subset */
Symbol require_plane_compact(DefinitionState *);
Symbol require_plane_open_envelope(DefinitionState *); /* ambient open representative of a relative-open set */
Symbol require_plane_point_separated(DefinitionState *); /* open neighborhood of X disjoint from Y */
Symbol require_plane_closed(DefinitionState *); /* subset of C with open complement */
Symbol require_plane_bounded(DefinitionState *); /* contained in a positive-radius ball about zero */
Symbol require_plane_metric_separated(DefinitionState *); /* positive lower bound on all cross distances */
Symbol require_inverse_continuous_curve(DefinitionState *); /* inverse of injective restriction, by relative-open images */
Symbol require_unit_clamp(DefinitionState *);
Symbol require_unit_reverse(DefinitionState *);
Symbol require_clamp_curve(DefinitionState *);
Symbol require_reverse_parameter(DefinitionState *);
Symbol require_reparam_curve(DefinitionState *); /* graph, real parameter binder */
Symbol require_clamped_curve(DefinitionState *);
Symbol require_reversed_curve(DefinitionState *);
Symbol require_real_complex_lipschitz(DefinitionState *); /* graph, positive real bound */
Symbol require_affine_parameter(DefinitionState *); /* t -> X*t+Y on reals */
Symbol require_real_continuous(DefinitionState *); /* continuousRC, with real values on real inputs */
Symbol require_compose_curve(DefinitionState *); /* outer graph, real parameter graph */
Symbol require_glue_curve(DefinitionState *); /* pair of curves, real cut */
Symbol require_concat_curve(DefinitionState *); /* two curves, traversed on the two halves of [0,1] */
Symbol require_path_in(DefinitionState *); /* curve, containing set */
Symbol require_arc_joined(DefinitionState *); /* distinct endpoints joined by an injective path */
Symbol require_path_joined(DefinitionState *); /* pair of endpoints, containing set */
Symbol require_curve_image(DefinitionState *); /* image of [0,1] under graph */
Symbol require_path_component(DefinitionState *); /* base point, containing set */
Symbol require_path_connected(DefinitionState *);
Symbol require_prefix_curve(DefinitionState *); /* curve, final parameter */
Symbol require_segment_parameter(DefinitionState *); /* affine traversal between real endpoints */
Symbol require_horizontal_segment(DefinitionState *); /* endpoint pair, fixed imaginary coordinate */
Symbol require_vertical_segment(DefinitionState *); /* endpoint pair, fixed real coordinate */
Symbol require_plane_arc(DefinitionState *); /* continuous R -> C, injective on [0,1] */
/* Open rectangle with horizontal endpoint pair X and vertical pair Y. */
Symbol require_open_rectangle(DefinitionState *);
Symbol require_closed_rectangle(DefinitionState *);
Symbol require_right_halfplane(DefinitionState *);
Symbol require_left_halfplane(DefinitionState *);
Symbol require_upper_halfplane(DefinitionState *);
Symbol require_lower_halfplane(DefinitionState *);
Symbol require_rectangle_exterior(DefinitionState *); /* complement of the closed rectangle */
Symbol require_trapped_points(DefinitionState *); /* bounded complementary components */
Symbol require_real_coordinate_curve(DefinitionState *);
Symbol require_negative_real_coordinate_curve(DefinitionState *);
Symbol require_imag_coordinate_curve(DefinitionState *);
Symbol require_negative_imag_coordinate_curve(DefinitionState *);
Symbol require_coordinate_extrema(DefinitionState *);
#endif
