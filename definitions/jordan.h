#ifndef MICROMATH_JORDAN_DEFINITIONS_H
#define MICROMATH_JORDAN_DEFINITIONS_H
#include "plane-topology.h"
Symbol require_simple_closed_curve(DefinitionState *); /* globally continuous R -> C */
/* twoComponentsC(S,pair(A,B)): two disjoint nonempty connected open pieces. */
Symbol require_two_plane_components(DefinitionState *);
Symbol require_two_path_components(DefinitionState *); /* ambient set, two representative points */
Symbol require_at_most_two_path_components(DefinitionState *); /* no three pairwise unjoined points */
Symbol require_grid_point_components(DefinitionState *); /* point, (grid,ambient) */
Symbol require_edge_midpoint(DefinitionState *); /* endpoint pair, unary */
Symbol require_grid_edge_components(DefinitionState *); /* edge, (grid,ambient) */
const DefinitionChallenge *jordan_challenges(size_t *);
const DefinitionChallenge *jordan_challenge(const char *);
Symbol require_grid_row_cell(DefinitionState *);
Symbol require_grid_row_side(DefinitionState *);
Symbol require_uniform_coordinate(DefinitionState *); /* index, (origin,mesh) */
Symbol require_uniform_axis(DefinitionState *); /* natural last index, (origin,mesh) */
Symbol require_uniform_axis_size(DefinitionState *); /* (origin,bound), positive mesh */
Symbol require_uniform_axis_frame(DefinitionState *); /* (lower,upper), mesh -> (last,(origin,mesh)) */
Symbol require_four_corner_walk(DefinitionState *);
Symbol require_cell_boundary_walk(DefinitionState *);
Symbol require_cell_edge_family(DefinitionState *);
Symbol require_grid_block_valid(DefinitionState *);
Symbol require_grid_block(DefinitionState *);
Symbol require_grid_block_filled(DefinitionState *);
Symbol require_uniform_window_record(DefinitionState *);
Symbol require_uniform_window_index(DefinitionState *);
Symbol require_upper_close_index(DefinitionState *);
Symbol require_block_core_cell(DefinitionState *);
Symbol require_three_step_axis(DefinitionState *);
Symbol require_metric_block_record(DefinitionState *);
Symbol require_metric_block_sample(DefinitionState *);
Symbol require_uniform_block_record(DefinitionState *);
Symbol require_uniform_block_grid(DefinitionState *);
Symbol require_sample_axis_index(DefinitionState *);
Symbol require_sample_grid_frames(DefinitionState *);
Symbol require_sample_grid_indices(DefinitionState *);
Symbol require_sample_grid_record(DefinitionState *);
Symbol require_sample_grid_block(DefinitionState *);
Symbol require_sample_grid_filled(DefinitionState *);
Symbol require_sample_grid_admissible(DefinitionState *);
#endif
