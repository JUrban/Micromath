#ifndef MICROMATH_FOUR_COLOR_PART_MAP_H
#define MICROMATH_FOUR_COLOR_PART_MAP_H
#include "definitions/definition.h"
/* The map-facing adapter for the flat degree boxes in parts.h. All map/list/
 * natural arguments are totalized by the existing operations. No universes.
 * A sector is [spoke,hat,fan1,fan2,fan3] at an anchor dart x. Locations are
 * edge x, edge(face^2(edge x)), ..., edge(face^5(edge x)), as in part.v.
 * Sectors advance by face. Nonexistent/unconstrained fans are simply ignored
 * by their [0,infinity) range; explicit fans in the importer fix spoke degree. */
Symbol require_map_degree_sector(DefinitionState *); /* X=map,Y=anchor */
Symbol require_map_degree_observations(DefinitionState *); /* X=map,Y=(anchor,n) */
Symbol require_map_degree_prefix(DefinitionState *); /* X=n,Y=(map,anchor) */
Symbol four_color_map_degree_prefix_zero_body(DefinitionState *);
Symbol four_color_map_degree_prefix_step_body(DefinitionState *);
Symbol four_color_map_degree_prefix_observations_body(DefinitionState *);
Symbol four_color_map_degree_sector_shape_body(DefinitionState *);
Symbol four_color_map_degree_sector_reads_body(DefinitionState *);
Symbol four_color_map_degree_prefix_shape_body(DefinitionState *);
Symbol four_color_map_degree_prefix_fit_body(DefinitionState *);
Symbol four_color_map_degree_prefix_indexed_value_body(DefinitionState *);
Symbol four_color_discharge_box_prefix_shape_body(DefinitionState *);
Symbol four_color_discharge_box_prefix_indexed_value_body(DefinitionState *);
Symbol four_color_discharge_box_sector_read_body(DefinitionState *);
Symbol require_discharge_box_sector(DefinitionState *);
Symbol four_color_discharge_box_prefix_cons_body(DefinitionState *);
Symbol four_color_discharge_box_cons_body(DefinitionState *);
Symbol four_color_map_degree_prefix_head_body(DefinitionState *);
Symbol four_color_map_degree_observations_head_body(DefinitionState *);
Symbol require_map_discharge_raw_fit(DefinitionState *);
Symbol four_color_discharge_box_fit_empty_body(DefinitionState *);
Symbol four_color_discharge_box_fit_cons_body(DefinitionState *);
Symbol four_color_discharge_sector_fit_active_body(DefinitionState *);
Symbol require_discharge_sector_constraints(DefinitionState *);
Symbol four_color_discharge_map_sector_constraints_body(DefinitionState *);
Symbol four_color_map_degree_prefix_anchor_body(DefinitionState *);
Symbol four_color_map_degree_native_width_body(DefinitionState *);
Symbol four_color_map_degree_observations_width_body(DefinitionState *);
Symbol four_color_discharge_box_width_body(DefinitionState *);
Symbol four_color_map_degree_cell_fits_body(DefinitionState *);
Symbol four_color_map_degree_cell_arity_body(DefinitionState *);
Symbol four_color_map_degree_match_hub_natural_body(DefinitionState *);
Symbol four_color_map_degree_quiz_exact_arity_body(DefinitionState *);
Symbol four_color_map_degree_sector_next_body(DefinitionState *);
Symbol four_color_map_degree_sector_prev_body(DefinitionState *);
Symbol four_color_map_degree_sector_locations_body(DefinitionState *);
Symbol four_color_map_degree_quiz_fan_values_body(DefinitionState *);
Symbol four_color_map_degree_location_range_body(DefinitionState *);
Symbol four_color_map_degree_location_left_body(DefinitionState *);
Symbol four_color_map_degree_location_right_body(DefinitionState *);
Symbol four_color_map_degree_range_nonnil_body(DefinitionState *);
Symbol four_color_map_degree_match_root_edge_body(DefinitionState *);
/* X=degree box, Y=(map,(anchor,number of sectors)). Requires length box=5*n.
 * Partial fit does not constrain hub arity. Exact fit also sets hub arity=n. */
Symbol require_part_map_fit(DefinitionState *);
Symbol require_part_map_exact_fit(DefinitionState *);
Symbol four_color_map_degree_prefix_compose_body(DefinitionState *);
Symbol four_color_map_degree_prefix_period_body(DefinitionState *);
Symbol four_color_map_degree_observations_split_body(DefinitionState *);
#endif
