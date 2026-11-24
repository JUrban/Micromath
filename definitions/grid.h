#ifndef MICROMATH_GRID_DEFINITIONS_H
#define MICROMATH_GRID_DEFINITIONS_H
#include "definition.h"
/* Ordered consecutive real coordinates from a set; X packs both endpoints. */
Symbol require_next_coordinate(DefinitionState *);
/* Undirected adjacency of distinct consecutive coordinates. */
Symbol require_grid_neighbor(DefinitionState *);
/* A complex grid vertex, with Y packing the two coordinate sets. */
Symbol require_grid_vertex(DefinitionState *);
/* X packs two complex endpoints; Y packs the two coordinate sets. */
Symbol require_grid_edge(DefinitionState *);
/* Coordinates strictly above X in Y; minimum when this set is nonempty finite. */
Symbol require_upper_coordinates(DefinitionState *);
Symbol require_following_coordinate(DefinitionState *);
/* Increasing finite graph walk, with consecutive vertices in real set Y. */
Symbol require_coordinate_walk(DefinitionState *);
/* Append the chosen next coordinate after the endpoint of X in Y. */
Symbol require_advance_coordinate_walk(DefinitionState *);
/* Coordinate images of a point set; shared by one or several finite walks. */
Symbol require_coordinate_grid(DefinitionState *);
/* Union of vertex images of a set of walks (no validity assumption). */
Symbol require_walk_family_vertices(DefinitionState *);
/* Simple open grid walk with at least two edges and a closing grid edge. */
Symbol require_grid_polygon(DefinitionState *);
/* Open-walk trace union the endpoint-to-start axis segment. */
Symbol require_polygon_trace(DefinitionState *);
/* Points whose real or imaginary coordinate belongs to the corresponding grid set. */
Symbol require_grid_lines(DefinitionState *);
/* X packs horizontal/vertical endpoint pairs; each is consecutive in grid Y. */
Symbol require_grid_cell(DefinitionState *);
Symbol require_same_grid_edge(DefinitionState *); /* unordered equality of two endpoint pairs */
Symbol require_grid_edge_interior(DefinitionState *); /* axis trace with both endpoints removed */
Symbol require_polygon_omits_edge(DefinitionState *); /* walk X and its closing edge omit Y, up to reversal */
Symbol require_grid_cell_point(DefinitionState *); /* chosen point of the open cell */
/* X packs canonical cells; Y packs the grid and polygon. */
Symbol require_grid_cell_adjacent(DefinitionState *);
/* Finite canonical cell records, selected from two coordinate-pair products. */
Symbol require_grid_cells(DefinitionState *);
/* Rebuild all three pairs from the four endpoint projections. */
Symbol require_grid_cell_record(DefinitionState *);
/* Add the endpoints of rectangle Y to the coordinate sets of grid X. */
Symbol require_padded_grid(DefinitionState *);
/* Indexed cyclic edge, with the last index closing back to the start. */
Symbol require_polygon_edge(DefinitionState *);
/* Named trace of an indexed cyclic edge, also usable under binders. */
Symbol require_polygon_edge_trace(DefinitionState *);
/* X is an endpoint pair, Y the origin of a rightward horizontal ray. */
Symbol require_ray_crossing(DefinitionState *);
/* X is a vertex, Y=(oldOrigin,newOrigin); side test and half-open height gap. */
Symbol require_ray_endpoint_change(DefinitionState *);
/* Vertex contribution graph on all indices through the stored last vertex. */
Symbol require_polygon_endpoint_values(DefinitionState *);
/* Finite set of edge indices crossing that ray, and its rounded parity. */
Symbol require_polygon_crossings(DefinitionState *);
Symbol require_polygon_parity(DefinitionState *);
/* Family of all indexed edge traces except Y, and its union. */
Symbol require_polygon_other_edges(DefinitionState *);
Symbol require_polygon_other_trace(DefinitionState *);
#endif
