#ifndef MICROMATH_FOUR_COLOR_QUIZ_GEOMETRY_H
#define MICROMATH_FOUR_COLOR_QUIZ_GEOMETRY_H
#include "definitions/definition.h"
/* Actual darts, not an interpreter of quiz certificates. X is the ambient
 * map. Y=(kind,dart) for the move, (anchor,(kind,sector)) for the location.
 * Kinds agree with quiz-match.h; an unknown kind denotes the original dart. */
Symbol require_map_quiz_move(DefinitionState *);
Symbol require_map_quiz_location(DefinitionState *);
Symbol four_color_map_quiz_move_live_body(DefinitionState *);
Symbol four_color_map_quiz_location_live_body(DefinitionState *);
Symbol four_color_map_face_cycle_value_body(DefinitionState *);
Symbol four_color_map_face_cycle_start_body(DefinitionState *);
Symbol four_color_map_face_cycle_coordinate_body(DefinitionState *);
Symbol four_color_map_face_cycle_index_readback_body(DefinitionState *);
Symbol require_map_face_cycle_transport(DefinitionState *);
Symbol four_color_map_face_cycle_transport_anchor_body(DefinitionState *);
Symbol four_color_map_face_cycle_transport_point_body(DefinitionState *);
Symbol four_color_map_face_cycle_step_body(DefinitionState *);
/* Fixed semantic move expressions, shared by the definitions and their laws. */
Symbol four_color_map_quiz_move_value(DefinitionState *,unsigned,Symbol,Symbol);
Symbol four_color_map_quiz_kind(DefinitionState *,unsigned);
Symbol four_color_map_quiz_permutation_laws_body(DefinitionState *);
Symbol four_color_map_quiz_basic_transitions_body(DefinitionState *);
Symbol four_color_map_quiz_fan_inputs_body(DefinitionState *);
Symbol four_color_map_quiz_basic_faces_body(DefinitionState *);
Symbol four_color_map_quiz_face_period_5_body(DefinitionState *);
Symbol four_color_map_quiz_face_period_6_body(DefinitionState *);
Symbol four_color_map_quiz_face_period_7_body(DefinitionState *);
Symbol four_color_map_quiz_face_period_8_body(DefinitionState *);
Symbol four_color_map_quiz_fan_wrap_5_body(DefinitionState *);
Symbol four_color_map_quiz_fan_wrap_6_body(DefinitionState *);
Symbol four_color_map_quiz_fan_wrap_7_body(DefinitionState *);
Symbol four_color_map_quiz_fan_wrap_8_body(DefinitionState *);
Symbol four_color_map_quiz_right_fan_faces_body(DefinitionState *);
Symbol four_color_map_quiz_left_fan_faces_6_body(DefinitionState *);
Symbol four_color_map_quiz_left_fan_faces_7_body(DefinitionState *);
Symbol four_color_map_quiz_left_fan_faces_8_body(DefinitionState *);
Symbol four_color_map_quiz_root_edges_body(DefinitionState *);
Symbol four_color_map_quiz_inner_roots_5_body(DefinitionState *);
Symbol four_color_map_quiz_inner_roots_6_body(DefinitionState *);
Symbol four_color_map_quiz_inner_roots_7_body(DefinitionState *);
Symbol four_color_map_quiz_inner_roots_8_body(DefinitionState *);
Symbol four_color_map_quiz_corner_moves_body(DefinitionState *);
Symbol four_color_map_quiz_corner_cubic_body(DefinitionState *);
Symbol four_color_map_quiz_face_cubic_rotation_body(DefinitionState *);
Symbol require_map_quiz_corner(DefinitionState *); /* ((source,ring),(ambient,h)), (source start,ambient start) */
Symbol require_map_quiz_corner_result(DefinitionState *); /* same map data, (tag,(starts)) */
Symbol four_color_map_quiz_corner_extension_body(DefinitionState *);
Symbol four_color_map_quiz_root_seed_body(DefinitionState *);
#endif
