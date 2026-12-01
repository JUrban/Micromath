#ifndef MICROMATH_FOUR_COLOR_QUIZ_SUPPORT_H
#define MICROMATH_FOUR_COLOR_QUIZ_SUPPORT_H
#include "definitions/definition.h"
Symbol four_color_quiz_checked_match_rows_body(DefinitionState *);
Symbol four_color_quiz_checked_source_local_body(DefinitionState *);
Symbol four_color_quiz_checked_source_rows_body(DefinitionState *);
Symbol four_color_quiz_checked_same_location_body(DefinitionState *);
Symbol require_quiz_match_test_location(DefinitionState *); /* match data, row index */
Symbol require_map_quiz_visit_target(DefinitionState *); /* (map,anchor), (match data,row index) */
Symbol four_color_quiz_checked_map_visit_body(DefinitionState *);
Symbol four_color_quiz_checked_map_start_body(DefinitionState *);
Symbol four_color_quiz_checked_map_visit_motion_body(DefinitionState *);
Symbol require_quiz_source_face_head(DefinitionState *); /* structural row data, dart */
Symbol four_color_structure_quiz_face_view_body(DefinitionState *);
Symbol four_color_structure_quiz_rotations_body(DefinitionState *);
Symbol four_color_structure_quiz_face_count_body(DefinitionState *);
Symbol four_color_structure_quiz_parent_count_body(DefinitionState *);
Symbol require_quiz_source_face_rows(DefinitionState *); /* quiz, head dart */
Symbol require_quiz_source_face_index(DefinitionState *); /* quiz, source face head */
Symbol four_color_quiz_checked_face_cardinality_body(DefinitionState *);
Symbol four_color_quiz_checked_face_index_body(DefinitionState *);
Symbol require_map_quiz_source_visit(DefinitionState *); /* map, (tag,start dart) */
Symbol four_color_quiz_checked_source_visit_body(DefinitionState *);
Symbol four_color_quiz_checked_source_start_body(DefinitionState *);
Symbol four_color_quiz_checked_face_assignment_body(DefinitionState *);
Symbol four_color_quiz_checked_row_index_body(DefinitionState *);
Symbol require_quiz_occurrence_premise(DefinitionState *); /* (ambient,anchor), match */
Symbol require_quiz_face_transport_data(DefinitionState *); /* (ambient,anchor), (match,row) */
Symbol require_quiz_occurrence_value(DefinitionState *); /* (ambient,anchor), (match,dart) */
Symbol require_quiz_occurrence_map(DefinitionState *); /* (ambient,anchor), match */
Symbol require_quiz_occurrence_environment(DefinitionState *); /* occurrence maps, ring and graph */
Symbol require_quiz_occurrence_start(DefinitionState *); /* pair of actual starts, (ambient,anchor), (match,row) */
Symbol require_quiz_occurrence_corner(DefinitionState *);
Symbol four_color_quiz_occurrence_row_attachment_body(DefinitionState *);
Symbol require_quiz_source_corner_faces(DefinitionState *); /* source quiz, row */
Symbol require_quiz_source_root_faces(DefinitionState *); /* two source root visit faces */
Symbol four_color_quiz_occurrence_child_attachment_body(DefinitionState *);
Symbol four_color_quiz_occurrence_left_root_child_body(DefinitionState *);
Symbol four_color_quiz_occurrence_right_root_child_body(DefinitionState *);
Symbol four_color_quiz_occurrence_forest_body(DefinitionState *);
Symbol four_color_quiz_occurrence_central_cover_body(DefinitionState *);
Symbol require_quiz_source_face_suffix(DefinitionState *); /* quiz, removed prefix */
Symbol four_color_quiz_source_suffix_end_body(DefinitionState *);
Symbol four_color_quiz_source_suffix_step_body(DefinitionState *);
Symbol four_color_quiz_source_suffix_entry_body(DefinitionState *);
Symbol four_color_quiz_source_suffix_monotone_body(DefinitionState *);
Symbol four_color_quiz_occurrence_supported_corners_body(DefinitionState *);
Symbol four_color_quiz_occurrence_suffix_kernel_body(DefinitionState *);
Symbol four_color_quiz_occurrence_connected_body(DefinitionState *);
Symbol four_color_quiz_match_occurrence_body(DefinitionState *);
Symbol four_color_quiz_source_check_factors_body(DefinitionState *);
Symbol four_color_quiz_occurrence_point_body(DefinitionState *);
Symbol four_color_quiz_occurrence_face_morphism_body(DefinitionState *);
Symbol four_color_quiz_occurrence_visit_image_body(DefinitionState *);
Symbol four_color_quiz_occurrence_roots_body(DefinitionState *);
Symbol four_color_quiz_checked_row_parent_body(DefinitionState *);
Symbol four_color_quiz_occurrence_child_left_body(DefinitionState *);
Symbol four_color_quiz_occurrence_child_right_body(DefinitionState *);
#endif
