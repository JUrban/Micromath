#ifndef MICROMATH_FOUR_COLOR_PRESENTATION_LOGIC_H
#define MICROMATH_FOUR_COLOR_PRESENTATION_LOGIC_H
#include "definitions/definition.h"
Symbol four_color_presentation_forced_reflexive_body(DefinitionState *);
Symbol four_color_presentation_forced_transitive_body(DefinitionState *);
Symbol four_color_presentation_success_pullback_body(DefinitionState *);
Symbol four_color_presentation_forced_from_success_body(DefinitionState *);
Symbol four_color_presentation_obligation_weaken_body(DefinitionState *);
Symbol require_presentation_cover(DefinitionState *);
Symbol four_color_presentation_plain_split_fit_body(DefinitionState *);
Symbol four_color_presentation_plain_split_cover_body(DefinitionState *);
Symbol four_color_presentation_plain_split_force_body(DefinitionState *);
Symbol four_color_presentation_cover_success_body(DefinitionState *);
Symbol four_color_presentation_cover_forced_right_body(DefinitionState *);
Symbol four_color_presentation_asymmetric_split_body(DefinitionState *);
Symbol four_color_presentation_kind_test(DefinitionState *,Symbol index,Symbol data,unsigned kind);
Symbol four_color_presentation_plain_step_body(DefinitionState *);
Symbol four_color_presentation_typed_step_body(DefinitionState *);
Symbol four_color_presentation_plain_step_equation_body(DefinitionState *);
Symbol four_color_presentation_typed_step_equation_body(DefinitionState *);
Symbol four_color_presentation_label_reuse_body(DefinitionState *);
Symbol four_color_presentation_local_rotation_body(DefinitionState *);
Symbol four_color_presentation_local_mirror_body(DefinitionState *);
Symbol four_color_presentation_closed_rotation_body(DefinitionState *);
Symbol four_color_presentation_closed_mirror_body(DefinitionState *);
Symbol four_color_presentation_hubcap_step_body(DefinitionState *);
Symbol four_color_presentation_match_step_body(DefinitionState *);
Symbol four_color_presentation_step_body(DefinitionState *);
Symbol four_color_presentation_step_equation_body(DefinitionState *);
Symbol four_color_presentation_subset_fit_body(DefinitionState *);
Symbol four_color_presentation_checked_mirror_fit_body(DefinitionState *);
Symbol four_color_presentation_valid_same_face_body(DefinitionState *);
Symbol four_color_presentation_valid_mirror_body(DefinitionState *);
Symbol four_color_presentation_checked_rotation_fit_body(DefinitionState *);
Symbol four_color_presentation_hypotheses_empty_body(DefinitionState *);
Symbol four_color_presentation_hypotheses_same_body(DefinitionState *);
Symbol four_color_presentation_hypotheses_cons_body(DefinitionState *);
Symbol four_color_presentation_fit_same_box_body(DefinitionState *);
Symbol four_color_presentation_forced_same_box_body(DefinitionState *);
Symbol four_color_presentation_semantic_root_body(DefinitionState *);
#endif
