#ifndef MICROMATH_FOUR_COLOR_INTERPRETER_LAWS_H
#define MICROMATH_FOUR_COLOR_INTERPRETER_LAWS_H
#include "definitions/definition.h"
typedef enum {
  FC_INTERPRETER_PATH, FC_INTERPRETER_CHECK, FC_INTERPRETER_NEIGHBOR,
  FC_INTERPRETER_COLLISION, FC_INTERPRETER_SEED, FC_INTERPRETER_SCAN,
  FC_INTERPRETER_COMPATIBILITY, FC_INTERPRETER_OBSERVATION
} FourColorInterpreter;
/* Ordinary equation op(False,Y)=value. Parameter is a color for neighbors
 * and compatibility; for observers it is (packed palette << 2) | color. */
Theorem four_color_interpreter_empty(DefinitionState *,FourColorInterpreter,unsigned);
/* check/neighbor/collision/seed fold on cons(X,False) is its row at X. */
Theorem four_color_interpreter_singleton(DefinitionState *,FourColorInterpreter,unsigned);
Theorem four_color_model_definition(DefinitionState *);
Theorem four_color_interpreter_bases(DefinitionState *,unsigned group);
Theorem four_color_interpreter_singletons(DefinitionState *);
Theorem four_color_interpreter_cons(DefinitionState *,FourColorInterpreter,unsigned);
Theorem four_color_interpreter_conses(DefinitionState *);
Theorem four_color_path_cons(DefinitionState *);
Theorem four_color_path_native(DefinitionState *,unsigned kind);
Theorem four_color_interpreter_concat(DefinitionState *,FourColorInterpreter,unsigned);
Theorem four_color_interpreter_concats(DefinitionState *);
Theorem four_color_weighted_cons(DefinitionState *);
Theorem four_color_weighted_trace(DefinitionState *);
Theorem four_color_deterministic_step(DefinitionState *);
Theorem four_color_deterministic_run(DefinitionState *);
Theorem four_color_deterministic_scan(DefinitionState *);
Theorem four_color_color_scan_empty(DefinitionState *);
Theorem four_color_color_scan_cons(DefinitionState *);
Theorem four_color_weighted_step_scale(DefinitionState *);
Theorem four_color_weighted_scale(DefinitionState *);
Theorem four_color_weighted_scan_scale(DefinitionState *);
Theorem four_color_weighted_scan_cons(DefinitionState *);
Theorem four_color_trace_selectors(DefinitionState *);
Theorem four_color_weighted_bases(DefinitionState *);
Theorem four_color_weighted_basis_recurrence(DefinitionState *,unsigned);
Theorem four_color_weighted_recurrences(DefinitionState *);
Theorem four_color_interpreter_compatibility_cons(DefinitionState *,unsigned);
Theorem four_color_compatibility_conses(DefinitionState *);
/* kind=0 compatibility, kind=1 observation. Shape: list and unchanged length.
 * Value: X=(groups,index), Y=runtime data, guarded by index membership. */
Theorem four_color_weights_shape(DefinitionState *,unsigned kind);
Theorem four_color_weights_value(DefinitionState *,unsigned kind);
/* Fixed palette row, X=(groups,index), Y=(bits,guard): entries are exactly
 * guard && colorTest(p[c], descriptor_at_index, bits). */
Theorem four_color_observation_palette_value(DefinitionState *,unsigned palette);
/* toColor(Y)=digit(c) -> colorWeight(X,Y)=coordinate_c(X). */
Theorem four_color_weight_select(DefinitionState *,unsigned color);
Theorem four_color_observation_cons(DefinitionState *,unsigned,unsigned);
Theorem four_color_observation_conses(DefinitionState *);
/* X=(head,tail), Y=(palette,(bits,(guard,trace))). Zero-initialized
 * observation on cons(head,tail) = guard && that observation. */
Theorem four_color_observation_guard(DefinitionState *);
/* Same nonempty-boundary carrier: scan = (length(trace)!=0) && scan. */
Theorem four_color_observation_nonempty(DefinitionState *);
Theorem four_color_fold_support(DefinitionState *,FourColorInterpreter,unsigned);
Theorem four_color_vanishing_folds(DefinitionState *);
Theorem four_color_interior_support(DefinitionState *);
#endif
