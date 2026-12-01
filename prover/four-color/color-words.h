#ifndef MICROMATH_FOUR_COLOR_WORD_PROOFS_H
#define MICROMATH_FOUR_COLOR_WORD_PROOFS_H
#include "definitions/definition.h"
/* A color word with a valid nonzero trace has unequal cyclic neighbors. */
Theorem four_color_word_trace_proper(DefinitionState *);
/* isColorWord(X) && Y in length(X) -> toColor(X[Y]) = X[Y]. */
Theorem four_color_word_value(DefinitionState *);
Theorem four_color_word_empty(DefinitionState *);
Theorem four_color_word_cons(DefinitionState *); /* isColorWord(Y) -> isColorWord(cons(toColor(X),Y)) */
Theorem four_color_weighted_word_empty(DefinitionState *);
Theorem four_color_weighted_word_cons(DefinitionState *);
Theorem four_color_weighted_word_refine(DefinitionState *); /* X=rows, Y=(word,(m,n)) */
Theorem four_color_trace_list(DefinitionState *);
Theorem four_color_trace_space_list(DefinitionState *); /* X in traceSpace(Y) -> isList(X) */
/* The same membership gives exact normalized length, nonzero support and
 * toTrace(X)=X. Supplies semantic data without reconstructing a trace. */
Theorem four_color_trace_space_shape(DefinitionState *,Symbol target);
Theorem four_color_trace_space_xor_zero(DefinitionState *,Symbol target);
/* Reindex membership at any count to the trace's own length. */
Theorem four_color_trace_space_self(DefinitionState *,Symbol trace,Symbol count,Theorem member);
Theorem four_color_word_space(DefinitionState *); /* isColorWord(X) -> X in colorWords(length(X)) */
/* isColorWord(X) && image(colorTrace(X)) subset nonzeroColors
 * -> colorTrace(X) in traceSpace(length(X)). */
Theorem four_color_trace_space_intro(DefinitionState *);
Theorem four_color_scan_witness(DefinitionState *);
Theorem four_color_scan_cyclic_witness(DefinitionState *);
Theorem four_color_compatibility_scalar(DefinitionState *);
Theorem four_color_compatibility_witness(DefinitionState *);
/* Observation runtime is (palette,(boundaryBits,guard)), followed by trace
 * (scalar) or (trace,support) (witness). Initial color is zero. */
Theorem four_color_observation_scalar(DefinitionState *);
Theorem four_color_observation_witness(DefinitionState *);
Theorem four_color_path_trace_shape(DefinitionState *); /* True = isList(path) && length(path)=length(X) */
Theorem four_color_path_trace_empty(DefinitionState *); /* pathTrace(0,X)=0 */
Theorem four_color_path_trace_cons(DefinitionState *); /* X=(head,tail), Y=terminal color */
Theorem four_color_path_trace_cyclic(DefinitionState *); /* isColorWord(X) -> pathTrace(X,headOr(X,0))=colorTrace(X) */
#endif
