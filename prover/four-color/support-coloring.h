#ifndef MICROMATH_FOUR_COLOR_SUPPORT_COLORING_H
#define MICROMATH_FOUR_COLOR_SUPPORT_COLORING_H
#include "definitions/definition.h"
Theorem four_color_vertices_finite(DefinitionState *);
Theorem four_color_support_exists(DefinitionState *);
Theorem four_color_support_vertex(DefinitionState *);
Theorem four_color_support_function(DefinitionState *);
Theorem four_color_word_coloring_function(DefinitionState *);
Theorem four_color_word_coloring_boundary(DefinitionState *);
Theorem four_color_word_coloring_interior_value(DefinitionState *);
Theorem four_color_word_coloring_interior(DefinitionState *);
Theorem four_color_compatible_neighbor(DefinitionState *);
Theorem four_color_word_coloring_cross(DefinitionState *);
Theorem four_color_word_coloring_boundary_edges(DefinitionState *);
Theorem four_color_word_coloring_trace(DefinitionState *);
Theorem four_color_word_coloring(DefinitionState *);
Theorem four_color_word_extension(DefinitionState *);
Theorem four_color_seed_row_sound(DefinitionState *); /* native check = good && check; Y=(inside,trace) */
Theorem four_color_seed_sound(DefinitionState *); /* seedEvaluation(X,Y) = codeGood(p0(Y),p1(p1(Y))) && seedEvaluation(X,Y) */
Theorem four_color_model_semantic(DefinitionState *); /* modelGood(X,Y) = codeGood(p0(X),Y) */
Theorem four_color_empty_observation(DefinitionState *); /* Regression: unguarded empty observation is True. */
Theorem four_color_support_interior(DefinitionState *);
Theorem four_color_support_cross(DefinitionState *);
Theorem four_color_boundary_words(DefinitionState *);
Theorem four_color_supported_boundary_value(DefinitionState *);
Theorem four_color_support_boundary_edges(DefinitionState *);
Theorem four_color_supported_trace(DefinitionState *);
Theorem four_color_supported_coloring(DefinitionState *);
Theorem four_color_extension_exclusion(DefinitionState *);
Theorem four_color_boundary_agreement(DefinitionState *,const char *,Symbol);
#endif
