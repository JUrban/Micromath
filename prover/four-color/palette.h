#ifndef MICROMATH_FOUR_COLOR_PALETTE_PROOFS_H
#define MICROMATH_FOUR_COLOR_PALETTE_PROOFS_H
#include "definitions/definition.h"
Theorem four_color_relabel_digit(DefinitionState *,unsigned palette,unsigned color);
/* Colors x,y: xor(p(x),p(y)) = xor(p(0),p(xor(x,y))). */
Theorem four_color_palette_affine(DefinitionState *,unsigned palette);
/* Color x: inverse(p)(p(x)) = x. */
Theorem four_color_palette_inverse(DefinitionState *,unsigned palette);
/* Color x -> relabel_p(x) in fourColors. */
Theorem four_color_palette_range(DefinitionState *,unsigned palette);
/* permutationOn(fourColors, functionGraph(fourColors, b. relabel_p(b))). */
Theorem four_color_palette_valid(DefinitionState *,unsigned palette);
Theorem four_color_palette_tables(DefinitionState *,bool affine);
Theorem four_color_palette_valid_tables(DefinitionState *);
/* Equal-length color words related pointwise by p have p-related traces. */
Theorem four_color_palette_trace(DefinitionState *,unsigned palette);
Theorem four_color_palette_trace_tables(DefinitionState *);
/* X=(groups,index), Y=(bits,(word,(support,guard))). An accepted observation
 * row with rounded input bits identifies the word entry under the palette. */
Theorem four_color_observation_point(DefinitionState *,unsigned palette);
Theorem four_color_observation_points(DefinitionState *);
/* X=code, Y=(bits,(word,(support,guard))). The accepted word has the
 * inverse-paletted actual boundary trace; see the definition for its guard. */
Theorem four_color_observation_trace(DefinitionState *,unsigned palette);
Theorem four_color_observation_traces(DefinitionState *);
/* Native False = And(semanticGood, observation) for a nonempty boundary;
 * X is the split graph, Y=(bits,(extra guard,trace)). */
Theorem four_color_observation_exclusion(DefinitionState *,unsigned palette);
Theorem four_color_observation_exclusions(DefinitionState *);
#endif
