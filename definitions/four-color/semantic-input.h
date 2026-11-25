#ifndef MICROMATH_FOUR_COLOR_SEMANTIC_INPUT_H
#define MICROMATH_FOUR_COLOR_SEMANTIC_INPUT_H
#include "definitions/definition.h"
/* X is encoding data (see encoding.h), Y is a pair of source vertex indices. */
Symbol require_encoding_edge_query(DefinitionState *);
Symbol require_encoding_contract_query(DefinitionState *);
/* X=(encoding data,(u,v)), Y=color function. Fixed mathematical interface:
 * structural check + encoding conclusion + successful edge query imply the
 * color equality test under graphContractColoring. No instance is asserted. */
Symbol require_encoding_color_edge_rule(DefinitionState *);
/* X=(order,(lo,hi)), Y=(color function,color). Existential color observation
 * in the half-open natural interval [lo,hi), using total structural lookup. */
Symbol require_palette_interval(DefinitionState *);
Symbol require_palette_interval_step(DefinitionState *); /* defining recurrence RHS */
/* X=(order,index), Y=color function: a valid palette-normal prefix supplies
 * its three clauses, expressed using paletteInterval and structural lookup. */
Symbol require_palette_interval_rule(DefinitionState *);
#endif
