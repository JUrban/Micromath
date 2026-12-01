#ifndef MICROMATH_FOUR_COLOR_COLOR_CONSTRAINTS_H
#define MICROMATH_FOUR_COLOR_COLOR_CONSTRAINTS_H
#include "definitions/definition.h"
/* Colors are always read as toColor(graphApply(data,vertex)). Neither the
 * data's typing nor its domain is an implicit premise. */
Symbol require_graph_contract_coloring(DefinitionState *); /* X=(graph,contract edge SET), Y=data */
Symbol require_palette_seen_before(DefinitionState *); /* X=(order,index), Y=(data,color) */
Symbol require_palette_prefix(DefinitionState *); /* X=(order,index), Y=data */
Symbol require_palette_normal(DefinitionState *); /* X=order list, Y=data */
/* Present colors use their first index. Absent colors use length + color. */
Symbol require_palette_first_key(DefinitionState *); /* X=(order,data), Y=color */
Symbol require_palette_key_rank(DefinitionState *); /* X=(order,data), Y=color */
Symbol require_palette_first_permutation(DefinitionState *); /* X=(order,data) */
Symbol require_palette_order_coloring(DefinitionState *); /* X=(vertex SET,order), Y=data */
/* X=(code,(contract edge SET,order list)), Y=color data. This is semantic
 * graph coloring/boundary goodness, not an encoded SAT program. */
Symbol require_diagram_color_candidate(DefinitionState *);
#endif
