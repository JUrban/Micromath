#ifndef MICROMATH_FOUR_COLOR_WITNESSES_H
#define MICROMATH_FOUR_COLOR_WITNESSES_H
#include "definitions/definition.h"
/* X=encoded graph,Y=trace: choose a Kempe-closed family containing Y and
 * avoiding every directly extendible trace. Meaningful when codeGood fails;
 * choice remains arbitrary otherwise, as usual. */
Symbol require_diagram_bad_family(DefinitionState *);
/* X=(encoded graph,trace), Y=direction. Choose the matching whose permitted
 * selections preserve membership in that family. */
Symbol require_diagram_bad_matching(DefinitionState *);
/* X=number of ports (totalized), Y=matching graph. Nested pairs encode
 * rows i=0..n-1, with columns j=i+1..n-1, ending each row and matrix at False.
 * Entry (i,j) is eq(graphApply(Y,i),j). No graph-specific definition. */
Symbol require_color_matching_matrix(DefinitionState *);
/* X=(model,trace), model=(code,seeds). Y is unused. */
Symbol require_diagram_matching_witness(DefinitionState *,unsigned direction);
#endif
