#ifndef MICROMATH_FOUR_COLOR_BOUNDARY_INPUT_H
#define MICROMATH_FOUR_COLOR_BOUNDARY_INPUT_H
#include "definitions/definition.h"
/* X=(low path,high path), Y=(color function,boundary bit tuple). */
Symbol require_boundary_color_row(DefinitionState*);
/* X=boundary groups list, Y as above. Every group's descriptor reads the
 * two rounded color observations of its actual tagged vertex name. */
Symbol require_boundary_color_check(DefinitionState*);
/* X=code, Y=color function. The semantic (unencoded) bad-boundary condition. */
Symbol require_semantic_boundary_bad(DefinitionState*);
/* Fixed implication from the checked descriptor agreement to the equality
 * of diagramCodeBad and semanticBoundaryBad. X=code, Y=(function,bit tuple). */
Symbol require_boundary_color_transport(DefinitionState*);
#endif
