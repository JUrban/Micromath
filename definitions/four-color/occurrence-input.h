#ifndef MICROMATH_FOUR_COLOR_OCCURRENCE_INPUT_H
#define MICROMATH_FOUR_COLOR_OCCURRENCE_INPUT_H
#include "definitions/definition.h"
/* X=encoding data, Y=vertex order. A semantic coloring witness, rather than
 * a compiled Boolean program. Arguments use the actual code/contracts. */
Symbol require_encoding_color_candidates(DefinitionState *);
/* X=encoding data: checked source + its structural and encoding conclusions. */
Symbol require_encoding_occurrence_premises(DefinitionState *);
/* Fixed mathematical transport: premises(X) imply that a minimal occurrence
 * (not configurationExcluded(p0(X))) supplies a candidate in any finite order Y.
 * This is a definition only; its theorem remains an isolated experiment axiom. */
Symbol require_encoding_occurrence_transport(DefinitionState *);
#endif
