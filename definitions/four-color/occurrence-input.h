#ifndef MICROMATH_FOUR_COLOR_OCCURRENCE_INPUT_H
#define MICROMATH_FOUR_COLOR_OCCURRENCE_INPUT_H
#include "definitions/definition.h"
/* X=encoding data, Y=vertex order. A semantic coloring witness, rather than
 * a compiled Boolean program. Arguments use the actual code/contracts. */
Symbol require_encoding_color_candidates(DefinitionState *);
/* X=encoding data: checked source + its structural and encoding conclusions. */
Symbol require_encoding_occurrence_premises(DefinitionState *);
/* X=encoding input. One actual decoded vertex name per source dart. */
Symbol require_encoding_map_face_names(DefinitionState *);
/* X=encoding data, Y=source dart coloring. Read the certified representative
 * of each named face to form a coloring on the decoded vertices. */
Symbol require_encoding_contract_graph_coloring(DefinitionState *);
/* Fixed mathematical transport: premises(X) imply that a minimal occurrence
 * (not configurationExcluded(p0(X))) supplies a candidate in any finite order Y. */
Symbol require_encoding_occurrence_transport(DefinitionState *);
Symbol four_color_encoding_occurrence_transport_body(DefinitionState *);
#endif
