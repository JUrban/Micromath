#ifndef MICROMATH_FOUR_COLOR_DECODED_H
#define MICROMATH_FOUR_COLOR_DECODED_H
#include "definitions/definition.h"
/* Code=(interior edges,(boundary groups,interior vertices)); group=(vertex,
 * neighbor list), vertex=(low-bit path,high-bit path). All lists use toList.
 * Vertex labels are (False,interior descriptor) and (True,boundary descriptor).
 * The boundary cycle is implicit. No other boundary edges are encoded. */
Symbol require_diagram_code_ring(DefinitionState *);
Symbol require_diagram_code_graph(DefinitionState *);
Symbol require_diagram_decode(DefinitionState *); /* (graph,ring) */
/* Simple decoded graph, injective ring of length >=3. Includes endpoint
 * containment and forbids loops. Repeated interior list entries are harmless. */
Symbol require_diagram_code_valid(DefinitionState *);
/* X=vertex descriptor,Y=bit data; reads rounded bits to the ordinal 0..3. */
Symbol require_diagram_code_color(DefinitionState *);
Symbol require_diagram_code_boundary(DefinitionState *); /* X=code,Y=boundary bits */
Symbol require_diagram_code_coloring(DefinitionState *); /* Y=(inside,boundary) */
/* Total goodness: True for invalid code or a trace of the wrong shape;
 * otherwise semantic diagramGoodAtTrace. This keeps globally instantiated
 * Kempe rules meaningful even when their data are malformed. */
Symbol require_diagram_code_good(DefinitionState *);
/* X=(code,seeds),Y=trace. Seed Boolean polynomial OR semantic goodness. */
Symbol require_diagram_model_good(DefinitionState *);
/* Computational bad boundary: valid code, rounded boundary inputs, proper
 * boundary trace, and failure of semantic goodness. It is NOT yet an
 * embedding/occurrence of the code in a minimal planar counterexample. */
Symbol require_diagram_code_bad(DefinitionState *);
#endif
