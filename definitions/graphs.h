#ifndef MICROMATH_GRAPH_DEFINITIONS_H
#define MICROMATH_GRAPH_DEFINITIONS_H
#include "definition.h"
/* A graph is (V,E), with E a set of unordered two-element subsets of V.
 * These definitions need only the finitary fragment. No planar embedding is
 * implicit, and vertices need not be numbers or points of the plane. */
Symbol require_graph_edge_on(DefinitionState *); /* X={u,v}, Y=V, u != v */
/* Relabel vertex and edge sets by graphApply(Y,_). Injectivity/validity
 * are theorem hypotheses, not silently asserted by this definition. */
Symbol require_graph_relabel(DefinitionState *);
Symbol require_simple_graph(DefinitionState *);
Symbol require_finite_graph(DefinitionState *);
Symbol require_four_colors(DefinitionState *); /* ordinal 4 = {0,1,2,3} */
Symbol require_four_coloring(DefinitionState *); /* X=(V,E), Y=color function */
#endif
