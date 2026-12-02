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
Symbol require_graph_closed_vertices(DefinitionState *); /* X=edge set, Y=vertex set */
Symbol require_graph_vertex_component(DefinitionState *); /* X=graph, Y=root */
Symbol require_graph_induced_edges(DefinitionState *); /* X=edge set, Y=vertex set */
Symbol require_graph_connected(DefinitionState *);
Symbol require_graph_two_connected(DefinitionState *);
Symbol require_graph_simple_vertex_word(DefinitionState *); /* X=graph, Y=nonempty vertex list */
Symbol require_graph_vertex_word_ends(DefinitionState *);
Symbol require_four_colors(DefinitionState *); /* ordinal 4 = {0,1,2,3} */
Symbol require_four_coloring(DefinitionState *); /* X=(V,E), Y=color function */
Symbol require_graph_coloring(DefinitionState *); /* X=(V,E), Y=(palette,color function) */
Symbol require_chromatic_number(DefinitionState *); /* least ordinal palette, when one exists */
#endif
