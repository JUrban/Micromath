#include "internal.h"
#include "definitions/graphs.h"

static Symbol graph_edge_vertices(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_graph(s), pair = definition_symbol(s,"set.Upair");
  const DefinitionExpr *u = P0(R(Y)), *v = P1(R(Y));
  return E(IMP(AND(U(simple,R(X)),IN(A(pair,u,v),V1)),AND(IN(u,V0),IN(v,V0))));
}
JORDAN_LAW("graph-edge-vertices",
           "Both endpoints of a graph edge belong to its vertex set", graph_edge_vertices);

static Symbol graph_active_edge_subgraph(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_graph(s), big = definition_symbol(s,"set.Bigunion");
  const DefinitionExpr *support = U(big,R(Y));
  return E(IMP(AND(U(simple,R(X)),SUBSET(R(Y),V1)),
      AND(U(simple,PAIR(support,R(Y))),SUBSET(support,V0))));
}
JORDAN_LAW("graph-active-edge-subgraph",
           "Retained edges with their active vertices form a simple graph on a subset of the original vertices",
           graph_active_edge_subgraph);

static Symbol graph_component_self(DefinitionState *s) {
  Operations o = operations(s);
  Symbol component = require_graph_vertex_component(s);
  return E(IMP(IN(R(Y),V0),IN(R(Y),A(component,R(X),R(Y)))));
}
JORDAN_LAW("graph-component-self",
           "An original vertex belongs to its vertex component", graph_component_self);

static Symbol graph_component_least(DefinitionState *s) {
  Operations o = operations(s);
  Symbol closed = require_graph_closed_vertices(s), component = require_graph_vertex_component(s);
  const DefinitionExpr *root = P0(R(Y)), *set = P1(R(Y));
  const DefinitionExpr *eligible = AND(AND(SUBSET(set,V0),IN(root,set)),A(closed,V1,set));
  return E(IMP(eligible,SUBSET(A(component,R(X),root),set)));
}
JORDAN_LAW("graph-component-least",
           "A component is contained in every closed vertex subset containing its root", graph_component_least);

static Symbol graph_component_closed(DefinitionState *s) {
  Operations o = operations(s);
  Symbol closed = require_graph_closed_vertices(s), component = require_graph_vertex_component(s),
         simple = require_simple_graph(s);
  const DefinitionExpr *c = A(component,R(X),R(Y));
  return E(IMP(U(simple,R(X)),AND(SUBSET(c,V0),A(closed,V1,c))));
}
JORDAN_LAW("graph-component-closed",
           "Each vertex component is a closed subset of the graph vertices", graph_component_closed);

static Symbol graph_component_equal(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_graph(s), comp = require_graph_vertex_component(s);
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y)), *c = A(comp,R(X),a), *d = A(comp,R(X),b);
  return E(IMP(AND(U(simple,R(X)),AND(IN(a,V0),IN(b,c))),EQ(c,d)));
}
JORDAN_LAW("graph-component-equal",
           "A vertex reached in the component of a live root has the same vertex component",
           graph_component_equal);

/* The first entry and last entry both refer to the same listed word. */
static Symbol graph_word_in_component(DefinitionState *s) {
  Operations o = operations(s);
  Symbol word = require_graph_simple_vertex_word(s), at = require_graph_apply(s),
         image = require_function_image(s), component = require_graph_vertex_component(s);
  const DefinitionExpr *root = A(at,R(Y),ZERO);
  return E(IMP(A(word,R(X),R(Y)),SUBSET(U(image,R(Y)),A(component,R(X),root))));
}
JORDAN_LAW("graph-word-in-component",
           "A simple vertex word stays in the component of its first entry", graph_word_in_component);

static Symbol graph_component_path(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_graph(s), component = require_graph_vertex_component(s),
         word = require_graph_simple_vertex_word(s), ends = require_graph_vertex_word_ends(s);
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y));
  const DefinitionExpr *given = AND(U(simple,R(X)),AND(IN(a,V0),IN(b,A(component,R(X),a))));
  return E(IMP(given,EX(AND(A(word,L(R(X)),B),EQ(U(ends,B),PAIR(L(a),L(b)))))));
}
JORDAN_LAW("graph-component-path",
           "Each destination in a vertex component has a finite simple vertex word from its root", graph_component_path);
