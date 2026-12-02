#include "graphs.h"
#include "auxiliary.h"
#include "functions.h"
#include "lists.h"
#include "number-expressions.h"
#include "set-theory.h"

#define GET(fn,name,arity,body) \
Symbol fn(DefinitionState *s) { \
  static const DefinitionRecipe r={"definition.graph." name ".v1",name,arity,0,body,NULL}; \
  return definition_require(s,&r); \
}

/* X is an edge set and Y is a set of vertices. */
static Symbol graph_closed_vertices(DefinitionState *s) {
  Operations o = operations(s);
  Symbol edge = definition_symbol(s,"set.Upair");
  const DefinitionExpr *u = P0(B), *v = P1(B);
  return E(AI(AND(IN(A(edge,u,v),L(R(X))),IN(u,L(R(Y)))),IN(v,L(R(Y)))));
}
GET(require_graph_closed_vertices,"graphClosedVertices",2,graph_closed_vertices)

/* The least adjacency-closed subset of V containing the root. */
static Symbol graph_vertex_component(DefinitionState *s) {
  Operations o = operations(s);
  Symbol closed = require_graph_closed_vertices(s), select = require_select(s);
  const DefinitionExpr *v = V0, *e = V1, *a = R(Y);
  const DefinitionExpr *eligible = AND(AND(SUBSET(B,L(L(v))),IN(L(L(a)),B)),
                                       A(closed,L(L(e)),B));
  return E(SELECT(v,AI(eligible,IN(L(B),B))));
}
GET(require_graph_vertex_component,"graphVertexComponent",2,graph_vertex_component)

static Symbol graph_induced_edges(DefinitionState *s) {
  Operations o = operations(s);
  Symbol select = require_select(s);
  return E(SELECT(R(X),SUBSET(B,L(R(Y)))));
}
GET(require_graph_induced_edges,"graphInducedEdges",2,graph_induced_edges)

static Symbol graph_connected(DefinitionState *s) {
  Operations o = operations(s);
  Symbol component = require_graph_vertex_component(s);
  const DefinitionExpr *u = P0(B), *v = P1(B), *vertices = L(V0);
  return E(AI(AND(IN(u,vertices),IN(v,vertices)),IN(v,A(component,L(R(X)),u))));
}
GET(require_graph_connected,"graphConnected",1,graph_connected)

static Symbol graph_two_connected(DefinitionState *s) {
  Operations o = operations(s);
  Symbol connected = require_graph_connected(s), induced = require_graph_induced_edges(s),
         single = definition_symbol(s,"set.Singleton"), select = require_select(s);
  const DefinitionExpr *u = P0(B), *v = P0(P1(B)), *w = P1(P1(B));
  const DefinitionExpr *three = EA(AND(IN(u,L(V0)),AND(IN(v,L(V0)),IN(w,L(V0)))),
      AND(NOT(EQ(u,v)),AND(NOT(EQ(u,w)),NOT(EQ(v,w)))));
  const DefinitionExpr *kept = SELECT(L(V0),NOT(IN(B,L(U(single,B)))));
  const DefinitionExpr *deleted = PAIR(kept,A(induced,L(V1),kept));
  return E(AND(three,AND(U(connected,R(X)),AI(IN(B,L(V0)),U(connected,deleted)))));
}
GET(require_graph_two_connected,"graphTwoConnected",1,graph_two_connected)

/* A simple vertex path as a nonempty list. A singleton has zero edges. */
static Symbol graph_simple_vertex_word(DefinitionState *s) {
  Operations o = operations(s);
  Symbol list = require_is_list(s), inject = require_injective_function(s),
         len = require_list_length(s), path = require_list_path(s), image = require_function_image(s),
         edge = definition_symbol(s,"set.Upair");
  const DefinitionExpr *word = R(Y), *relation = IN(A(edge,P0(B),P1(B)),L(V1));
  return E(AND(U(list,word),AND(NOT(EQ(U(len,word),ZERO)),AND(U(inject,word),
      AND(SUBSET(U(image,word),V0),A(path,word,relation))))));
}
GET(require_graph_simple_vertex_word,"graphSimpleVertexWord",2,graph_simple_vertex_word)

static Symbol graph_vertex_word_ends(DefinitionState *s) {
  Operations o = operations(s);
  Symbol apply = require_graph_apply(s), last = require_list_last_or(s);
  return E(PAIR(A(apply,R(X),ZERO),A(last,R(X),ZERO)));
}
GET(require_graph_vertex_word_ends,"graphVertexWordEnds",1,graph_vertex_word_ends)
