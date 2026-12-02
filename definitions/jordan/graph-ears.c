#include "internal.h"
#include "definitions/graphs.h"
#include "definitions/lists.h"

static Symbol graph_connected_crossing_edge(DefinitionState *s) {
  Operations o = operations(s);
  Symbol connected = require_graph_connected(s),
         edge = definition_symbol(s,"set.Upair");
  const DefinitionExpr *set = P0(R(Y)), *marks = P1(R(Y)), *a = P0(marks), *b = P1(marks);
  const DefinitionExpr *u = P0(B), *v = P1(B);
  const DefinitionExpr *given = AND(U(connected,R(X)),
      AND(SUBSET(set,V0),AND(IN(a,set),AND(IN(b,V0),NOT(IN(b,set))))));
  const DefinitionExpr *cross = AND(IN(A(edge,u,v),L(V1)),AND(IN(u,L(set)),NOT(IN(v,L(set)))));
  return E(IMP(given,EX(cross)));
}
JORDAN_LAW("graph-connected-crossing-edge",
           "A proper separation of the vertices of a connected graph has a crossing edge",
           graph_connected_crossing_edge);

static Symbol graph_induced_simple(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_graph(s), induced = require_graph_induced_edges(s);
  return E(IMP(U(simple,R(X)),U(simple,PAIR(R(Y),A(induced,V1,R(Y))))));
}
JORDAN_LAW("graph-induced-simple",
           "An induced graph inherits simplicity from the original graph",
           graph_induced_simple);

/* X=(graph,word), Y=target vertex set. The witness is a prefix. */
static Symbol graph_word_first_contact(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_graph_simple_vertex_word(s), at = require_graph_apply(s),
         last = require_list_last_or(s), order = require_list_prefix_of(s),
         len = require_list_length(s), previous = definition_symbol(s,"set.Bigunion");
  const DefinitionExpr *graph = V0, *word = V1, *set = R(Y);
  const DefinitionExpr *u = A(at,word,ZERO), *v = A(last,word,ZERO);
  const DefinitionExpr *given = AND(A(simple,graph,word),AND(NOT(IN(u,set)),IN(v,set)));
  const DefinitionExpr *before = AI(IN(B,L(U(previous,U(len,B)))),NOT(IN(A(at,L(B),B),L(L(set)))));
  return E(IMP(given,EX(AND(A(simple,L(graph),B),AND(A(order,B,L(word)),
      AND(EQ(A(at,B,ZERO),L(u)),AND(IN(A(last,B,ZERO),L(set)),before)))))));
}
JORDAN_LAW("graph-word-first-contact",
           "Truncation at the first contact preserves a simple vertex word and omits the target at every earlier index",
           graph_word_first_contact);

static Symbol graph_external_ear_word(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_graph(s), two = require_graph_two_connected(s),
         word = require_graph_simple_vertex_word(s), at = require_graph_apply(s),
         last = require_list_last_or(s), path = require_list_path(s), image = require_function_image(s),
         big = definition_symbol(s,"set.Bigunion"), edge = definition_symbol(s,"set.Upair"),
         inter = require_intersection(s);
  const DefinitionExpr *kept = R(Y), *active = U(big,kept);
  const DefinitionExpr *u = A(at,B,ZERO), *v = A(last,B,ZERO);
  const DefinitionExpr *distinct = NOT(EQ(u,v));
  const DefinitionExpr *retained = AND(SUBSET(kept,V1),AND(NOT(EQ(kept,ZERO)),NOT(EQ(kept,V1))));
  const DefinitionExpr *newEdges = A(path,B,NOT(IN(A(edge,P0(B),P1(B)),L(L(kept)))));
  const DefinitionExpr *meet = EQ(A(inter,U(image,B),L(active)),A(edge,u,v));
  return E(IMP(AND(U(simple,R(X)),AND(U(two,R(X)),retained)),
      EX(AND(A(word,L(R(X)),B),AND(IN(u,L(active)),AND(IN(v,L(active)),AND(distinct,AND(meet,newEdges))))))));
}
JORDAN_LAW("graph-external-ear-word",
           "Every proper nonempty retained edge set in a two-connected graph admits a simple external ear",
           graph_external_ear_word);
