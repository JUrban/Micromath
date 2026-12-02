#include "internal.h"
#include "drawn-faces.h"
#include "drawn-paths.h"
#include "definitions/graphs.h"
#include "definitions/lists.h"

/* Convert from a nonempty vertex-list length to the last edge index. */
static Symbol drawn_word_path(DefinitionState *s) {
  Operations o = operations(s);
  Symbol length = require_list_length(s), previous = definition_symbol(s,"set.Bigunion");
  return E(PAIR(U(previous,U(previous,U(length,R(X)))),R(X)));
}
GET(require_drawn_word_path,"drawnWordPath",1,drawn_word_path)

/* X=graph, Y=vertex list. */
static Symbol graph_word_drawn_path(DefinitionState *s) {
  Operations o = operations(s);
  Symbol word = require_graph_simple_vertex_word(s), path = require_drawn_vertex_path(s),
         at = require_graph_apply(s), previous = definition_symbol(s,"set.Bigunion"), len = require_list_length(s),
         next = require_natural_successor(s), last = require_list_last_or(s), pack = require_drawn_word_path(s);
  const DefinitionExpr *first = A(at,R(Y),ZERO), *end = A(last,R(Y),ZERO), *p = U(pack,R(Y));
  const DefinitionExpr *given = AND(A(word,R(X),R(Y)),NOT(EQ(first,end)));
  const DefinitionExpr *index = EQ(U(next,P0(p)),U(previous,U(len,R(Y))));
  return E(IMP(given,AND(A(path,R(X),p),AND(index,EQ(A(at,P1(p),U(next,P0(p))),end)))));
}
JORDAN_LAW("graph-word-drawn-path",
           "A simple vertex word with distinct endpoints converts to the ordered path on original darts",
           graph_word_drawn_path);

/* X=(graph,retained edges), Y=vertex list. */
static Symbol graph_word_drawn_ear(DefinitionState *s) {
  Operations o = operations(s);
  Symbol word = require_graph_simple_vertex_word(s), at = require_graph_apply(s),
         last = require_list_last_or(s), path = require_list_path(s), image = require_function_image(s),
         big = definition_symbol(s,"set.Bigunion"), edge = definition_symbol(s,"set.Upair"),
         inter = require_intersection(s), ear = require_drawn_ear(s), pack = require_drawn_word_path(s);
  const DefinitionExpr *kept = V1, *active = U(big,kept);
  const DefinitionExpr *u = A(at,R(Y),ZERO), *v = A(last,R(Y),ZERO);
  const DefinitionExpr *newEdges = A(path,R(Y),NOT(IN(A(edge,P0(B),P1(B)),L(kept))));
  const DefinitionExpr *meeting = EQ(A(inter,U(image,R(Y)),active),A(edge,u,v));
  const DefinitionExpr *given = AND(A(word,V0,R(Y)),AND(IN(u,active),AND(IN(v,active),
      AND(NOT(EQ(u,v)),AND(meeting,newEdges)))));
  return E(IMP(given,A(ear,R(X),U(pack,R(Y)))));
}
JORDAN_LAW("graph-word-drawn-ear",
           "A simple external ear word gives the original-drawing ear contract",
           graph_word_drawn_ear);

/* X=graph, Y=nonempty proper retained edge set. */
static Symbol drawn_ear_exists(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_graph(s), two = require_graph_two_connected(s), ear = require_drawn_ear(s);
  const DefinitionExpr *retained = AND(SUBSET(R(Y),V1),AND(NOT(EQ(R(Y),ZERO)),NOT(EQ(R(Y),V1))));
  const DefinitionExpr *record = PAIR(R(X),R(Y));
  return E(IMP(AND(U(simple,R(X)),AND(U(two,R(X)),retained)),EX(A(ear,L(record),B))));
}
JORDAN_LAW("drawn-ear-exists",
           "A proper nonempty retained edge set in an original two-connected graph admits a drawn ear",
           drawn_ear_exists);
