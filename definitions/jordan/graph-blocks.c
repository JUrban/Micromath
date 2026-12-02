#include "internal.h"
#include "definitions/graphs.h"

/* Y=(overlap,(left interior,(left mark,right mark))). */
static Symbol graph_closed_side_edge_partition(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_graph(s), induced = require_graph_induced_edges(s),
         closed = require_graph_closed_vertices(s), big = definition_symbol(s,"set.Bigunion"),
         join = definition_symbol(s,"set.Union2"), disjoint = definition_symbol(s,"set.Disjoint"), select = require_select(s);
  const DefinitionExpr *v = V0, *e = V1, *t = P0(R(Y)), *side = P0(P1(R(Y))),
                       *a = P0(P1(P1(R(Y)))), *b = P1(P1(P1(R(Y))));
  const DefinitionExpr *remaining = SELECT(v,NOT(IN(B,L(t)))), *outside = SELECT(remaining,NOT(IN(B,L(side))));
  const DefinitionExpr *u = A(join,side,t), *w = SELECT(v,NOT(IN(B,L(side))));
  const DefinitionExpr *p = A(induced,e,u), *q = A(induced,e,w);
  const DefinitionExpr *small = AI(AND(IN(P0(B),L(t)),IN(P1(B),L(t))),EQ(P0(B),P1(B)));
  const DefinitionExpr *separated = AND(A(closed,A(induced,e,remaining),side),AND(IN(a,side),IN(b,outside)));
  const DefinitionExpr *given = AND(U(simple,R(X)),AND(EQ(v,U(big,e)),AND(small,AND(SUBSET(side,remaining),separated))));
  const DefinitionExpr *partition = AND(EQ(A(join,p,q),e),A(disjoint,p,q));
  const DefinitionExpr *nonempty = AND(NOT(EQ(p,ZERO)),NOT(EQ(q,ZERO)));
  const DefinitionExpr *included = AND(SUBSET(U(big,p),u),SUBSET(U(big,q),w));
  const DefinitionExpr *covers = AND(SUBSET(side,U(big,p)),SUBSET(outside,U(big,q)));
  return E(IMP(given,AND(partition,AND(nonempty,AND(included,covers)))));
}
JORDAN_LAW("graph-closed-side-edge-partition",
           "A closed side outside an at-most-singleton overlap splits the original edges into two nonempty induced blocks",
           graph_closed_side_edge_partition);

static Symbol graph_disconnected_edge_parts(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_graph(s), connected = require_graph_connected(s),
         big = definition_symbol(s,"set.Bigunion"), join = definition_symbol(s,"set.Union2"),
         disjoint = definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *v = V0, *e = V1, *p = P0(B), *q = P1(B);
  const DefinitionExpr *given = AND(U(simple,R(X)),AND(EQ(v,U(big,e)),NOT(U(connected,R(X)))));
  const DefinitionExpr *parts = AND(EQ(A(join,p,q),L(e)),AND(A(disjoint,p,q),
      AND(AND(NOT(EQ(p,ZERO)),NOT(EQ(q,ZERO))),A(disjoint,U(big,p),U(big,q)))));
  return E(IMP(given,EX(parts)));
}
JORDAN_LAW("graph-disconnected-edge-parts",
           "A disconnected graph on its active vertices splits into two nonempty edge blocks with disjoint supports",
           graph_disconnected_edge_parts);

static Symbol graph_cut_edge_parts(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_graph(s), connected = require_graph_connected(s),
         big = definition_symbol(s,"set.Bigunion"), join = definition_symbol(s,"set.Union2"),
         disjoint = definition_symbol(s,"set.Disjoint"), meet = require_intersection(s),
         singleton = definition_symbol(s,"set.Singleton"), induced = require_graph_induced_edges(s),
         select = require_select(s);
  const DefinitionExpr *v = V0, *e = V1, *cut = R(Y), *mark = U(singleton,cut);
  const DefinitionExpr *w = SELECT(v,NOT(IN(B,L(mark)))), *deleted = PAIR(w,A(induced,e,w));
  const DefinitionExpr *split = AND(U(connected,R(X)),AND(IN(cut,v),NOT(U(connected,deleted))));
  const DefinitionExpr *given = AND(U(simple,R(X)),AND(EQ(v,U(big,e)),split));
  const DefinitionExpr *p = P0(B), *q = P1(B), *u = U(big,p), *z = U(big,q);
  const DefinitionExpr *partition = AND(EQ(A(join,p,q),L(e)),A(disjoint,p,q));
  const DefinitionExpr *nonempty = AND(NOT(EQ(p,ZERO)),NOT(EQ(q,ZERO)));
  const DefinitionExpr *blocks = AND(U(connected,PAIR(u,p)),U(connected,PAIR(z,q)));
  const DefinitionExpr *overlap = AND(EQ(A(meet,u,z),L(mark)),AND(IN(L(cut),u),IN(L(cut),z)));
  return E(IMP(given,EX(AND(partition,AND(nonempty,AND(overlap,blocks))))));
}
JORDAN_LAW("graph-cut-edge-parts",
           "A cut vertex splits a connected graph on its active vertices into two connected edge blocks meeting only there",
           graph_cut_edge_parts);

static Symbol graph_connected_edge_case(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_graph(s), connected = require_graph_connected(s),
         two = require_graph_two_connected(s), induced = require_graph_induced_edges(s),
         singleton = definition_symbol(s,"set.Singleton"), select = require_select(s);
  const DefinitionExpr *v = V0, *e = V1, *w = SELECT(L(v),NOT(IN(B,L(U(singleton,B)))));
  const DefinitionExpr *one = EX(EQ(L(e),U(singleton,B)));
  const DefinitionExpr *cut = EA(IN(B,L(v)),NOT(U(connected,PAIR(w,A(induced,L(e),w)))));
  return E(IMP(AND(U(simple,R(X)),AND(U(connected,R(X)),NOT(EQ(e,ZERO)))),
      OR(U(two,R(X)),OR(one,cut))));
}
JORDAN_LAW("graph-connected-edge-case",
           "A connected simple graph with an edge is two-connected, consists of one edge, or has a cut vertex",
           graph_connected_edge_case);
