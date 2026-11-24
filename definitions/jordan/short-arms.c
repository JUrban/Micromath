#include "internal.h"
#include "edge-sets.h"

/* No graph validity is required: the one-step trace includes its initial
 * singleton even for arbitrary endpoint values. */
static Symbol one_step_walk_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol trace=require_walk_trace(s),start=require_walk_start(s),end=require_walk_end(s),axis=require_axis_trace(s),join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
  return E(IMP(EQ(WC(R(X)),ONE),EQ(U(trace,R(X)),A(join,U(single,U(start,R(X))),A(axis,U(start,R(X)),U(end,R(X)))))));
}
JORDAN_LAW("one-step-walk-trace","A one-step trace is its initial singleton union its endpoint segment",one_step_walk_trace);

static Symbol nonempty_pair(DefinitionState *s,bool polygonResult) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),start=require_walk_start(s),end=require_walk_end(s),trace=require_walk_trace(s),inter=require_intersection(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *a=V0,*b=V1,*n=WC(a),*m=WC(b),*body=A(edge,B,L(R(Y)));
  const DefinitionExpr *given=AND(AND(U(simple,a),U(simple,b)),AND(AND(A(edges,a,body),A(edges,b,body)),AND(AND(EQ(U(end,a),U(start,b)),EQ(U(end,b),U(start,a))),AND(SUBSET(A(inter,U(trace,a),U(trace,b)),A(upair,U(start,a),U(end,a))),AND(NOT(EQ(n,ZERO)),NOT(EQ(m,ZERO)))))));
  if(!polygonResult)return E(IMP(given,OR(IN(ONE,n),IN(ONE,m))));
  Symbol poly=require_grid_polygon(s),boundary=require_polygon_trace(s),pe=require_polygon_edge_set(s),we=require_walk_edge_set(s),join=definition_symbol(s,"set.Union2");
  return E(IMP(given,EX(AND(A(poly,B,L(R(Y))),AND(EQ(U(boundary,B),L(A(join,U(trace,a),U(trace,b)))),EQ(U(pe,B),L(A(join,U(we,a),U(we,b)))))))));
}
static Symbol nonempty_grid_arms_length(DefinitionState *s){return nonempty_pair(s,false);}
static Symbol nonempty_grid_arms_polygon(DefinitionState *s){return nonempty_pair(s,true);}
JORDAN_LAW("nonempty-grid-arms-length","Endpoint-disjoint nonempty grid arms cannot both be single edges",nonempty_grid_arms_length);
JORDAN_LAW("nonempty-grid-arms-polygon","Two nonempty simple grid arms give a polygon with exact union trace and edges",nonempty_grid_arms_polygon);

/* Excluding the closing edge rules out a one-edge backtrack. */
static Symbol simple_grid_closing_polygon(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),start=require_walk_start(s),end=require_walk_end(s),axis=require_axis_trace(s),we=require_walk_edge_set(s),poly=require_grid_polygon(s);
  const DefinitionExpr *a=U(start,R(X)),*b=U(end,R(X));
  return E(IMP(AND(U(simple,R(X)),AND(A(edges,R(X),A(edge,B,L(R(Y)))),AND(A(edge,PAIR(b,a),R(Y)),NOT(IN(A(axis,b,a),U(we,R(X))))))),A(poly,R(X),R(Y))));
}
JORDAN_LAW("simple-grid-closing-polygon","A simple grid path whose closing edge is fresh forms a polygon",simple_grid_closing_polygon);
