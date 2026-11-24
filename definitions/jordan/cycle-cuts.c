#include "internal.h"
#include "edge-sets.h"
#include "two-connected.h"

/* X is the polygon; Y=(grid,(i,j)), with i<j<=length(X). The return
 * arm includes the stored closing edge, even when i=0 or j=length(X). */
static Symbol grid_polygon_cut_arms(DefinitionState *s) {
  Operations o=operations(s);
  Symbol polygon=require_grid_polygon(s),simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),slice=require_slice_walk(s),concat=require_concat_walk(s),ew=require_edge_walk(s),sub=require_integer_sub(s),start=require_walk_start(s),end=require_walk_end(s),apply=require_graph_apply(s),trace=require_walk_trace(s),boundary=require_polygon_trace(s),we=require_walk_edge_set(s),pe=require_polygon_edge_set(s),succ=require_successor(s),inter=require_intersection(s),join=definition_symbol(s,"set.Union2"),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *grid=P0(R(Y)),*i=P0(P1(R(Y))),*j=P1(P1(R(Y))),*u=A(apply,R(X),i),*v=A(apply,R(X),j);
  const DefinitionExpr *a=A(slice,R(X),PAIR(i,A(sub,j,i)));
  const DefinitionExpr *closing=A(ew,U(end,R(X)),U(start,R(X)));
  const DefinitionExpr *b=A(concat,A(slice,R(X),PAIR(j,A(sub,WC(R(X)),j))),A(concat,closing,A(slice,R(X),PAIR(ZERO,i))));
  const DefinitionExpr *g=AND(A(polygon,R(X),grid),AND(IN(i,j),IN(j,U(succ,WC(R(X))))));
  const DefinitionExpr *ends=AND(AND(EQ(U(start,a),u),EQ(U(end,a),v)),AND(EQ(U(start,b),v),EQ(U(end,b),u)));
  const DefinitionExpr *body=A(edge,B,L(grid));
  return E(IMP(g,AND(AND(U(simple,a),U(simple,b)),AND(AND(A(edges,a,body),A(edges,b,body)),AND(ends,AND(AND(NOT(EQ(WC(a),ZERO)),NOT(EQ(WC(b),ZERO))),AND(EQ(A(inter,U(trace,a),U(trace,b)),A(upair,u,v)),AND(EQ(A(join,U(trace,a),U(trace,b)),U(boundary,R(X))),EQ(A(join,U(we,a),U(we,b)),U(pe,R(X)))))))))));
}
JORDAN_LAW("grid-polygon-cut-arms","Two ordered distinct cycle vertices give complementary nonempty simple arms with exact trace and edge partition",grid_polygon_cut_arms);

static Symbol grid_polygon_avoiding_indices(DefinitionState *s) {
  Operations o=operations(s);Symbol poly=require_grid_polygon(s),joined=require_grid_avoiding_joined(s),es=require_polygon_edge_set(s),apply=require_graph_apply(s),succ=require_successor(s);
  const DefinitionExpr *grid=P0(R(Y)),*tail=P1(R(Y)),*ids=P0(tail),*c=P1(tail),*i=P0(ids),*j=P1(ids),*a=A(apply,R(X),i),*b=A(apply,R(X),j);
  const DefinitionExpr *given=AND(A(poly,R(X),grid),AND(AND(IN(i,U(succ,WC(R(X)))),IN(j,U(succ,WC(R(X))))),AND(NOT(EQ(a,c)),NOT(EQ(b,c)))));
  return E(IMP(given,A(joined,PAIR(a,b),PAIR(U(es,R(X)),PAIR(grid,c)))));
}
JORDAN_LAW("grid-polygon-avoiding-indices","Any two indexed cycle vertices different from a forbidden point can be joined along the cycle",grid_polygon_avoiding_indices);

/* X=polygon; Y=(grid,((a,b),c)). The forbidden point need not be on the grid. */
static Symbol grid_polygon_avoiding_vertex(DefinitionState *s) {
  Operations o=operations(s);Symbol poly=require_grid_polygon(s),joined=require_grid_avoiding_joined(s),es=require_polygon_edge_set(s),vertex=require_grid_family_vertex(s);
  const DefinitionExpr *grid=P0(R(Y)),*tail=P1(R(Y)),*ab=P0(tail),*a=P0(ab),*b=P1(ab),*c=P1(tail),*env=PAIR(U(es,R(X)),grid);
  const DefinitionExpr *given=AND(A(poly,R(X),grid),AND(AND(A(vertex,a,env),A(vertex,b,env)),AND(NOT(EQ(a,c)),NOT(EQ(b,c)))));
  return E(IMP(given,A(joined,PAIR(a,b),PAIR(U(es,R(X)),PAIR(grid,c)))));
}
JORDAN_LAW("grid-polygon-avoiding-vertex","A cycle remains joined after forbidding any one vertex, including coincident joining endpoints",grid_polygon_avoiding_vertex);

static Symbol grid_walk_avoiding(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_grid_avoiding_joined(s),simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),trace=require_walk_trace(s),we=require_walk_edge_set(s),start=require_walk_start(s),end=require_walk_end(s);
  const DefinitionExpr *family=P0(R(Y)),*grid=P0(P1(R(Y))),*c=P1(P1(R(Y)));
  const DefinitionExpr *given=AND(U(simple,R(X)),AND(A(edges,R(X),A(edge,B,L(grid))),AND(SUBSET(U(we,R(X)),family),NOT(IN(c,U(trace,R(X)))))));
  return E(IMP(given,A(joined,PAIR(U(start,R(X)),U(end,R(X))),R(Y))));
}
JORDAN_LAW("grid-walk-avoiding","A simple grid walk avoiding a point supplies vertex-avoiding joining in any family containing its edges",grid_walk_avoiding);

static Symbol grid_polygon_cut_vertices(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),vertex=require_grid_family_vertex(s),simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),start=require_walk_start(s),end=require_walk_end(s),trace=require_walk_trace(s),boundary=require_polygon_trace(s),we=require_walk_edge_set(s),pe=require_polygon_edge_set(s),inter=require_intersection(s),join=definition_symbol(s,"set.Union2"),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *grid=P0(R(Y)),*u=P0(P1(R(Y))),*v=P1(P1(R(Y))),*env=PAIR(U(pe,R(X)),grid),*a=P0(B),*b=P1(B);
  const DefinitionExpr *given=AND(A(polygon,R(X),grid),AND(AND(A(vertex,u,env),A(vertex,v,env)),NOT(EQ(u,v))));
  const DefinitionExpr *ends=AND(AND(EQ(U(start,a),L(u)),EQ(U(end,a),L(v))),AND(EQ(U(start,b),L(v)),EQ(U(end,b),L(u))));
  const DefinitionExpr *body=A(edge,B,L(L(grid)));
  const DefinitionExpr *result=AND(AND(U(simple,a),U(simple,b)),AND(AND(A(edges,a,body),A(edges,b,body)),AND(ends,AND(AND(NOT(EQ(WC(a),ZERO)),NOT(EQ(WC(b),ZERO))),AND(EQ(A(inter,U(trace,a),U(trace,b)),A(upair,L(u),L(v))),AND(EQ(A(join,U(trace,a),U(trace,b)),L(U(boundary,R(X)))),EQ(A(join,U(we,a),U(we,b)),L(U(pe,R(X))))))))));
  return E(IMP(given,EX(result)));
}
JORDAN_LAW("grid-polygon-cut-vertices","Two distinct cycle vertices admit complementary simple arms with prescribed orientation and exact trace and edge unions",grid_polygon_cut_vertices);
