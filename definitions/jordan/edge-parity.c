#include "internal.h"
#include "edge-parity.h"
#include "edge-traversal.h"
#include "edge-sets.h"

static Symbol edge_crossings(DefinitionState *s) {
  Operations o=operations(s);
  Symbol select=require_select(s),ends=require_grid_edge_endpoints(s),cross=require_ray_crossing(s);
  return E(SELECT(R(X),A(cross,A(ends,B,L(P0(R(Y)))),L(P1(R(Y))))));
}
GET(require_edge_crossings,"edgeCrossingsC",2,edge_crossings)
static Symbol edge_parity(DefinitionState *s) {
  return E(U(require_set_parity(s),R(require_edge_crossings(s))));
}
GET(require_edge_parity,"edgeParityC",2,edge_parity)
static Symbol edge_crossings_union(DefinitionState *s) {
  Operations o=operations(s);Symbol cross=require_edge_crossings(s),join=definition_symbol(s,"set.Union2");
  return E(EQ(A(cross,A(join,V0,V1),R(Y)),A(join,A(cross,V0,R(Y)),A(cross,V1,R(Y)))));
}
static Symbol edge_crossings_finite(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),cross=require_edge_crossings(s);
  return E(IMP(U(finite,R(X)),U(finite,R(cross))));
}
static Symbol edge_parity_union(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),parity=require_edge_parity(s),join=definition_symbol(s,"set.Union2"),disjoint=definition_symbol(s,"set.Disjoint"),xor=require_xor(s);
  return E(IMP(AND(U(finite,V0),AND(U(finite,V1),A(disjoint,V0,V1))),EQ(A(parity,A(join,V0,V1),R(Y)),A(xor,A(parity,V0,R(Y)),A(parity,V1,R(Y))))));
}
JORDAN_LAW("edge-crossings-union","Ray-crossing selection distributes over geometric edge-family union",edge_crossings_union);
JORDAN_LAW("edge-crossings-finite","A finite geometric edge family has finitely many ray crossings",edge_crossings_finite);
JORDAN_LAW("edge-parity-union","Parity of disjoint finite edge families combines by exclusive-or",edge_parity_union);
static Symbol edge_parity_three_paths(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),parity=require_edge_parity(s),join=definition_symbol(s,"set.Union2"),disjoint=definition_symbol(s,"set.Disjoint"),xor=require_xor(s);
  const DefinitionExpr *a=V0,*b=P0(V1),*c=P1(V1);
  const DefinitionExpr *fin=AND(U(finite,a),AND(U(finite,b),U(finite,c)));
  const DefinitionExpr *apart=AND(A(disjoint,a,b),AND(A(disjoint,a,c),A(disjoint,b,c)));
  const DefinitionExpr *ab=A(parity,A(join,a,b),R(Y)),*ac=A(parity,A(join,a,c),R(Y)),*bc=A(parity,A(join,b,c),R(Y));
  return E(IMP(AND(fin,apart),EQ(A(xor,ab,A(xor,ac,bc)),ZERO)));
}
JORDAN_LAW("edge-parity-three-paths","The three pairwise unions of disjoint finite edge families have even combined parity",edge_parity_three_paths);
static Symbol ray_crossing_same_edge(DefinitionState *s) {
  Operations o=operations(s);Symbol cross=require_ray_crossing(s),same=require_same_grid_edge(s);
  return E(IMP(A(same,V0,V1),EQ(A(cross,V0,R(Y)),A(cross,V1,R(Y)))));
}
static Symbol grid_edge_selected_crossing(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),trace=require_axis_trace(s),ends=require_grid_edge_endpoints(s),cross=require_ray_crossing(s);
  const DefinitionExpr *grid=P0(R(Y)),*z=P1(R(Y)),*e=A(trace,V0,V1),*p=A(ends,e,grid);
  return E(IMP(A(edge,R(X),grid),EQ(A(cross,p,z),A(cross,R(X),z))));
}
JORDAN_LAW("ray-crossing-same-edge","Geometric ray crossing is invariant under equality of unordered endpoints",ray_crossing_same_edge);
JORDAN_LAW("grid-edge-selected-crossing","Choosing endpoint records for an elementary edge preserves its ray crossings",grid_edge_selected_crossing);
static Symbol polygon_edge_crossings(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),cross=require_polygon_crossings(s),edges=require_polygon_edge_set(s),selected=require_edge_crossings(s),trace=require_polygon_edge_trace(s),image=definition_symbol(s,"set.Image");
  return E(IMP(A(polygon,R(X),P0(R(Y))),EQ(A(selected,U(edges,R(X)),R(Y)),A(image,A(cross,R(X),P1(R(Y))),A(trace,L(R(X)),B)))));
}
static Symbol polygon_edge_parity(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),parity=require_polygon_parity(s),edges=require_polygon_edge_set(s),ep=require_edge_parity(s);
  return E(IMP(A(polygon,R(X),P0(R(Y))),EQ(A(ep,U(edges,R(X)),R(Y)),A(parity,R(X),P1(R(Y))))));
}
JORDAN_LAW("polygon-edge-crossings","Geometric crossing edges are the injective edge image of polygon crossing indices",polygon_edge_crossings);
JORDAN_LAW("polygon-edge-parity","Geometric edge parity agrees with the established polygon traversal parity",polygon_edge_parity);
