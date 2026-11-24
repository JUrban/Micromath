#include "internal.h"

/* Cyclic incidence and the extremal-vertex obstruction for grid polygons. */
static Symbol grid_polygon_vertical_witness(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),next=require_natural_successor(s),edge=require_polygon_edge(s),real=require_real(s),lt=require_real_less(s),pair=require_complex_pair(s);
  const DefinitionExpr *k=P0(B),*data=P1(B),*levels=P0(data),*coords=P1(data),*l=P0(levels),*u=P1(levels),*c=P0(coords),*t=P1(coords);
  const DefinitionExpr *types=AND(AND(U(real,l),U(real,u)),AND(U(real,c),U(real,t)));
  const DefinitionExpr *between=AND(A(lt,l,t),A(lt,t,u)),*canonical=PAIR(A(pair,c,l),A(pair,c,u));
  return E(IMP(R(polygon),EX(AND(IN(k,L(U(next,WC(R(X))))),AND(types,AND(between,EQ(A(edge,L(R(X)),k),canonical)))))));
}
static Symbol grid_polygon_distinct_components(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),comp=require_plane_complement(s),trace=require_polygon_trace(s),component=require_path_component(s),joined=require_path_joined(s);
  const DefinitionExpr *outside=L(U(comp,U(trace,R(X)))),*p=P0(B),*q=P1(B);
  return E(IMP(R(polygon),EX(AND(AND(IN(p,outside),IN(q,outside)),AND(NOT(A(joined,PAIR(p,q),outside)),NOT(EQ(A(component,p,outside),A(component,q,outside))))))));
}
static Symbol grid_polygon_parity_witness(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),comp=require_plane_complement(s),trace=require_polygon_trace(s),parity=require_polygon_parity(s);
  const DefinitionExpr *outside=L(U(comp,U(trace,R(X)))),*p=P0(B),*q=P1(B);
  return E(IMP(R(polygon),EX(AND(AND(IN(p,outside),IN(q,outside)),EQ(A(parity,L(R(X)),p),NOT(A(parity,L(R(X)),q)))))));
}
JORDAN_LAW("grid-polygon-parity-witness","Every grid polygon has complementary points with opposite crossing parity",grid_polygon_parity_witness);
static Symbol polygon_opposite_parity_point(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),comp=require_plane_complement(s),trace=require_polygon_trace(s),parity=require_polygon_parity(s);
  const DefinitionExpr *outside=U(comp,U(trace,R(X)));
  return E(IMP(A(polygon,R(X),P0(R(Y))),EA(IN(B,L(outside)),EQ(A(parity,L(R(X)),B),NOT(L(A(parity,R(X),P1(R(Y)))))))));
}
JORDAN_LAW("polygon-opposite-parity-point","For any point, a grid polygon has a complementary point of the opposite parity",polygon_opposite_parity_point);
static Symbol grid_polygon_complement_disconnected(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),comp=require_plane_complement(s),trace=require_polygon_trace(s),connected=require_plane_connected(s);
  return E(IMP(R(polygon),NOT(U(connected,U(comp,U(trace,R(X)))))));
}
static Symbol grid_polygon_upward_edge(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),succ=require_successor(s),edge=require_polygon_edge(s),im=require_complex_imag_part(s),lt=require_real_less(s);
  const DefinitionExpr *e=A(edge,L(R(X)),B);
  return E(IMP(R(polygon),EA(IN(B,L(U(succ,WC(R(X))))),A(lt,U(im,P0(e)),U(im,P1(e))))));
}
static Symbol grid_polygon_height_nonconstant(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),succ=require_successor(s),apply=require_graph_apply(s),im=require_complex_imag_part(s);
  const DefinitionExpr *n=WC(R(X)),*f=R(X),*start=U(im,A(apply,f,ZERO));
  return E(IMP(R(polygon),NOT(AI(IN(B,L(U(succ,n))),EQ(U(im,A(apply,L(f),B)),L(start))))));
}
static Symbol grid_neighbor_le_next(DefinitionState *s) {
  Operations o=operations(s);Symbol neighbor=require_grid_neighbor(s),next=require_next_coordinate(s),le=require_real_le(s);
  return E(IMP(AND(R(neighbor),A(le,R(o.p0),R(o.p1))),R(next)));
}
static Symbol grid_edge_horizontal(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),im=require_complex_imag_part(s),re=require_complex_real_part(s),neighbor=require_grid_neighbor(s);
  return E(IMP(AND(R(edge),EQ(U(im,R(o.p0)),U(im,R(o.p1)))),A(neighbor,PAIR(U(re,R(o.p0)),U(re,R(o.p1))),P0(R(Y)))));
}
static Symbol grid_edge_distinct(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s);
  return E(IMP(R(edge),NOT(EQ(R(o.p0),R(o.p1)))));
}
static Symbol grid_horizontal_fork(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),im=require_complex_imag_part(s),re=require_complex_real_part(s),le=require_real_le(s);
  const DefinitionExpr *a=V0,*b=P0(V1),*c=P1(V1);
  const DefinitionExpr *edges=AND(A(edge,PAIR(a,b),R(Y)),A(edge,PAIR(b,c),R(Y)));
  const DefinitionExpr *height=AND(EQ(U(im,a),U(im,b)),EQ(U(im,b),U(im,c)));
  const DefinitionExpr *lower=AND(A(le,U(re,b),U(re,a)),A(le,U(re,b),U(re,c)));
  return E(IMP(AND(edges,AND(height,lower)),EQ(a,c)));
}
static Symbol polygon_edge_indices(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),edge=require_polygon_edge(s),apply=require_graph_apply(s);
  const DefinitionExpr *n=WC(R(X)),*f=R(X),*domain=U(succ,n);
  return E(IMP(AND(U(nat,n),IN(R(Y),domain)),EA(IN(B,L(domain)),EQ(A(edge,L(R(X)),L(R(Y))),PAIR(A(apply,L(f),L(R(Y))),A(apply,L(f),B))))));
}
static Symbol polygon_incoming_edge(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),edge=require_polygon_edge(s),apply=require_graph_apply(s);
  const DefinitionExpr *n=WC(R(X)),*f=R(X),*domain=U(succ,n);
  return E(IMP(AND(U(nat,n),IN(R(Y),domain)),EA(IN(B,L(domain)),EQ(A(edge,L(R(X)),B),PAIR(A(apply,L(f),B),A(apply,L(f),L(R(Y))))))));
}

/* Named statements in the public catalogue. */
JORDAN_LAW("grid-polygon-vertical-witness","Every grid polygon supplies a vertical edge with an interior height",grid_polygon_vertical_witness);
JORDAN_LAW("grid-polygon-distinct-components","Every grid polygon has two points in distinct complementary components",grid_polygon_distinct_components);
JORDAN_LAW("grid-polygon-complement-disconnected","The complement of every grid polygon is disconnected",grid_polygon_complement_disconnected);
JORDAN_LAW("grid-polygon-upward-edge","Every grid polygon has an upward cyclic edge",grid_polygon_upward_edge);
JORDAN_LAW("grid-polygon-height-nonconstant","A simple grid polygon cannot lie on one horizontal line",grid_polygon_height_nonconstant);
JORDAN_LAW("grid-neighbor-le-next","Weak order orients distinct neighboring coordinates",grid_neighbor_le_next);
JORDAN_LAW("grid-edge-horizontal","Equal endpoint heights force a horizontal grid edge",grid_edge_horizontal);
JORDAN_LAW("grid-edge-distinct","A grid edge has distinct endpoints",grid_edge_distinct);
JORDAN_LAW("grid-horizontal-fork","Two horizontal grid edges at a leftmost vertex have the same other endpoint",grid_horizontal_fork);
JORDAN_LAW("polygon-edge-indices","Both cyclic edge endpoints have bounded vertex indices",polygon_edge_indices);
JORDAN_LAW("polygon-incoming-edge","Every vertex has an incoming cyclic edge",polygon_incoming_edge);
