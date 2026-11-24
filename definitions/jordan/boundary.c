#include "internal.h"

/* Incidence is independent of coordinates: a simple cyclic walk has one
 * incoming and one outgoing edge at each of its vertices. */
static Symbol polygon_endpoint_injective(DefinitionState *s,bool last) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),succ=require_successor(s),edge=require_polygon_edge(s);
  const DefinitionExpr *i=P0(R(Y)),*j=P1(R(Y)),*a=A(edge,R(X),i),*b=A(edge,R(X),j),*domain=U(succ,WC(R(X)));
  return E(IMP(AND(U(simple,R(X)),AND(IN(i,domain),IN(j,domain))),IMP(EQ(last?P1(a):P0(a),last?P1(b):P0(b)),EQ(i,j))));
}
static Symbol polygon_edge_first_injective(DefinitionState *s){return polygon_endpoint_injective(s,false);}
static Symbol polygon_edge_last_injective(DefinitionState *s){return polygon_endpoint_injective(s,true);}
static Symbol polygon_vertex_incidence(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),succ=require_successor(s),edge=require_polygon_edge(s),apply=require_graph_apply(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *i=P0(R(Y)),*k=P0(P1(R(Y))),*j=P1(P1(R(Y))),*domain=U(succ,WC(R(X))),*vertex=A(apply,R(X),k),*incoming=A(edge,R(X),i),*other=A(edge,R(X),j);
  const DefinitionExpr *bounds=AND(IN(i,domain),AND(IN(k,domain),IN(j,domain)));
  const DefinitionExpr *incidence=AND(EQ(P1(incoming),vertex),IN(vertex,A(upair,P0(other),P1(other))));
  return E(IMP(AND(U(simple,R(X)),AND(bounds,incidence)),OR(EQ(j,i),EQ(j,k))));
}
JORDAN_LAW("polygon-edge-first-injective","Equal first endpoints identify a simple cyclic edge",polygon_edge_first_injective);
JORDAN_LAW("polygon-edge-last-injective","Equal last endpoints identify a simple cyclic edge",polygon_edge_last_injective);
JORDAN_LAW("polygon-vertex-incidence","Every edge incident on a vertex is its incoming or outgoing edge",polygon_vertex_incidence);
static Symbol grid_polygon_vertex_degree_two(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),succ=require_successor(s),edge=require_polygon_edge(s),apply=require_graph_apply(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *grid=P0(R(Y)),*k=P1(R(Y)),*domain=U(succ,WC(R(X))),*vertex=A(apply,R(X),k),*other=A(edge,L(L(R(X))),B);
  const DefinitionExpr *all=AI(IN(B,L(L(domain))),IMP(IN(L(L(vertex)),A(upair,P0(other),P1(other))),OR(EQ(B,L(B)),EQ(B,L(L(k))))));
  const DefinitionExpr *body=EA(IN(B,L(domain)),AND(NOT(EQ(B,L(k))),AND(EQ(P1(A(edge,L(R(X)),B)),L(vertex)),all)));
  return E(IMP(AND(A(polygon,R(X),grid),IN(k,domain)),body));
}
static Symbol polygon_omit_from_indices(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),edge=require_polygon_edge(s),same=require_same_grid_edge(s),omit=require_polygon_omits_edge(s);
  const DefinitionExpr *all=AI(IN(B,L(U(succ,WC(R(X))))),NOT(A(same,A(edge,L(R(X)),B),L(R(Y)))));
  return E(IMP(AND(U(nat,WC(R(X))),all),R(omit)));
}
JORDAN_LAW("grid-polygon-vertex-degree-two","A polygon vertex has two distinct incident edge indices and no others",grid_polygon_vertex_degree_two);
JORDAN_LAW("polygon-omit-from-indices","Avoiding every cyclic indexed edge proves polygon edge omission",polygon_omit_from_indices);
static Symbol same_edge_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol same=require_same_grid_edge(s),upair=definition_symbol(s,"set.Upair");
  return E(IMP(R(same),EQ(A(upair,V0,V1),A(upair,P0(R(Y)),P1(R(Y))))));
}
static Symbol polygon_vertex_unused_edge(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),succ=require_successor(s),edge=require_polygon_edge(s),apply=require_graph_apply(s),upair=definition_symbol(s,"set.Upair"),same=require_same_grid_edge(s),omit=require_polygon_omits_edge(s);
  const DefinitionExpr *i=P0(P0(R(Y))),*k=P1(P0(R(Y))),*e=P1(R(Y)),*domain=U(succ,WC(R(X))),*vertex=A(apply,R(X),k),*incoming=A(edge,R(X),i),*outgoing=A(edge,R(X),k);
  const DefinitionExpr *bounds=AND(IN(i,domain),IN(k,domain)),*incidence=AND(EQ(P1(incoming),vertex),IN(vertex,A(upair,P0(e),P1(e))));
  const DefinitionExpr *different=AND(NOT(A(same,incoming,e)),NOT(A(same,outgoing,e)));
  return E(IMP(AND(U(simple,R(X)),AND(bounds,AND(incidence,different))),A(omit,R(X),e)));
}
JORDAN_LAW("same-edge-endpoints","Unoriented edge equality preserves the set of endpoints",same_edge_endpoints);
JORDAN_LAW("polygon-vertex-unused-edge","Any other edge at a polygon vertex is omitted by the polygon",polygon_vertex_unused_edge);
/* The complete grid target. Keep it separate from disconnection and from the
 * local boundary lemmas: neither establishes the missing global upper bound. */
static Symbol grid_polygon_jordan(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),comp=require_plane_complement(s),two=require_two_plane_components(s);
  return E(IMP(R(polygon),EX(A(two,U(comp,U(trace,L(R(X)))),B))));
}
JORDAN_LAW("grid-polygon-jordan","A grid polygon has exactly two nonempty connected open complementary components",grid_polygon_jordan);
