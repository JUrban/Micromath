#include "internal.h"
#include "edge-sets.h"

static Symbol walk_edge_set(DefinitionState *s) {
  Operations o=operations(s);Symbol to=require_to_nat(s),next=require_natural_successor(s),apply=require_graph_apply(s),trace=require_axis_trace(s),image=definition_symbol(s,"set.Image");
  return E(A(image,U(to,WC(R(X))),A(trace,A(apply,L(R(X)),B),A(apply,L(R(X)),U(next,B)))));
}
GET(require_walk_edge_set,"walkEdgeSetC",1,walk_edge_set)
static Symbol polygon_edge_set(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_natural_successor(s),trace=require_polygon_edge_trace(s),image=definition_symbol(s,"set.Image");
  return E(A(image,U(next,WC(R(X))),A(trace,L(R(X)),B)));
}
GET(require_polygon_edge_set,"polygonEdgeSetC",1,polygon_edge_set)
static Symbol edge_star(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s);
  return E(SELECT(R(X),IN(L(R(Y)),B)));
}
GET(require_edge_star,"edgeStarC",2,edge_star)

static Symbol walk_edge_set_support(DefinitionState *s) {
  Operations o=operations(s);Symbol edges=require_walk_edge_set(s),trace=require_walk_trace(s),start=require_walk_start(s),join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton"),big=definition_symbol(s,"set.Bigunion");
  return E(EQ(U(trace,R(X)),A(join,U(single,U(start,R(X))),U(big,U(edges,R(X))))));
}
static Symbol polygon_edge_set_support(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),edges=require_polygon_edge_set(s),trace=require_polygon_trace(s),big=definition_symbol(s,"set.Bigunion");
  return E(IMP(R(polygon),EQ(U(big,U(edges,R(X))),U(trace,R(X)))));
}
static Symbol walk_edge_set_finite(DefinitionState *s) {
  return E(U(require_finite(s),U(require_walk_edge_set(s),R(X))));
}
static Symbol polygon_edge_set_finite(DefinitionState *s) {
  return E(U(require_finite(s),U(require_polygon_edge_set(s),R(X))));
}
static Symbol edge_set_support_union(DefinitionState *s) {
  Operations o=operations(s);Symbol big=definition_symbol(s,"set.Bigunion"),join=definition_symbol(s,"set.Union2");
  return E(EQ(U(big,A(join,R(X),R(Y))),A(join,U(big,R(X)),U(big,R(Y)))));
}
/* The traversal is an explicit witness, NOT a definition of degree-two
 * connectivity. This is the reverse bridge for already constructed polygons. */
static Symbol edge_set_polygon_jordan(DefinitionState *s) {
  Operations o=operations(s);Symbol edges=require_polygon_edge_set(s),polygon=require_grid_polygon(s),comp=require_plane_complement(s),big=definition_symbol(s,"set.Bigunion"),two=require_two_plane_components(s);
  const DefinitionExpr *traversal=EA(A(polygon,B,L(R(Y))),EQ(L(R(X)),U(edges,B)));
  const DefinitionExpr *outside=U(comp,U(big,L(R(X))));
  return E(IMP(traversal,EX(A(two,outside,B))));
}
static Symbol polygon_edge_set_typed(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),edges=require_polygon_edge_set(s),edge=require_grid_edge(s),trace=require_axis_trace(s);
  const DefinitionExpr *valid=EA(A(edge,B,L(L(R(Y)))),EQ(L(B),A(trace,P0(B),P1(B))));
  return E(IMP(R(polygon),AI(IN(B,L(U(edges,R(X)))),valid)));
}
JORDAN_LAW("walk-edge-set-support","The union of walk edges together with its start is exactly its trace, including zero-length walks",walk_edge_set_support);
JORDAN_LAW("polygon-edge-set-support","The geometric edge set of a grid polygon has exactly its polygon trace as union",polygon_edge_set_support);
JORDAN_LAW("walk-edge-set-finite","A totalized finite walk edge image is finite",walk_edge_set_finite);
JORDAN_LAW("polygon-edge-set-finite","A totalized cyclic edge image is finite",polygon_edge_set_finite);
JORDAN_LAW("edge-set-support-union","The support of a union of edge families is the union of their supports",edge_set_support_union);
JORDAN_LAW("edge-set-polygon-jordan","An edge set with a grid polygon traversal has exactly two complementary components",edge_set_polygon_jordan);
JORDAN_LAW("polygon-edge-set-typed","Each geometric polygon edge is the closed trace of an elementary edge on its grid",polygon_edge_set_typed);

static Symbol edge_star_union(DefinitionState *s) {
  Operations o=operations(s);Symbol star=require_edge_star(s),join=definition_symbol(s,"set.Union2");
  return E(EQ(A(star,A(join,V0,V1),R(Y)),A(join,A(star,V0,R(Y)),A(star,V1,R(Y)))));
}
static Symbol grid_edge_set_incidence(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),vertex=require_grid_vertex(s),trace=require_axis_trace(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *grid=P0(R(Y)),*z=P1(R(Y));
  return E(IMP(AND(A(edge,R(X),grid),A(vertex,z,grid)),EQ(IN(z,A(trace,V0,V1)),IN(z,A(upair,V0,V1)))));
}
JORDAN_LAW("edge-star-union","The incident edges of a union are the union of the incident edges",edge_star_union);
JORDAN_LAW("grid-edge-set-incidence","A grid vertex belongs to a geometric grid edge exactly when it is one of its endpoints",grid_edge_set_incidence);
static Symbol nontrivial_walk_edge_set_support(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),edges=require_walk_edge_set(s),trace=require_walk_trace(s),big=definition_symbol(s,"set.Bigunion");
  return E(IMP(AND(U(valid,R(X)),NOT(EQ(WC(R(X)),ZERO))),EQ(U(big,U(edges,R(X))),U(trace,R(X)))));
}
JORDAN_LAW("nontrivial-walk-edge-set-support","A nonzero valid walk needs no isolated start point in its geometric edge representation",nontrivial_walk_edge_set_support);

static Symbol polygon_edge_set_contained(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),edges=require_walk_edges(s),axis=require_axis_trace(s),start=require_walk_start(s),end=require_walk_end(s),family=require_polygon_edge_set(s);
  const DefinitionExpr *predicate=IN(A(axis,P0(B),P1(B)),L(R(Y)));
  return E(IMP(AND(U(nat,WC(R(X))),AND(A(edges,R(X),predicate),IN(A(axis,U(end,R(X)),U(start,R(X))),R(Y)))),SUBSET(U(family,R(X)),R(Y))));
}
JORDAN_LAW("polygon-edge-set-contained","Ordinary and closing edge membership give containment of the entire cyclic edge family",polygon_edge_set_contained);

static Symbol edge_star_monotone(DefinitionState *s) {
  Operations o=operations(s);Symbol star=require_edge_star(s);
  return E(IMP(SUBSET(V0,V1),SUBSET(A(star,V0,R(Y)),A(star,V1,R(Y)))));
}
static Symbol edge_star_empty(DefinitionState *s) {
  Operations o=operations(s);Symbol star=require_edge_star(s),big=definition_symbol(s,"set.Bigunion");
  return E(IMP(NOT(IN(R(Y),U(big,R(X)))),EQ(R(star),ZERO)));
}
JORDAN_LAW("edge-star-monotone","Inclusion of edge families gives inclusion of their incident stars",edge_star_monotone);
JORDAN_LAW("edge-star-empty","A point outside the support of an edge family has an empty star",edge_star_empty);

static Symbol edge_star_support(DefinitionState *s) {
  Operations o=operations(s);Symbol star=require_edge_star(s),big=definition_symbol(s,"set.Bigunion");
  return E(EQ(IN(R(Y),U(big,R(X))),NOT(EQ(R(star),ZERO))));
}
JORDAN_LAW("edge-star-support","A point is in an edge family's support exactly when its star is nonempty",edge_star_support);
