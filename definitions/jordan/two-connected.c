#include "internal.h"
#include "edge-traversal.h"
#include "edge-sets.h"
#include "two-connected.h"

static Symbol grid_family_vertex(DefinitionState *s) {
  Operations o=operations(s);Symbol vertex=require_grid_vertex(s),big=definition_symbol(s,"set.Bigunion");
  return E(AND(A(vertex,R(X),P1(R(Y))),IN(R(X),U(big,P0(R(Y))))));
}
GET(require_grid_family_vertex,"gridFamilyVertexC",2,grid_family_vertex)
static Symbol grid_avoiding_edge(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),trace=require_axis_trace(s);
  const DefinitionExpr *family=P0(R(Y)),*grid=P0(P1(R(Y))),*c=P1(P1(R(Y)));
  return E(AND(A(edge,R(X),grid),AND(IN(A(trace,V0,V1),family),AND(NOT(EQ(V0,c)),NOT(EQ(V1,c))))));
}
GET(require_grid_avoiding_edge,"gridAvoidingEdgeC",2,grid_avoiding_edge)
static Symbol grid_avoiding_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),start=require_walk_start(s),end=require_walk_end(s),avoid=require_grid_avoiding_edge(s);
  const DefinitionExpr *c=P1(P1(R(Y))),*ends=AND(EQ(U(start,B),L(V0)),EQ(U(end,B),L(V1)));
  const DefinitionExpr *walk=EX(AND(U(simple,B),AND(ends,A(edges,B,A(avoid,B,L(L(R(Y))))))));
  return E(AND(AND(NOT(EQ(V0,c)),NOT(EQ(V1,c))),walk));
}
GET(require_grid_avoiding_joined,"gridAvoidingJoinedC",2,grid_avoiding_joined)
static Symbol grid_two_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),family=require_grid_edge_family(s),vertex=require_grid_family_vertex(s),joined=require_grid_avoiding_joined(s);
  const DefinitionExpr *a=P0(B),*b=P0(P1(B)),*c=P1(P1(B)),*env=PAIR(L(R(X)),L(R(Y)));
  const DefinitionExpr *three=EX(AND(A(vertex,a,env),AND(A(vertex,b,env),AND(A(vertex,c,env),AND(NOT(EQ(a,b)),AND(NOT(EQ(a,c)),NOT(EQ(b,c))))))));
  const DefinitionExpr *every=AI(AND(AND(A(vertex,a,env),A(vertex,b,env)),AND(NOT(EQ(a,c)),NOT(EQ(b,c)))),A(joined,PAIR(a,b),PAIR(L(R(X)),PAIR(L(R(Y)),c))));
  return E(AND(U(finite,R(X)),AND(R(family),AND(three,every))));
}
GET(require_grid_two_connected,"gridTwoConnectedC",2,grid_two_connected)

static Symbol grid_avoiding_joined_reflexive(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_grid_avoiding_joined(s),complexes=require_complex_set(s);
  return E(IMP(AND(IN(R(X),R(complexes)),NOT(EQ(R(X),P1(P1(R(Y)))))),A(joined,PAIR(R(X),R(X)),R(Y))));
}
static Symbol grid_avoiding_joined_transitive(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_grid_avoiding_joined(s);
  const DefinitionExpr *a=V0,*b=P0(V1),*c=P1(V1);
  return E(IMP(AND(A(joined,PAIR(a,b),R(Y)),A(joined,PAIR(b,c),R(Y))),A(joined,PAIR(a,c),R(Y))));
}
/* X=(a,b), Y=((E,F),(grid,c)). */
static Symbol grid_avoiding_joined_monotone(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_grid_avoiding_joined(s);
  const DefinitionExpr *e=P0(P0(R(Y))),*f=P1(P0(R(Y))),*tail=P1(R(Y));
  return E(IMP(AND(SUBSET(e,f),A(joined,PAIR(V0,V1),PAIR(e,tail))),A(joined,PAIR(V0,V1),PAIR(f,tail))));
}
/* X=vertex; Y=((E,F),grid). No finiteness/elementarity is needed. */
static Symbol grid_family_vertex_union(DefinitionState *s) {
  Operations o=operations(s);Symbol vertex=require_grid_family_vertex(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *e=P0(P0(R(Y))),*f=P1(P0(R(Y))),*grid=P1(R(Y));
  return E(EQ(A(vertex,R(X),PAIR(A(join,e,f),grid)),OR(A(vertex,R(X),PAIR(e,grid)),A(vertex,R(X),PAIR(f,grid)))));
}
/* X=(E,F), Y=(grid,(a,b)): a,b are distinct vertices in BOTH families. */
static Symbol grid_two_connected_union(DefinitionState *s) {
  Operations o=operations(s);Symbol conn=require_grid_two_connected(s),vertex=require_grid_family_vertex(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *grid=P0(R(Y)),*a=P0(P1(R(Y))),*b=P1(P1(R(Y)));
  const DefinitionExpr *common=AND(NOT(EQ(a,b)),AND(AND(A(vertex,a,PAIR(V0,grid)),A(vertex,a,PAIR(V1,grid))),AND(A(vertex,b,PAIR(V0,grid)),A(vertex,b,PAIR(V1,grid)))));
  return E(IMP(AND(AND(A(conn,V0,grid),A(conn,V1,grid)),common),A(conn,A(join,V0,V1),grid)));
}
JORDAN_LAW("grid-avoiding-joined-reflexive","A complex point admits a zero-edge walk avoiding any different vertex",grid_avoiding_joined_reflexive);
JORDAN_LAW("grid-avoiding-joined-transitive","Splicing preserves joining within an edge family while avoiding a vertex",grid_avoiding_joined_transitive);
JORDAN_LAW("grid-avoiding-joined-monotone","A vertex-avoiding grid path remains available in a larger edge family",grid_avoiding_joined_monotone);
JORDAN_LAW("grid-family-vertex-union","The vertices of an edge-family union are the union of their vertices",grid_family_vertex_union);
JORDAN_LAW("grid-two-connected-union","Two finite two-vertex-connected grid families sharing two vertices have two-vertex-connected union",grid_two_connected_union);
static Symbol grid_avoiding_joined_first(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_grid_avoiding_joined(s),edge=require_grid_avoiding_edge(s);
  return E(IMP(AND(A(joined,PAIR(V0,V1),R(Y)),NOT(EQ(V0,V1))),EX(A(edge,PAIR(L(V0),B),L(R(Y))))));
}
static Symbol grid_two_connected_no_leaves(DefinitionState *s) {
  Operations o=operations(s);return E(IMP(R(require_grid_two_connected(s)),R(require_grid_edge_no_leaves(s))));
}
JORDAN_LAW("grid-avoiding-joined-first","A nontrivial avoiding path supplies an incident edge avoiding the forbidden vertex",grid_avoiding_joined_first);
JORDAN_LAW("grid-two-connected-no-leaves","A two-vertex-connected grid family has no leaves",grid_two_connected_no_leaves);
static Symbol grid_two_connected_cycle(DefinitionState *s) {
  Operations o=operations(s);Symbol conn=require_grid_two_connected(s),polygon=require_grid_polygon(s),edges=require_polygon_edge_set(s);
  return E(IMP(R(conn),EA(A(polygon,B,L(R(Y))),SUBSET(U(edges,B),L(R(X))))));
}
JORDAN_LAW("grid-two-connected-cycle","A finite two-vertex-connected grid family contains a simple grid polygon",grid_two_connected_cycle);
/* The reference's surrounding-cycle conclusion preserves ALL trapped points
 * at once. Cycle existence alone does not imply this quantified clause. */
static Symbol grid_two_connected_surrounding(DefinitionState *s) {
  Operations o=operations(s);Symbol conn=require_grid_two_connected(s),polygon=require_grid_polygon(s),edges=require_polygon_edge_set(s),trace=require_polygon_trace(s),big=definition_symbol(s,"set.Bigunion"),comp=require_plane_complement(s),component=require_path_component(s),bounded=require_plane_bounded(s);
  const DefinitionExpr *outside=U(comp,U(big,L(L(R(X))))),*cycleOutside=U(comp,U(trace,L(B)));
  const DefinitionExpr *trapped=AND(IN(B,outside),U(bounded,A(component,B,outside)));
  const DefinitionExpr *surrounded=AND(IN(B,cycleOutside),U(bounded,A(component,B,cycleOutside)));
  const DefinitionExpr *witness=AND(A(polygon,B,L(R(Y))),AND(SUBSET(U(edges,B),L(R(X))),AI(trapped,surrounded)));
  return E(IMP(R(conn),EX(witness)));
}
JORDAN_LAW("grid-two-connected-surrounding","A two-vertex-connected grid family has a contained simple polygon surrounding all its trapped points",grid_two_connected_surrounding);
