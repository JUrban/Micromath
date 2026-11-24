#include "internal.h"
#include "edge-traversal.h"
#include "edge-sets.h"
#include "two-connected.h"
#include "pruning.h"

static Symbol grid_interior_prune(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),ends=require_grid_edge_endpoints(s),interior=require_grid_edge_interior(s),trapped=require_trapped_points(s),trace=require_polygon_trace(s);
  const DefinitionExpr *w=P0(R(Y)),*grid=P1(R(Y)),*openEdge=U(interior,A(ends,B,L(grid)));
  return E(SELECT(R(X),NOT(SUBSET(openEdge,L(U(trapped,U(trace,w)))))));
}
GET(require_grid_interior_prune,"gridInteriorPruneC",2,grid_interior_prune)
static Symbol path_component_monotone(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_path_component(s);
  return E(IMP(SUBSET(V0,V1),SUBSET(A(component,R(Y),V0),A(component,R(Y),V1))));
}
JORDAN_LAW("path-component-monotone","Enlarging an ambient set enlarges each path component",path_component_monotone);
/* X=(K,I), Y=(barrier,p). I is nonempty connected, dense in K, off barrier. */
static Symbol dense_connected_trapped(DefinitionState *s) {
  Operations o=operations(s);Symbol connected=require_plane_connected(s),open=require_plane_open(s),closure=require_plane_closure(s),comp=require_plane_complement(s),trap=require_trapped_points(s);
  const DefinitionExpr *barrier=P0(R(Y)),*p=P1(R(Y)),*outside=U(comp,barrier),*inside=U(trap,barrier);
  const DefinitionExpr *g=AND(U(open,outside),AND(U(connected,V1),AND(NOT(EQ(V1,ZERO)),AND(SUBSET(V1,outside),AND(SUBSET(V0,U(closure,V1)),AND(IN(p,V0),IN(p,outside)))))));
  return E(IMP(g,EQ(IN(p,inside),SUBSET(V1,inside))));
}
JORDAN_LAW("dense-connected-trapped","A nonempty connected dense core off a closed barrier has the same trapped status as every adherent point off the barrier",dense_connected_trapped);
/* X=(A,B), Y=C. Removing only C-trapped obstacle points preserves trapping. */
static Symbol trapped_pruning(DefinitionState *s) {
  Operations o=operations(s);Symbol trap=require_trapped_points(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *g=AND(SUBSET(R(Y),V1),AND(SUBSET(V1,V0),SUBSET(V0,A(join,V1,U(trap,R(Y))))));
  return E(IMP(g,SUBSET(U(trap,V0),U(trap,V1))));
}
JORDAN_LAW("trapped-pruning","Deleting obstacle points only inside bounded components of a retained barrier preserves every trapped point",trapped_pruning);
static Symbol grid_interior_pruning(DefinitionState *s) {
  Operations o=operations(s);Symbol conn=require_grid_two_connected(s),poly=require_grid_polygon(s),pe=require_polygon_edge_set(s),prune=require_grid_interior_prune(s),trap=require_trapped_points(s),big=definition_symbol(s,"set.Bigunion");
  const DefinitionExpr *E0=V0,*w=V1,*after=A(prune,E0,PAIR(w,R(Y)));
  const DefinitionExpr *g=AND(A(conn,E0,R(Y)),AND(A(poly,w,R(Y)),SUBSET(U(pe,w),E0)));
  return E(IMP(g,AND(SUBSET(after,E0),AND(SUBSET(U(pe,w),after),AND(A(conn,after,R(Y)),SUBSET(U(trap,U(big,E0)),U(trap,U(big,after))))))));
}
JORDAN_LAW("grid-interior-pruning","Deleting exactly the edges with open interiors inside a contained grid polygon preserves its boundary, two-connectivity and all trapped points",grid_interior_pruning);
/* X=(K,I), Y=barrier. A dense connected core determines both sides. */
static Symbol dense_core_sides(DefinitionState *s) {
  Operations o=operations(s);Symbol connected=require_plane_connected(s),open=require_plane_open(s),closure=require_plane_closure(s),comp=require_plane_complement(s),trap=require_trapped_points(s),join=definition_symbol(s,"set.Union2"),disjoint=definition_symbol(s,"set.Disjoint"),complexes=require_complex_set(s);
  const DefinitionExpr *inside=U(trap,R(Y)),*test=SUBSET(V1,inside);
  const DefinitionExpr *g=AND(U(open,U(comp,R(Y))),AND(U(connected,V1),AND(NOT(EQ(V1,ZERO)),AND(SUBSET(V1,U(comp,R(Y))),AND(SUBSET(V0,U(closure,V1)),SUBSET(V0,R(complexes)))))));
  return E(IMP(g,AND(IMP(test,SUBSET(V0,A(join,R(Y),inside))),IMP(NOT(test),A(disjoint,V0,inside)))));
}
JORDAN_LAW("dense-core-sides","A connected dense core classifies an entire trace relative to a closed barrier",dense_core_sides);
static Symbol grid_edge_core(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),interior=require_grid_edge_interior(s),axis=require_axis_trace(s),connected=require_plane_connected(s),closure=require_plane_closure(s);
  const DefinitionExpr *I=U(interior,R(X)),*K=A(axis,V0,V1);
  return E(IMP(R(edge),AND(U(connected,I),AND(NOT(EQ(I,ZERO)),AND(SUBSET(K,U(closure,I)),SUBSET(I,K))))));
}
JORDAN_LAW("grid-edge-core","The open interior of an elementary edge is nonempty, connected and dense in its closed trace",grid_edge_core);
static Symbol grid_edge_barrier_sides(DefinitionState *s) {
 Operations o=operations(s);Symbol edge=require_grid_edge(s),poly=require_grid_polygon(s),interior=require_grid_edge_interior(s),axis=require_axis_trace(s),trace=require_polygon_trace(s),trap=require_trapped_points(s),join=definition_symbol(s,"set.Union2"),disjoint=definition_symbol(s,"set.Disjoint");
 const DefinitionExpr *K=A(axis,P0(V0),P1(V0)),*I=U(interior,V0),*R0=U(trace,V1),*T=U(trap,R0),*test=SUBSET(I,T);
 return E(IMP(AND(A(edge,V0,R(Y)),A(poly,V1,R(Y))),AND(IMP(test,SUBSET(K,A(join,R0,T))),IMP(NOT(test),A(disjoint,K,T)))));
}
JORDAN_LAW("grid-edge-barrier-sides","An elementary edge either lies in the closed polygon interior or entirely avoids its trapped region",grid_edge_barrier_sides);
static Symbol grid_prune_edge(DefinitionState *s) {
 Operations o=operations(s);Symbol family=require_grid_edge_family(s),poly=require_grid_polygon(s),prune=require_grid_interior_prune(s),trace=require_polygon_trace(s),trap=require_trapped_points(s),join=definition_symbol(s,"set.Union2"),disjoint=definition_symbol(s,"set.Disjoint");
 const DefinitionExpr *grid=P0(R(Y)),*e=P1(R(Y)),*after=A(prune,V0,PAIR(V1,grid)),*R0=U(trace,V1),*T=U(trap,R0),*member=IN(e,after);
 return E(IMP(AND(A(family,V0,grid),AND(A(poly,V1,grid),IN(e,V0))),AND(EQ(member,A(disjoint,e,T)),IMP(NOT(member),SUBSET(e,A(join,R0,T))))));
}
JORDAN_LAW("grid-prune-edge","An edge is retained exactly when its closed trace avoids the trapped region; removed edges lie in its closure",grid_prune_edge);
static Symbol grid_prune_geometry(DefinitionState *s) {
 Operations o=operations(s);Symbol family=require_grid_edge_family(s),poly=require_grid_polygon(s),prune=require_grid_interior_prune(s),trace=require_polygon_trace(s),trap=require_trapped_points(s),pe=require_polygon_edge_set(s),big=definition_symbol(s,"set.Bigunion"),join=definition_symbol(s,"set.Union2"),disjoint=definition_symbol(s,"set.Disjoint");
 const DefinitionExpr *after=A(prune,V0,PAIR(V1,R(Y))),*H=U(pe,V1),*T=U(trap,U(trace,V1));
 return E(IMP(AND(A(family,V0,R(Y)),AND(A(poly,V1,R(Y)),SUBSET(H,V0))),AND(SUBSET(after,V0),AND(SUBSET(H,after),AND(SUBSET(U(big,V0),A(join,U(big,after),T)),A(disjoint,U(big,after),T))))));
}
JORDAN_LAW("grid-prune-geometry","Interior-edge pruning retains the cycle and deletes support only in its trapped region",grid_prune_geometry);
static Symbol grid_polygon_two_connected(DefinitionState *s){Operations o=operations(s);return E(IMP(A(require_grid_polygon(s),R(X),R(Y)),A(require_grid_two_connected(s),U(require_polygon_edge_set(s),R(X)),R(Y))));}
JORDAN_LAW("grid-polygon-two-connected","Every simple grid polygon is a two-vertex-connected edge family",grid_polygon_two_connected);
static Symbol grid_avoiding_joined_symmetric(DefinitionState *s){Operations o=operations(s);Symbol joined=require_grid_avoiding_joined(s);return E(IMP(R(joined),A(joined,PAIR(V1,V0),R(Y))));}
JORDAN_LAW("grid-avoiding-joined-symmetric","Reversing an avoiding grid path preserves its edge family and forbidden vertex",grid_avoiding_joined_symmetric);
static Symbol grid_walk_first_contact_exterior(DefinitionState *s){
 Operations o=operations(s);Symbol poly=require_grid_polygon(s),simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),trace=require_walk_trace(s),pTrace=require_polygon_trace(s),trap=require_trapped_points(s),start=require_walk_start(s),end=require_walk_end(s),inter=require_intersection(s),single=definition_symbol(s,"set.Singleton"),disjoint=definition_symbol(s,"set.Disjoint");
 const DefinitionExpr *w=P0(R(Y)),*grid=P1(R(Y)),*R0=U(pTrace,w),*T=U(trap,R0),*K=U(trace,R(X)),*a=U(start,R(X));
 const DefinitionExpr *g=AND(A(poly,w,grid),AND(U(simple,R(X)),AND(A(edges,R(X),A(edge,B,L(grid))),AND(NOT(EQ(WC(R(X)),ZERO)),AND(NOT(IN(a,R0)),AND(NOT(IN(a,T)),EQ(A(inter,K,R0),U(single,U(end,R(X))))))))));
 return E(IMP(g,A(disjoint,K,T)));
}
JORDAN_LAW("grid-walk-first-contact-exterior","A simple nonempty grid path from outside a cycle's trapped region to its first boundary contact stays outside that region",grid_walk_first_contact_exterior);
static Symbol grid_prune_access(DefinitionState *s){
 Operations o=operations(s);Symbol conn=require_grid_two_connected(s),poly=require_grid_polygon(s),pe=require_polygon_edge_set(s),prune=require_grid_interior_prune(s),vertex=require_grid_family_vertex(s),joined=require_grid_avoiding_joined(s);
 const DefinitionExpr *grid=P0(R(Y)),*a=P0(P1(R(Y))),*c=P1(P1(R(Y))),*H=U(pe,V1),*after=A(prune,V0,PAIR(V1,grid));
 const DefinitionExpr *g=AND(A(conn,V0,grid),AND(A(poly,V1,grid),AND(SUBSET(H,V0),AND(A(vertex,a,PAIR(after,grid)),NOT(EQ(a,c))))));
 const DefinitionExpr *goal=EX(AND(A(vertex,B,PAIR(L(H),L(grid))),AND(NOT(EQ(B,L(c))),A(joined,PAIR(L(a),B),PAIR(L(after),PAIR(L(grid),L(c)))))));
 return E(IMP(g,goal));
}
JORDAN_LAW("grid-prune-access","Every retained vertex avoiding a forbidden vertex reaches the retained cycle without entering its trapped region",grid_prune_access);
