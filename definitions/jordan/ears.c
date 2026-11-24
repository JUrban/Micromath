#include "internal.h"
#include "two-connected.h"
#include "edge-traversal.h"
#include "edge-sets.h"

/* The first-hit index includes the terminal index and excludes every earlier
 * contact. X is a valid walk and Y is an arbitrary target set. */
static Symbol walk_first_hit_index(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),end=require_walk_end(s),apply=require_graph_apply(s),succ=require_successor(s);
  return E(IMP(AND(U(valid,R(X)),IN(U(end,R(X)),R(Y))),EA(IN(B,L(U(succ,WC(R(X))))),AND(IN(A(apply,L(R(X)),B),L(R(Y))),AI(IN(B,L(B)),NOT(IN(A(apply,L(L(R(X))),B),L(L(R(Y))))))))));
}
JORDAN_LAW("walk-first-hit-index","A walk ending in a target set has a first target vertex and no earlier contact",walk_first_hit_index);
/* X=oriented edge, Y=(H,grid). */
static Symbol grid_edge_external_contact(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),family=require_grid_edge_family(s),trace=require_axis_trace(s),inter=require_intersection(s),big=definition_symbol(s,"set.Bigunion"),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *segment=A(trace,V0,V1),*h=P0(R(Y)),*grid=P1(R(Y));
  return E(IMP(AND(A(edge,R(X),grid),AND(A(family,h,grid),NOT(IN(segment,h)))),SUBSET(A(inter,segment,U(big,h)),A(upair,V0,V1))));
}
JORDAN_LAW("grid-edge-external-contact","An elementary edge outside a grid family meets its support only at its endpoints",grid_edge_external_contact);
/* X=walk, Y=(H,(E,(grid,c))). Stop an avoiding path on first contact with H. */
static Symbol grid_walk_first_contact(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),avoid=require_grid_avoiding_edge(s),family=require_grid_edge_family(s),trace=require_walk_trace(s),start=require_walk_start(s),end=require_walk_end(s),big=definition_symbol(s,"set.Bigunion"),inter=require_intersection(s),single=definition_symbol(s,"set.Singleton"),axis=require_axis_trace(s);
  const DefinitionExpr *h=P0(R(Y)),*env=P1(R(Y)),*grid=P0(P1(env)),*hs=U(big,h),*c=P1(P1(env));
  const DefinitionExpr *prem=AND(U(simple,R(X)),AND(A(edges,R(X),A(avoid,B,L(env))),AND(A(family,h,grid),AND(NOT(IN(U(start,R(X)),hs)),IN(U(end,R(X)),hs)))));
  const DefinitionExpr *pred=AND(A(avoid,B,L(L(env))),NOT(IN(A(axis,P0(B),P1(B)),L(L(h)))));
  const DefinitionExpr *out=AND(U(simple,B),AND(A(edges,B,pred),AND(EQ(U(start,B),L(U(start,R(X)))),AND(IN(U(end,B),L(hs)),AND(NOT(EQ(U(end,B),L(c))),AND(NOT(EQ(WC(B),ZERO)),EQ(A(inter,U(trace,B),L(hs)),U(single,U(end,B)))))))));
  return E(IMP(prem,EX(out)));
}
JORDAN_LAW("grid-walk-first-contact","An avoiding grid path from outside a family has a nonempty simple first-contact prefix with no edge in that family",grid_walk_first_contact);
/* X=(E,H), Y=grid. A proper two-connected subfamily has an external ear. */
static Symbol grid_two_connected_ear(DefinitionState *s) {
  Operations o=operations(s);Symbol conn=require_grid_two_connected(s),simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),trace=require_walk_trace(s),axis=require_axis_trace(s),start=require_walk_start(s),end=require_walk_end(s),big=definition_symbol(s,"set.Bigunion"),inter=require_intersection(s),upair=definition_symbol(s,"set.Upair"),we=require_walk_edge_set(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *prem=AND(A(conn,V0,R(Y)),AND(A(conn,V1,R(Y)),AND(SUBSET(V1,V0),NOT(EQ(V0,V1)))));
  const DefinitionExpr *pred=AND(A(edge,B,L(L(R(Y)))),AND(IN(A(axis,P0(B),P1(B)),L(L(V0))),NOT(IN(A(axis,P0(B),P1(B)),L(L(V1))))));
  const DefinitionExpr *ends=A(upair,U(start,B),U(end,B)),*hs=U(big,L(V1));
  const DefinitionExpr *out=AND(U(simple,B),AND(A(edges,B,pred),AND(NOT(EQ(WC(B),ZERO)),AND(NOT(EQ(U(start,B),U(end,B))),AND(EQ(A(inter,U(trace,B),hs),ends),AND(SUBSET(U(we,B),L(V0)),A(disjoint,U(we,B),L(V1))))))));
  return E(IMP(prem,EX(out)));
}
JORDAN_LAW("grid-two-connected-ear","A proper two-connected grid subfamily has a nonempty simple external ear with exact endpoint contact and edge exclusions",grid_two_connected_ear);
