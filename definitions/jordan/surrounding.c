#include "internal.h"
#include "edge-sets.h"
#include "two-connected.h"
#include "pruning.h"
#include "crosscuts.h"

static Symbol simple_grid_walk_geometry(DefinitionState *s){
 Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),compact=require_plane_compact(s),trace=require_walk_trace(s),interior=require_walk_interior(s);
 return E(IMP(AND(U(simple,R(X)),AND(A(edges,R(X),A(edge,B,L(R(Y)))),NOT(EQ(WC(R(X)),ZERO)))),AND(U(compact,U(trace,R(X))),NOT(EQ(U(interior,R(X)),ZERO)))));
}
JORDAN_LAW("simple-grid-walk-geometry","A nonempty simple grid walk has compact trace and nonempty endpoint-deleted interior",simple_grid_walk_geometry);
static Symbol compact_separated_trapped(DefinitionState *s){
 Operations o=operations(s);Symbol compact=require_plane_compact(s),comp=require_plane_complement(s),component=require_path_component(s),bounded=require_plane_bounded(s),trap=require_trapped_points(s);
 const DefinitionExpr *z=P0(R(Y)),*p=P1(R(Y)),*U0=U(comp,R(X)),*C=A(component,z,U0);
 return E(IMP(AND(U(compact,R(X)),AND(IN(z,U0),AND(NOT(U(bounded,C)),AND(IN(p,U0),NOT(IN(p,C)))))),IN(p,U(trap,R(X)))));
}
JORDAN_LAW("compact-separated-trapped","A point separated from an unbounded complementary component of a compact plane set is trapped",compact_separated_trapped);
static Symbol grid_theta_trapped_cycle(DefinitionState *s){
 Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),start=require_walk_start(s),end=require_walk_end(s),trace=require_walk_trace(s),we=require_walk_edge_set(s),pe=require_polygon_edge_set(s),polygon=require_grid_polygon(s),pTrace=require_polygon_trace(s),trap=require_trapped_points(s),meet=require_intersection(s),join=definition_symbol(s,"set.Union2"),upair=definition_symbol(s,"set.Upair");
 const DefinitionExpr *w[]={V0,P0(V1),P1(V1)},*ends=A(upair,U(start,w[0]),U(end,w[0]));Symbol shape[3],only[3];unsigned a[]={0,0,1},b[]={1,2,2};
 for(unsigned i=0;i<3;++i){shape[i]=E(AND(U(simple,w[i]),AND(A(edges,w[i],A(edge,B,L(R(Y)))),NOT(EQ(WC(w[i]),ZERO)))));only[i]=E(SUBSET(A(meet,U(trace,w[a[i]]),U(trace,w[b[i]])),ends));}
 const DefinitionExpr *joins=AND(AND(EQ(U(end,w[0]),U(start,w[1])),EQ(U(end,w[1]),U(start,w[0]))),AND(EQ(U(end,w[0]),U(start,w[2])),EQ(U(end,w[2]),U(start,w[0]))));
 const DefinitionExpr *g=AND(AND(R(shape[0]),AND(R(shape[1]),R(shape[2]))),AND(joins,AND(R(only[0]),AND(R(only[1]),R(only[2])))));
 const DefinitionExpr *family=A(join,U(we,w[0]),A(join,U(we,w[1]),U(we,w[2]))),*support=A(join,U(trace,w[0]),A(join,U(trace,w[1]),U(trace,w[2]))),*cycle=P0(B),*point=P1(B);
 return E(IMP(g,EX(AND(A(polygon,cycle,L(R(Y))),AND(SUBSET(U(pe,cycle),L(family)),AND(IN(point,L(support)),IN(point,U(trap,U(pTrace,cycle)))))))));
}
JORDAN_LAW("grid-theta-trapped-cycle","Three nonempty endpoint-disjoint grid arms contain a cycle trapping a point on the remaining arm",grid_theta_trapped_cycle);
/* A family is either itself a polygon or has a contained polygon with a
 * trapped point on the family's support. Both outcomes are constructive. */
static Symbol grid_two_connected_cycle_reduction(DefinitionState *s){
 Operations o=operations(s);Symbol conn=require_grid_two_connected(s),poly=require_grid_polygon(s),pe=require_polygon_edge_set(s),trace=require_polygon_trace(s),trap=require_trapped_points(s),big=definition_symbol(s,"set.Bigunion");
 const DefinitionExpr *exact=EX(AND(A(poly,B,L(R(Y))),EQ(U(pe,B),L(R(X))))),*w=P0(B),*p=P1(B);
 const DefinitionExpr *reduction=EX(AND(A(poly,w,L(R(Y))),AND(SUBSET(U(pe,w),L(R(X))),AND(IN(p,U(big,L(R(X)))),IN(p,U(trap,U(trace,w)))))));
 return E(IMP(R(conn),OR(exact,reduction)));
}
JORDAN_LAW("grid-two-connected-cycle-reduction","A two-connected grid family is a polygon or contains a cycle trapping a point of its support",grid_two_connected_cycle_reduction);
/* Membership-minimize cardinality among these candidates. No set of every
 * cycle or every candidate needs to be constructed. */
static Symbol grid_surrounding_candidate(DefinitionState *s){
 Operations o=operations(s);Symbol conn=require_grid_two_connected(s),trap=require_trapped_points(s),big=definition_symbol(s,"set.Bigunion");
 const DefinitionExpr *old=U(trap,U(big,P0(R(Y)))),*now=U(trap,U(big,R(X)));
 return E(AND(SUBSET(R(X),P0(R(Y))),AND(A(conn,R(X),P1(R(Y))),SUBSET(old,now))));
}
GET(require_grid_surrounding_candidate,"gridSurroundingCandidateC",2,grid_surrounding_candidate)
