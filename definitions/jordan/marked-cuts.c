#include "internal.h"
#include "edge-sets.h"
#include "marked-cuts.h"
#include "two-connected.h"
#include "edge-traversal.h"
#include "crosscuts.h"

static Symbol grid_family_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),start=require_walk_start(s),end=require_walk_end(s),edge=require_grid_edge(s),axis=require_axis_trace(s);
  const DefinitionExpr *predicate=AND(A(edge,B,L(L(P1(R(Y))))),IN(A(axis,P0(B),P1(B)),L(L(P0(R(Y))))));
  return E(EX(AND(U(simple,B),AND(AND(EQ(U(start,B),L(V0)),EQ(U(end,B),L(V1))),A(edges,B,predicate)))));
}
GET(require_grid_family_joined,"gridFamilyJoinedC",2,grid_family_joined)
static Symbol grid_family_joined_reflexive(DefinitionState *s) {
  Operations o=operations(s);return E(IMP(IN(R(X),R(require_complex_set(s))),A(require_grid_family_joined(s),PAIR(R(X),R(X)),R(Y))));
}
JORDAN_LAW("grid-family-joined-reflexive","A vertex is joined to itself even in an empty edge family",grid_family_joined_reflexive);
static Symbol grid_family_joined_transitive(DefinitionState *s) {
  Operations o=operations(s);Symbol j=require_grid_family_joined(s);const DefinitionExpr *a=V0,*b=P0(V1),*c=P1(V1);
  return E(IMP(AND(A(j,PAIR(a,b),R(Y)),A(j,PAIR(b,c),R(Y))),A(j,PAIR(a,c),R(Y))));
}
JORDAN_LAW("grid-family-joined-transitive","Splicing joins paths in the same elementary edge family",grid_family_joined_transitive);
static Symbol grid_family_joined_symmetric(DefinitionState *s) {
  Operations o=operations(s);Symbol j=require_grid_family_joined(s);return E(IMP(A(j,PAIR(V0,V1),R(Y)),A(j,PAIR(V1,V0),R(Y))));
}
JORDAN_LAW("grid-family-joined-symmetric","Reversing preserves joining in an unoriented edge family",grid_family_joined_symmetric);
/* X=(walk,k), Y is an arbitrary edge predicate. The cut is strictly internal. */
static Symbol simple_walk_split(DefinitionState *s) {
 Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),slice=require_slice_walk(s),sub=require_integer_sub(s),start=require_walk_start(s),end=require_walk_end(s),apply=require_graph_apply(s);
 const DefinitionExpr *w=V0,*k=V1,*n=WC(w),*a=A(slice,w,PAIR(ZERO,k)),*b=A(slice,w,PAIR(k,A(sub,n,k)));
 const DefinitionExpr *prem=AND(U(simple,w),AND(IN(ZERO,k),AND(IN(k,n),A(edges,w,R(Y)))));
 const DefinitionExpr *ends=AND(EQ(U(start,a),U(start,w)),AND(EQ(U(end,a),A(apply,(w),k)),AND(EQ(U(start,b),A(apply,(w),k)),EQ(U(end,b),U(end,w)))));
 return E(IMP(prem,AND(AND(U(simple,a),U(simple,b)),AND(AND(A(edges,a,R(Y)),A(edges,b,R(Y))),AND(ends,AND(IN(WC(a),n),IN(WC(b),n)))))));
}
JORDAN_BINDER_LAW("simple-walk-split","An internal vertex splits a simple walk into two strictly shorter walks preserving any edge predicate",2,2,simple_walk_split);
static Symbol grid_component_bridge(DefinitionState *s) {
 Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),axis=require_axis_trace(s),start=require_walk_start(s),end=require_walk_end(s),vertex=require_grid_family_vertex(s),joined=require_grid_family_joined(s);
 const DefinitionExpr *e=P0(R(Y)),*f=P0(P1(R(Y))),*g=P0(P1(P1(R(Y)))),*h=P1(P1(P1(R(Y)))),*a=U(start,R(X)),*b=U(end,R(X)),*env=PAIR(f,g);
 return E(AND(U(simple,R(X)),AND(A(edges,R(X),AND(A(edge,B,L(g)),IN(A(axis,P0(B),P1(B)),L(e)))),AND(A(vertex,a,env),AND(A(vertex,b,env),NOT(A(joined,PAIR(a,b),PAIR(h,g))))))));
}
GET(require_grid_component_bridge,"gridComponentBridgeC",2,grid_component_bridge)
static Symbol grid_component_shortest_bridge(DefinitionState *s) {
 Operations o=operations(s);Symbol candidate=require_grid_component_bridge(s),apply=require_graph_apply(s),big=definition_symbol(s,"set.Bigunion");
 const DefinitionExpr *p=B,*f=L(P0(P1(R(Y)))),*interior=AI(AND(IN(ZERO,B),IN(B,L(WC(p)))),NOT(IN(A(apply,L(p),B),U(big,L(f)))));
 return E(IMP(R(candidate),EX(AND(A(candidate,p,L(R(Y))),interior))));
}
JORDAN_LAW("grid-component-shortest-bridge","A bridge between retained-edge components has a simple subfamily bridge with no internal boundary vertex",grid_component_shortest_bridge);
static Symbol walk_boundary_vertices(DefinitionState *s) {
 Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),apply=require_graph_apply(s),succ=require_successor(s),start=require_walk_start(s),end=require_walk_end(s),upair=definition_symbol(s,"set.Upair");
 const DefinitionExpr *at=A(apply,L(R(X)),B),*internal=AI(AND(IN(ZERO,B),IN(B,L(WC(R(X))))),NOT(IN(at,L(R(Y))))),*ends=A(upair,U(start,R(X)),U(end,R(X)));
 return E(IMP(AND(U(valid,R(X)),internal),AI(AND(IN(B,L(U(succ,WC(R(X))))),IN(at,L(R(Y)))),IN(at,L(ends)))));
}
JORDAN_LAW("walk-boundary-vertices","If no internal vertex is in a set, every contact vertex is an endpoint",walk_boundary_vertices);
static Symbol grid_family_edge_joined(DefinitionState *s) {
 Operations o=operations(s);Symbol edge=require_grid_edge(s),axis=require_axis_trace(s),join=require_grid_family_joined(s);
 return E(IMP(AND(A(edge,R(X),P1(R(Y))),IN(A(axis,V0,V1),P0(R(Y)))),A(join,PAIR(V0,V1),R(Y))));
}
JORDAN_LAW("grid-family-edge-joined","An elementary edge in a family joins its endpoints",grid_family_edge_joined);
static Symbol grid_component_crosscut(DefinitionState *s) {
 Operations o=operations(s);Symbol candidate=require_grid_component_bridge(s),family=require_grid_edge_family(s),trace=require_walk_trace(s),start=require_walk_start(s),end=require_walk_end(s),we=require_walk_edge_set(s),inter=require_intersection(s),big=definition_symbol(s,"set.Bigunion"),upair=definition_symbol(s,"set.Upair"),apart=definition_symbol(s,"set.Disjoint");
 const DefinitionExpr *e=P0(R(Y)),*f=P0(P1(R(Y))),*grid=P0(P1(P1(R(Y)))),*h=P1(P1(P1(R(Y)))),*w=B;
 const DefinitionExpr *prem=AND(R(candidate),AND(A(family,f,grid),SUBSET(A(inter,e,f),h)));
 const DefinitionExpr *out=AND(A(candidate,w,L(R(Y))),AND(NOT(EQ(U(start,w),U(end,w))),AND(EQ(A(inter,U(trace,w),U(big,L(f))),A(upair,U(start,w),U(end,w))),AND(SUBSET(U(we,w),L(e)),A(apart,U(we,w),L(f))))));
 return E(IMP(prem,EX(out)));
}
JORDAN_LAW("grid-component-crosscut","A bridge between retained boundary components contains a proper external crosscut with the same separation",grid_component_crosscut);
static Symbol grid_walk_family_edges(DefinitionState *s) {
 Operations o=operations(s);Symbol nat=require_natural(s),edges=require_walk_edges(s),edge=require_grid_edge(s),axis=require_axis_trace(s),we=require_walk_edge_set(s);const DefinitionExpr *grid=P1(R(Y)),*e=P0(R(Y)),*body=A(edge,B,L(grid));
 return E(IMP(AND(U(nat,WC(R(X))),AND(A(edges,R(X),body),SUBSET(U(we,R(X)),e))),A(edges,R(X),AND(body,IN(A(axis,P0(B),P1(B)),L(e))))));
}
JORDAN_LAW("grid-walk-family-edges","Edge-set inclusion supplies the local family membership predicate for a grid walk",grid_walk_family_edges);
/* X=(polygon,path), Y=(grid,(e,f)). Opposite components are expressed by
 * absence of a path in the boundary after the two marked edges are removed.
 * Zero-edge joining keeps isolated vertices in this definition of component. */
static Symbol grid_marked_edge_crosscut(DefinitionState *s) {
 Operations o=operations(s);Symbol poly=require_grid_polygon(s),simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),start=require_walk_start(s),end=require_walk_end(s),vertex=require_grid_family_vertex(s),joined=require_grid_family_joined(s),pe=require_polygon_edge_set(s),we=require_walk_edge_set(s),cut=require_grid_crosscut(s),select=require_select(s),finite=require_finite(s),apart=definition_symbol(s,"set.Disjoint"),upair=definition_symbol(s,"set.Upair"),join=definition_symbol(s,"set.Union2");
 const DefinitionExpr *c=V0,*p=V1,*grid=P0(R(Y)),*e=P0(P1(R(Y))),*f=P1(P1(R(Y))),*marks=A(upair,e,f),*boundary=U(pe,c),*retained=SELECT(boundary,NOT(IN(B,L(marks)))),*env=PAIR(boundary,grid),*ends=PAIR(U(start,p),U(end,p));
 const DefinitionExpr *prem=AND(A(poly,c,grid),AND(U(simple,p),AND(A(edges,p,A(edge,B,L(grid))),AND(AND(A(vertex,U(start,p),env),A(vertex,U(end,p),env)),AND(AND(IN(e,boundary),AND(IN(f,boundary),NOT(EQ(e,f)))),AND(A(apart,U(we,p),marks),NOT(A(joined,ends,PAIR(retained,grid)))))))));
 const DefinitionExpr *q=P0(B),*tail=P1(B),*a=P0(P0(tail)),*b=P1(P0(tail)),*r=P0(P1(tail)),*t=P1(P1(tail)),*qe=U(we,q),*re=U(pe,r),*te=U(pe,t);
 const DefinitionExpr *geometry=AND(AND(U(finite,a),AND(U(finite,b),U(finite,qe))),AND(A(apart,a,b),AND(A(apart,a,qe),A(apart,b,qe))));
 const DefinitionExpr *equal=AND(EQ(L(boundary),A(join,a,b)),AND(EQ(re,A(join,a,qe)),EQ(te,A(join,b,qe))));
 const DefinitionExpr *omissions=OR(AND(NOT(IN(L(e),re)),NOT(IN(L(f),te))),AND(NOT(IN(L(f),re)),NOT(IN(L(e),te))));
 const DefinitionExpr *out=AND(A(cut,q,PAIR(L(c),L(grid))),AND(SUBSET(qe,L(U(we,p))),AND(NOT(A(joined,PAIR(U(start,q),U(end,q)),PAIR(L(retained),L(grid)))),AND(AND(A(poly,r,L(grid)),A(poly,t,L(grid))),AND(geometry,AND(equal,omissions))))));
 return E(IMP(prem,EX(out)));
}
JORDAN_LAW("grid-marked-edge-crosscut","A path across the two components of a twice-cut cycle supplies a proper crosscut and replacement cycles omitting different marked edges",grid_marked_edge_crosscut);
