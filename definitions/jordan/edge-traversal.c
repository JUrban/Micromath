#include "internal.h"
#include "edge-sets.h"
#include "edge-traversal.h"

static Symbol grid_edge_family(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),trace=require_axis_trace(s);
  return E(AI(IN(B,L(R(X))),EA(A(edge,B,L(L(R(Y)))),EQ(L(B),A(trace,P0(B),P1(B))))));
}
GET(require_grid_edge_family,"gridEdgeFamilyC",2,grid_edge_family)
static Symbol grid_edge_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),trace=require_axis_trace(s);
  return E(CHOOSE(AND(A(edge,B,L(R(Y))),EQ(L(R(X)),A(trace,P0(B),P1(B))))));
}
GET(require_grid_edge_endpoints,"gridEdgeEndpointsC",2,grid_edge_endpoints)
static Symbol grid_edge_vertices(DefinitionState *s) {
  Operations o=operations(s);Symbol ends=require_grid_edge_endpoints(s),image=definition_symbol(s,"set.Image"),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *p=A(ends,B,L(R(Y)));
  return E(A(join,A(image,R(X),P0(p)),A(image,R(X),P1(p))));
}
GET(require_grid_edge_vertices,"gridEdgeVerticesC",2,grid_edge_vertices)
static Symbol edge_family_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *q=P0(B),*e=P1(B);
  const DefinitionExpr *adjacent=AND(AND(IN(q,L(B)),IN(e,L(L(R(X))))),NOT(A(disjoint,q,e)));
  const DefinitionExpr *closed=AI(adjacent,IN(e,L(B)));
  return E(AI(AND(SUBSET(B,L(R(X))),AND(NOT(EQ(B,ZERO)),closed)),EQ(B,L(R(X)))));
}
GET(require_edge_family_connected,"edgeFamilyConnectedC",1,edge_family_connected)
static Symbol grid_edge_degree_two(DefinitionState *s) {
  Operations o=operations(s);Symbol vertex=require_grid_vertex(s),star=require_edge_star(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *at=A(star,L(R(X)),B),*witness=AND(NOT(EQ(P0(B),P1(B))),EQ(L(at),A(upair,P0(B),P1(B))));
  return E(AI(AND(A(vertex,B,L(R(Y))),NOT(EQ(at,ZERO))),EX(witness)));
}
GET(require_grid_edge_degree_two,"gridEdgeDegreeTwoC",2,grid_edge_degree_two)
static Symbol grid_edge_cycle(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),family=require_grid_edge_family(s),connected=require_edge_family_connected(s),degree=require_grid_edge_degree_two(s);
  return E(AND(U(finite,R(X)),AND(NOT(EQ(R(X),ZERO)),AND(R(family),AND(U(connected,R(X)),R(degree))))));
}
GET(require_grid_edge_cycle,"gridEdgeCycleC",2,grid_edge_cycle)

/* Geometric support reflects inclusion only for elementary edges on the SAME
 * grid. It is false for arbitrary segments (one long edge can be subdivided). */
static Symbol grid_edge_interior_nonempty(DefinitionState *s) {
  Operations o=operations(s);
  return E(IMP(R(require_grid_edge(s)),NOT(EQ(U(require_grid_edge_interior(s),R(X)),ZERO))));
}
static Symbol same_edge_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),same=require_same_grid_edge(s),trace=require_axis_trace(s);
  return E(IMP(AND(A(edge,V0,R(Y)),A(same,V0,V1)),EQ(A(trace,P0(V0),P1(V0)),A(trace,P0(V1),P1(V1)))));
}
static Symbol grid_edge_support_reflection(DefinitionState *s) {
  Operations o=operations(s);Symbol family=require_grid_edge_family(s),big=definition_symbol(s,"set.Bigunion");
  return E(IMP(AND(AND(A(family,V0,R(Y)),A(family,V1,R(Y))),SUBSET(U(big,V0),U(big,V1))),SUBSET(V0,V1)));
}
JORDAN_LAW("grid-edge-interior-nonempty","An elementary grid edge has a nonempty open interior",grid_edge_interior_nonempty);
JORDAN_LAW("same-edge-trace","Equal unoriented elementary edges have equal geometric traces",same_edge_trace);
JORDAN_LAW("grid-edge-support-reflection","Containment of geometric supports reflects containment of elementary edge families on one grid",grid_edge_support_reflection);
static Symbol grid_edge_support_equality(DefinitionState *s) {
  Operations o=operations(s);Symbol family=require_grid_edge_family(s),big=definition_symbol(s,"set.Bigunion");
  return E(IMP(AND(AND(A(family,V0,R(Y)),A(family,V1,R(Y))),EQ(U(big,V0),U(big,V1))),EQ(V0,V1)));
}
JORDAN_LAW("grid-edge-support-equality","Equal geometric supports identify elementary edge families on the same grid",grid_edge_support_equality);
/* Intersections at vertices do not count as common elementary edges. */
static Symbol grid_edge_families_apart(DefinitionState *s) {
  Operations o=operations(s);Symbol family=require_grid_edge_family(s),vertex=require_grid_vertex(s),big=definition_symbol(s,"set.Bigunion"),meet=require_intersection(s),upair=definition_symbol(s,"set.Upair"),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *grid=P0(R(Y)),*u=P0(P1(R(Y))),*v=P1(P1(R(Y)));
  const DefinitionExpr *families=AND(A(family,V0,grid),A(family,V1,grid)),*vertices=AND(A(vertex,u,grid),A(vertex,v,grid));
  return E(IMP(AND(families,AND(vertices,SUBSET(A(meet,U(big,V0),U(big,V1)),A(upair,u,v)))),A(disjoint,V0,V1)));
}
JORDAN_LAW("grid-edge-families-apart","Elementary edge families whose supports meet only at two grid vertices have no common edges",grid_edge_families_apart);
static Symbol grid_edge_family_union(DefinitionState *s) {
  Operations o=operations(s);Symbol family=require_grid_edge_family(s),join=definition_symbol(s,"set.Union2");
  return E(IMP(AND(A(family,V0,R(Y)),A(family,V1,R(Y))),A(family,A(join,V0,V1),R(Y))));
}
static Symbol walk_edge_family(DefinitionState *s) {
  Operations o=operations(s);Symbol edges=require_walk_edges(s),edge=require_grid_edge(s),family=require_grid_edge_family(s),es=require_walk_edge_set(s);
  return E(IMP(AND(U(require_natural(s),WC(R(X))),A(edges,R(X),A(edge,B,L(R(Y))))),A(family,U(es,R(X)),R(Y))));
}
JORDAN_LAW("grid-edge-family-union","The union of two elementary edge families on one grid is elementary",grid_edge_family_union);
JORDAN_LAW("walk-edge-family","The geometric edges of a grid walk form an elementary edge family",walk_edge_family);

static Symbol grid_edge_endpoints_selected(DefinitionState *s) {
  Operations o=operations(s);Symbol family=require_grid_edge_family(s),ends=require_grid_edge_endpoints(s),edge=require_grid_edge(s),trace=require_axis_trace(s);
  const DefinitionExpr *grid=P0(R(Y)),*e=P1(R(Y)),*p=A(ends,e,grid);
  return E(IMP(AND(A(family,R(X),grid),IN(e,R(X))),AND(A(edge,p,grid),EQ(e,A(trace,P0(p),P1(p))))));
}
static Symbol grid_edge_vertices_finite(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),vertices=require_grid_edge_vertices(s);
  return E(IMP(U(finite,R(X)),U(finite,R(vertices))));
}
static Symbol grid_edge_vertices_member(DefinitionState *s) {
  Operations o=operations(s);Symbol family=require_grid_edge_family(s),vertices=require_grid_edge_vertices(s),big=definition_symbol(s,"set.Bigunion"),vertex=require_grid_vertex(s);
  const DefinitionExpr *grid=P0(R(Y)),*z=P1(R(Y));
  return E(IMP(A(family,R(X),grid),EQ(IN(z,A(vertices,R(X),grid)),AND(A(vertex,z,grid),IN(z,U(big,R(X)))))));
}
static Symbol polygon_edge_family(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),family=require_grid_edge_family(s),edges=require_polygon_edge_set(s);
  return E(IMP(R(polygon),A(family,U(edges,R(X)),R(Y))));
}
static Symbol grid_edge_path(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),trace=require_axis_trace(s);
  const DefinitionExpr *predicate=AND(A(edge,B,L(P1(R(Y)))),IN(A(trace,P0(B),P1(B)),L(P0(R(Y)))));
  return E(AND(U(simple,R(X)),AND(NOT(EQ(WC(R(X)),ZERO)),A(edges,R(X),predicate))));
}
GET(require_grid_edge_path,"gridEdgePathC",2,grid_edge_path)
static Symbol grid_edge_path_append(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_grid_edge_path(s),end=require_walk_end(s),append=require_append_walk(s),range=require_function_image(s),edge=require_grid_edge(s),trace=require_axis_trace(s);
  const DefinitionExpr *w=V0,*z=V1,*pair=PAIR(U(end,w),z),*step=AND(A(edge,pair,P1(R(Y))),IN(A(trace,U(end,w),z),P0(R(Y))));
  return E(IMP(AND(A(path,w,R(Y)),AND(step,NOT(IN(z,U(range,(w)))))),A(path,A(append,w,z),R(Y))));
}
static Symbol grid_edge_maximal_path(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_grid_edge_path(s),finite=require_finite(s),family=require_grid_edge_family(s),end=require_walk_end(s),range=require_function_image(s),edge=require_grid_edge(s),trace=require_axis_trace(s);
  const DefinitionExpr *pathP=A(path,B,PAIR(L(R(X)),L(R(Y)))),*w=L(B),*grid=L(L(R(Y))),*es=L(L(R(X)));
  const DefinitionExpr *step=AND(A(edge,PAIR(U(end,w),B),grid),IN(A(trace,U(end,w),B),es));
  return E(IMP(AND(U(finite,R(X)),AND(R(family),EX(pathP))),EA(pathP,AI(step,IN(B,U(range,(w)))))));
}
JORDAN_LAW("grid-edge-path-append","A fresh endpoint extends a nonzero simple path in an elementary edge family",grid_edge_path_append);
JORDAN_LAW("grid-edge-maximal-path","A finite edge family admitting a path has one whose end has no fresh neighbor",grid_edge_maximal_path);
static Symbol grid_edge_cycle_traversal(DefinitionState *s) {
  Operations o=operations(s);Symbol cycle=require_grid_edge_cycle(s),polygon=require_grid_polygon(s),edges=require_polygon_edge_set(s);
  return E(IMP(R(cycle),EA(A(polygon,B,L(R(Y))),EQ(L(R(X)),U(edges,B)))));
}
static Symbol polygon_edge_cycle(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),cycle=require_grid_edge_cycle(s),edges=require_polygon_edge_set(s);
  return E(IMP(R(polygon),A(cycle,U(edges,R(X)),R(Y))));
}
static Symbol structural_edge_set_jordan(DefinitionState *s) {
  Operations o=operations(s);Symbol cycle=require_grid_edge_cycle(s),comp=require_plane_complement(s),big=definition_symbol(s,"set.Bigunion"),two=require_two_plane_components(s);
  return E(IMP(R(cycle),EX(A(two,U(comp,U(big,L(R(X)))),B))));
}
JORDAN_LAW("grid-edge-endpoints-selected","Choose actual elementary endpoints of a member of a grid edge family",grid_edge_endpoints_selected);
JORDAN_LAW("grid-edge-vertices-finite","The endpoint carrier of a finite edge family is finite",grid_edge_vertices_finite);
JORDAN_LAW("grid-edge-vertices-member","The finite endpoint carrier is exactly the grid vertices in the geometric support",grid_edge_vertices_member);
JORDAN_LAW("polygon-edge-family","A polygon edge image is an elementary edge family on its grid",polygon_edge_family);
JORDAN_LAW("grid-edge-cycle-traversal","A nonempty finite connected degree-two grid edge family has a polygon traversal",grid_edge_cycle_traversal);
JORDAN_LAW("polygon-edge-cycle","A grid polygon gives a finite connected degree-two edge family",polygon_edge_cycle);
JORDAN_LAW("structural-edge-set-jordan","A nonempty finite connected degree-two grid edge family separates the plane into exactly two components",structural_edge_set_jordan);

static Symbol grid_edge_path_exists(DefinitionState *s) {
  Operations o=operations(s);Symbol family=require_grid_edge_family(s),path=require_grid_edge_path(s);
  return E(IMP(AND(R(family),NOT(EQ(R(X),ZERO))),EX(A(path,B,PAIR(L(R(X)),L(R(Y)))))));
}
JORDAN_LAW("grid-edge-path-exists","A nonempty elementary edge family admits a nonzero simple path",grid_edge_path_exists);

static Symbol grid_edge_star_neighbor(DefinitionState *s) {
  Operations o=operations(s);Symbol family=require_grid_edge_family(s),vertex=require_grid_vertex(s),star=require_edge_star(s),edge=require_grid_edge(s),trace=require_axis_trace(s);
  const DefinitionExpr *es=V0,*v=V1,*grid=P0(R(Y)),*e=P1(R(Y));
  const DefinitionExpr *given=AND(A(family,es,grid),AND(A(vertex,v,grid),IN(e,A(star,es,v))));
  return E(IMP(given,EA(A(edge,PAIR(L(v),B),L(grid)),EQ(L(e),A(trace,L(v),B)))));
}
JORDAN_LAW("grid-edge-star-neighbor","Every incident elementary edge has a neighboring endpoint in the chosen orientation",grid_edge_star_neighbor);

static Symbol grid_edge_star_other(DefinitionState *s) {
  Operations o=operations(s);Symbol degree=require_grid_edge_degree_two(s),vertex=require_grid_vertex(s),star=require_edge_star(s);
  const DefinitionExpr *es=V0,*v=V1,*grid=P0(R(Y)),*e=P1(R(Y)),*incident=A(star,es,v);
  return E(IMP(AND(A(degree,es,grid),AND(A(vertex,v,grid),IN(e,incident))),EA(IN(B,L(incident)),NOT(EQ(B,L(e))))));
}
JORDAN_LAW("grid-edge-star-other","At a degree-two vertex an incident edge has a distinct incident partner",grid_edge_star_other);

static Symbol grid_edge_path_cycle_suffix(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_grid_edge_path(s),apply=require_graph_apply(s),end=require_walk_end(s),edge=require_grid_edge(s),trace=require_axis_trace(s),polygon=require_grid_polygon(s),edges=require_polygon_edge_set(s),big=definition_symbol(s,"set.Bigunion");
  const DefinitionExpr *env=P0(R(Y)),*i=P1(R(Y)),*es=P0(env),*grid=P1(env),*z=A(apply,R(X),i);
  const DefinitionExpr *closing=AND(A(edge,PAIR(U(end,R(X)),z),grid),IN(A(trace,U(end,R(X)),z),es));
  return E(IMP(AND(A(path,R(X),env),AND(IN(i,U(big,WC(R(X)))),closing)),EA(A(polygon,B,L(grid)),SUBSET(U(edges,B),L(es)))));
}
JORDAN_LAW("grid-edge-path-cycle-suffix","An endpoint chord skipping the previous vertex cuts off a simple grid cycle inside the family",grid_edge_path_cycle_suffix);

static Symbol grid_edge_path_other_end(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_grid_edge_path(s),family=require_grid_edge_family(s),degree=require_grid_edge_degree_two(s),end=require_walk_end(s),apply=require_graph_apply(s),big=definition_symbol(s,"set.Bigunion"),edge=require_grid_edge(s),trace=require_axis_trace(s);
  const DefinitionExpr *es=P0(R(Y)),*grid=P1(R(Y)),*prev=A(apply,R(X),U(big,WC(R(X))));
  const DefinitionExpr *given=AND(R(path),AND(A(family,es,grid),A(degree,es,grid)));
  return E(IMP(given,EA(A(edge,PAIR(L(U(end,R(X))),B),L(grid)),AND(IN(A(trace,L(U(end,R(X))),B),L(es)),NOT(EQ(B,L(prev)))))));
}
JORDAN_LAW("grid-edge-path-other-end","A path endpoint in a degree-two family has a neighboring vertex other than its predecessor",grid_edge_path_other_end);
static Symbol grid_edge_cycle_contained(DefinitionState *s) {
  Operations o=operations(s);Symbol cycle=require_grid_edge_cycle(s),polygon=require_grid_polygon(s),edges=require_polygon_edge_set(s);
  return E(IMP(R(cycle),EA(A(polygon,B,L(R(Y))),SUBSET(U(edges,B),L(R(X))))));
}
JORDAN_LAW("grid-edge-cycle-contained","A finite nonempty degree-two grid edge family contains a simple grid polygon",grid_edge_cycle_contained);

static Symbol grid_edge_trace_equality(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),axis=require_axis_trace(s),same=require_same_grid_edge(s);
  const DefinitionExpr *a=V0,*b=V1;
  return E(IMP(AND(AND(A(edge,a,R(Y)),A(edge,b,R(Y))),EQ(A(axis,P0(a),P1(a)),A(axis,P0(b),P1(b)))),A(same,a,b)));
}
JORDAN_LAW("grid-edge-trace-equality","Equal elementary edge traces identify their unordered endpoints",grid_edge_trace_equality);

static Symbol polygon_edge_trace_injective(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_edge_trace(s),succ=require_successor(s);
  const DefinitionExpr *grid=P0(R(Y)),*i=P0(P1(R(Y))),*j=P1(P1(R(Y))),*domain=U(succ,WC(R(X)));
  return E(IMP(AND(A(polygon,R(X),grid),AND(IN(i,domain),IN(j,domain))),IMP(EQ(A(trace,R(X),i),A(trace,R(X),j)),EQ(i,j))));
}
JORDAN_LAW("polygon-edge-trace-injective","Distinct cyclic polygon edges remain distinct when represented as geometric sets",polygon_edge_trace_injective);

static Symbol polygon_star_at_index(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),succ=require_successor(s),apply=require_graph_apply(s),edges=require_polygon_edge_set(s),star=require_edge_star(s),trace=require_polygon_edge_trace(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *grid=P0(R(Y)),*k=P1(R(Y)),*domain=U(succ,WC(R(X))),*a=A(trace,L(R(X)),B),*b=L(A(trace,R(X),k));
  const DefinitionExpr *incident=A(star,U(edges,R(X)),A(apply,R(X),k));
  return E(IMP(AND(A(polygon,R(X),grid),IN(k,domain)),EA(IN(B,L(domain)),AND(NOT(EQ(a,b)),EQ(L(incident),A(upair,a,b))))));
}
JORDAN_LAW("polygon-star-at-index","At each polygon vertex its geometric edge star is exactly two distinct incident edges",polygon_star_at_index);

static Symbol polygon_support_grid_index(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),vertex=require_grid_vertex(s),edges=require_polygon_edge_set(s),big=definition_symbol(s,"set.Bigunion"),succ=require_successor(s),apply=require_graph_apply(s);
  const DefinitionExpr *grid=P0(R(Y)),*v=P1(R(Y));
  return E(IMP(AND(A(polygon,R(X),grid),AND(A(vertex,v,grid),IN(v,U(big,U(edges,R(X)))))),EA(IN(B,L(U(succ,WC(R(X))))),EQ(L(v),A(apply,L(R(X)),B)))));
}
static Symbol polygon_edge_degree_two(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),degree=require_grid_edge_degree_two(s),edges=require_polygon_edge_set(s);
  return E(IMP(R(polygon),A(degree,U(edges,R(X)),R(Y))));
}
JORDAN_LAW("polygon-support-grid-index","Every grid vertex in a polygon support occurs in its vertex list",polygon_support_grid_index);
JORDAN_LAW("polygon-edge-degree-two","The geometric edge family of a grid polygon has degree two",polygon_edge_degree_two);

static Symbol grid_edge_degree_two_substar(DefinitionState *s) {
  Operations o=operations(s);Symbol degree=require_grid_edge_degree_two(s),vertex=require_grid_vertex(s),star=require_edge_star(s);
  const DefinitionExpr *a=V0,*b=V1,*grid=P0(R(Y)),*v=P1(R(Y)),*sa=A(star,a,v);
  return E(IMP(AND(SUBSET(a,b),AND(A(degree,a,grid),AND(A(degree,b,grid),AND(A(vertex,v,grid),NOT(EQ(sa,ZERO)))))),EQ(sa,A(star,b,v))));
}
static Symbol grid_edge_degree_two_local(DefinitionState *s) {
  Operations o=operations(s);Symbol degree=require_grid_edge_degree_two(s),vertex=require_grid_vertex(s),star=require_edge_star(s);
  const DefinitionExpr *a=V0,*b=V1,*grid=P0(R(Y)),*v=P1(R(Y)),*sa=A(star,a,v),*sb=A(star,b,v);
  return E(IMP(AND(SUBSET(sa,sb),AND(A(degree,a,grid),AND(A(degree,b,grid),AND(A(vertex,v,grid),NOT(EQ(sa,ZERO)))))),EQ(sa,sb)));
}
JORDAN_LAW("grid-edge-degree-two-local","Local inclusion of two degree-two stars suffices for equality",grid_edge_degree_two_local);
static Symbol grid_edge_common_vertex(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),vertex=require_grid_vertex(s),axis=require_axis_trace(s),dis=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a=A(axis,P0(V0),P1(V0)),*b=A(axis,P0(V1),P1(V1));
  return E(IMP(AND(AND(A(edge,V0,R(Y)),A(edge,V1,R(Y))),NOT(A(dis,a,b))),EA(A(vertex,B,L(R(Y))),AND(IN(B,L(a)),IN(B,L(b))))));
}
JORDAN_LAW("grid-edge-degree-two-substar","Nested degree-two edge families have identical stars wherever the smaller one is incident",grid_edge_degree_two_substar);
JORDAN_LAW("grid-edge-common-vertex","Intersecting elementary edges on a common grid share a grid vertex",grid_edge_common_vertex);

static Symbol grid_edge_cycle_saturated(DefinitionState *s) {
  Operations o=operations(s);Symbol cycle=require_grid_edge_cycle(s),polygon=require_grid_polygon(s),edges=require_polygon_edge_set(s);
  const DefinitionExpr *grid=P0(R(Y)),*w=P1(R(Y)),*family=U(edges,w);
  return E(IMP(AND(A(cycle,R(X),grid),AND(A(polygon,w,grid),SUBSET(family,R(X)))),EQ(family,R(X))));
}
JORDAN_LAW("grid-edge-cycle-saturated","A polygon contained in a connected degree-two grid edge family exhausts that family",grid_edge_cycle_saturated);

static Symbol polygon_edge_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),edges=require_polygon_edge_set(s),connected=require_edge_family_connected(s);
  return E(IMP(R(polygon),U(connected,U(edges,R(X)))));
}
JORDAN_LAW("polygon-edge-connected","The geometric edge family of a polygon is connected by edge intersections",polygon_edge_connected);

/* X=(A,(B,D)), Y=(G,v). No global A subset B requirement: added
 * edges D are allowed anywhere except at the vertex being compared. */
static Symbol grid_edge_degree_two_away(DefinitionState *s) {
  Operations o=operations(s);Symbol degree=require_grid_edge_degree_two(s),vertex=require_grid_vertex(s),star=require_edge_star(s),join=definition_symbol(s,"set.Union2"),big=definition_symbol(s,"set.Bigunion");
  const DefinitionExpr *a=V0,*b=P0(V1),*d=P1(V1),*grid=P0(R(Y)),*v=P1(R(Y)),*sa=A(star,a,v);
  const DefinitionExpr *given=AND(SUBSET(a,A(join,b,d)),AND(A(degree,a,grid),AND(A(degree,b,grid),AND(A(vertex,v,grid),AND(NOT(EQ(sa,ZERO)),NOT(IN(v,U(big,d))))))));
  return E(IMP(given,EQ(sa,A(star,b,v))));
}
JORDAN_LAW("grid-edge-degree-two-away","Two degree-two families have the same local star when the extra edges avoid the vertex",grid_edge_degree_two_away);

/* Unlike degree two, this condition permits branches. Quantify the incident
 * vertex and selected edge together; geometric interior points are excluded. */
static Symbol grid_edge_no_leaves(DefinitionState *s) {
  Operations o=operations(s);Symbol vertex=require_grid_vertex(s),star=require_edge_star(s);
  const DefinitionExpr *v=P0(B),*e=P1(B),*incident=A(star,L(R(X)),v);
  return E(AI(AND(A(vertex,v,L(R(Y))),IN(e,incident)),EA(IN(B,L(incident)),NOT(EQ(B,L(e))))));
}
GET(require_grid_edge_no_leaves,"gridEdgeNoLeavesC",2,grid_edge_no_leaves)
static Symbol grid_edge_no_leaves_star_other(DefinitionState *s) {
  Operations o=operations(s);Symbol degree=require_grid_edge_no_leaves(s),vertex=require_grid_vertex(s),star=require_edge_star(s);
  const DefinitionExpr *es=V0,*v=V1,*grid=P0(R(Y)),*e=P1(R(Y)),*incident=A(star,es,v);
  return E(IMP(AND(A(degree,es,grid),AND(A(vertex,v,grid),IN(e,incident))),EA(IN(B,L(incident)),NOT(EQ(B,L(e))))));
}
static Symbol grid_edge_degree_two_no_leaves(DefinitionState *s) {
  Operations o=operations(s);return E(IMP(R(require_grid_edge_degree_two(s)),R(require_grid_edge_no_leaves(s))));
}
static Symbol grid_edge_no_leaves_other_end(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_grid_edge_path(s),family=require_grid_edge_family(s),degree=require_grid_edge_no_leaves(s),end=require_walk_end(s),apply=require_graph_apply(s),big=definition_symbol(s,"set.Bigunion"),edge=require_grid_edge(s),trace=require_axis_trace(s);
  const DefinitionExpr *es=P0(R(Y)),*grid=P1(R(Y)),*prev=A(apply,R(X),U(big,WC(R(X))));
  const DefinitionExpr *given=AND(R(path),AND(A(family,es,grid),A(degree,es,grid)));
  return E(IMP(given,EA(A(edge,PAIR(L(U(end,R(X))),B),L(grid)),AND(IN(A(trace,L(U(end,R(X))),B),L(es)),NOT(EQ(B,L(prev)))))));
}

static Symbol grid_edge_no_leaves_cycle(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),family=require_grid_edge_family(s),degree=require_grid_edge_no_leaves(s),polygon=require_grid_polygon(s),edges=require_polygon_edge_set(s);
  const DefinitionExpr *given=AND(U(finite,R(X)),AND(NOT(EQ(R(X),ZERO)),AND(R(family),R(degree))));
  return E(IMP(given,EA(A(polygon,B,L(R(Y))),SUBSET(U(edges,B),L(R(X))))));
}
JORDAN_LAW("grid-edge-no-leaves-star-other","At a grid vertex of a family without leaves every incident edge has a distinct partner",grid_edge_no_leaves_star_other);
JORDAN_LAW("grid-edge-degree-two-no-leaves","A degree-two grid family has no leaves",grid_edge_degree_two_no_leaves);
JORDAN_LAW("grid-edge-no-leaves-other-end","A path endpoint in a grid family without leaves has a neighbor other than its predecessor",grid_edge_no_leaves_other_end);
JORDAN_LAW("grid-edge-no-leaves-cycle","Every nonempty finite elementary grid family without leaves contains a simple grid polygon",grid_edge_no_leaves_cycle);
static Symbol grid_family_support_complex(DefinitionState *s) {
  Operations o=operations(s);return E(IMP(R(require_grid_edge_family(s)),SUBSET(U(definition_symbol(s,"set.Bigunion"),R(X)),R(require_complex_set(s)))));
}
JORDAN_LAW("grid-family-support-complex","Every point in the support of a grid edge family is a complex number",grid_family_support_complex);

static Symbol grid_family_support_compact(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s),finite=require_finite(s),family=require_grid_edge_family(s),big=definition_symbol(s,"set.Bigunion");
  return E(IMP(AND(U(finite,R(X)),A(family,R(X),R(Y))),U(compact,U(big,R(X)))));
}
JORDAN_LAW("grid-family-support-compact","The support of a finite grid-edge family is compact",grid_family_support_compact);
