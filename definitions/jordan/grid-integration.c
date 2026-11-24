#include "internal.h"

static Symbol two_path_components_from_bound(DefinitionState *s) {
  Operations o=operations(s);Symbol bound=require_at_most_two_path_components(s),two=require_two_path_components(s),joined=require_path_joined(s);
  const DefinitionExpr *points=AND(IN(P0(R(Y)),R(X)),IN(P1(R(Y)),R(X)));
  return E(IMP(AND(U(bound,R(X)),AND(points,NOT(A(joined,R(Y),R(X))))),R(two)));
}
static Symbol grid_polygon_at_most_two(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),bound=require_at_most_two_path_components(s),comp=require_plane_complement(s),trace=require_polygon_trace(s);
  return E(IMP(R(polygon),U(bound,U(comp,U(trace,R(X))))));
}
static Symbol grid_polygon_jordan_from_bound(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),bound=require_at_most_two_path_components(s),comp=require_plane_complement(s),trace=require_polygon_trace(s),two=require_two_plane_components(s);
  const DefinitionExpr *outside=U(comp,U(trace,R(X)));
  return E(IMP(AND(R(polygon),U(bound,outside)),EX(A(two,L(outside),B))));
}
JORDAN_LAW("two-path-components-from-bound","An upper bound and two unjoined representatives give a covering pair of path components",two_path_components_from_bound);
JORDAN_LAW("grid-polygon-at-most-two","No three polygon-complement points lie in pairwise distinct path components",grid_polygon_at_most_two);
JORDAN_LAW("grid-polygon-jordan-from-bound","The global upper bound completes grid Jordan using the established lower bound",grid_polygon_jordan_from_bound);

/* Retain the actual two sides for local attachment arguments. X=w and
 * Y=(grid,(outer rectangle,inner rectangle)). The inner closed enclosure is
 * strictly inside the outer open frame, as in boundary reachability. */
static Symbol framed_grid_boundary_components(DefinitionState *s) {
  Operations o=operations(s);
  Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),open=require_open_rectangle(s),closed=require_closed_rectangle(s),finite=require_finite(s),reals=require_real_set(s);
  Symbol labels=require_grid_edge_components(s),edge=require_polygon_edge(s),comp=require_plane_complement(s),component=require_path_component(s),succ=require_successor(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *grid=P0(R(Y)),*outer=P0(P1(R(Y))),*inner=P1(P1(R(Y))),*axes[]={P0(grid),P1(grid)},*spans[]={P0(outer),P1(outer)},*conditions[2];
  conditions[0]=AND(U(finite,axes[0]),AND(SUBSET(axes[0],R(reals)),AND(IN(P0(spans[0]),axes[0]),IN(P1(spans[0]),axes[0]))));
  conditions[1]=AND(U(finite,axes[1]),AND(SUBSET(axes[1],R(reals)),AND(IN(P0(spans[1]),axes[1]),IN(P1(spans[1]),axes[1]))));
  const DefinitionExpr *curve=U(trace,R(X)),*inside=A(closed,P0(inner),P1(inner)),*outside=U(comp,curve);
  const DefinitionExpr *given=AND(A(polygon,R(X),grid),AND(AND(conditions[0],conditions[1]),AND(SUBSET(curve,inside),SUBSET(inside,A(open,spans[0],spans[1])))));
  const DefinitionExpr *pair=A(upair,P0(B),P1(B)),*data=PAIR(grid,outside);
  const DefinitionExpr *every=AI(IN(B,L(L(U(succ,WC(R(X)))))),EQ(A(labels,A(edge,L(L(R(X))),B),L(L(data))),L(pair)));
  const DefinitionExpr *cover=AI(IN(B,L(L(outside))),IN(A(component,B,L(L(outside))),L(pair)));
  return E(IMP(given,EX(AND(NOT(EQ(P0(B),P1(B))),AND(every,cover)))));
}
JORDAN_LAW("framed-grid-boundary-components","A framed polygon has two distinct boundary components, labeling every edge and covering all complementary components",framed_grid_boundary_components);

static Symbol grid_polygon_restrict(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),vertex=require_grid_vertex(s),range=require_function_image(s);
  const DefinitionExpr *old=P0(R(Y)),*mesh=P1(R(Y));
  const DefinitionExpr *axes=AND(SUBSET(P0(mesh),P0(old)),SUBSET(P1(mesh),P1(old)));
  const DefinitionExpr *vertices=AI(IN(B,L(U(range,R(X)))),A(vertex,B,L(mesh)));
  return E(IMP(AND(A(polygon,R(X),old),AND(axes,vertices)),A(polygon,R(X),mesh)));
}
JORDAN_LAW("grid-polygon-restrict","A grid restriction preserving all polygon vertices preserves every original edge",grid_polygon_restrict);

/* The common mesh is built from BOTH vertex images, not independently from
 * either polygon. No vertex insertion, graph refinement or index change. */
static Symbol two_polygons_common_grid(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),range=require_function_image(s),coordinates=require_coordinate_grid(s),join=definition_symbol(s,"set.Union2"),finite=require_finite(s),reals=require_real_set(s);
  const DefinitionExpr *cloud=A(join,U(range,(V0)),U(range,(V1))),*mesh=U(coordinates,cloud);
  const DefinitionExpr *types=AND(AND(U(finite,P0(mesh)),U(finite,P1(mesh))),AND(SUBSET(P0(mesh),R(reals)),SUBSET(P1(mesh),R(reals))));
  return E(IMP(AND(A(polygon,V0,R(Y)),A(polygon,V1,R(Y))),AND(types,AND(A(polygon,V0,mesh),A(polygon,V1,mesh)))));
}
JORDAN_LAW("two-polygons-common-grid","Two polygons on one grid share a finite real coordinate grid with their original vertex lists",two_polygons_common_grid);
