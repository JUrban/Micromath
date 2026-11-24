#include "grid.h"
#include "reals.h"
#include "plane-topology.h"
#include "rectilinear.h"
#include "functions.h"
#include "auxiliary.h"
#include "complex.h"
#include "universes.h"
#include "arithmetic.h"
#include "cardinals.h"
#include "number-expressions.h"
#define WC(w) U(require_walk_count(s),w)
#define GET(fn,name,body) \
Symbol fn(DefinitionState *s) { \
  definition_require_universe(s); \
  static const DefinitionRecipe r={"definition.grid." name ".v2",name,2,0,body,NULL}; \
  return definition_require(s,&r); \
}
static Symbol next_coordinate(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),lt=require_real_less(s);
  const DefinitionExpr *a=R(o.p0),*b=R(o.p1);
  return E(AND(AND(U(real,a),U(real,b)),AND(AND(IN(a,R(Y)),IN(b,R(Y))),AND(A(lt,a,b),AI(IN(B,L(R(Y))),NOT(AND(A(lt,L(a),B),A(lt,B,L(b)))))))));
}
GET(require_next_coordinate,"nextCoordinateR",next_coordinate)
static Symbol grid_neighbor(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s);
  return E(OR(R(next),A(next,PAIR(R(o.p1),R(o.p0)),R(Y))));
}
GET(require_grid_neighbor,"gridNeighborR",grid_neighbor)
static Symbol grid_vertex(DefinitionState *s) {
  Operations o=operations(s);Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),complexes=require_complex_set(s);
  return E(AND(IN(R(X),R(complexes)),AND(IN(R(re),P0(R(Y))),IN(R(im),P1(R(Y))))));
}
GET(require_grid_vertex,"gridVertexC",grid_vertex)
static Symbol grid_edge(DefinitionState *s) {
  Operations o=operations(s);Symbol neighbors=require_grid_neighbor(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),complexes=require_complex_set(s);
  const DefinitionExpr *p=R(o.p0),*q=R(o.p1),*a=P0(R(Y)),*b=P1(R(Y));
  const DefinitionExpr *rp=U(re,p),*rq=U(re,q),*ip=U(im,p),*iq=U(im,q);
  const DefinitionExpr *vertical=AND(EQ(rp,rq),AND(IN(rp,a),A(neighbors,PAIR(ip,iq),b)));
  const DefinitionExpr *horizontal=AND(EQ(ip,iq),AND(IN(ip,b),A(neighbors,PAIR(rp,rq),a)));
  return E(AND(AND(IN(p,R(complexes)),IN(q,R(complexes))),OR(vertical,horizontal)));
}
GET(require_grid_edge,"gridEdgeC",grid_edge)

static Symbol upper_coordinates(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),lt=require_real_less(s);
  return E(SELECT(R(Y),A(lt,L(R(X)),B)));
}
GET(require_upper_coordinates,"upperCoordinatesR",upper_coordinates)
static Symbol following_coordinate(DefinitionState *s) {
  Symbol upper=require_upper_coordinates(s),minimum=require_real_set_minimum(s);
  return E(U(minimum,R(upper)));
}
GET(require_following_coordinate,"followingCoordinateR",following_coordinate)

static Symbol coordinate_walk(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_rectilinear_walk(s),edges=require_walk_edges(s),next=require_next_coordinate(s),range=require_function_image(s),reals=require_real_set(s);
  return E(AND(U(walk,R(X)),AND(SUBSET(R(Y),R(reals)),AND(SUBSET(U(range,R(X)),R(Y)),A(edges,R(X),A(next,B,L(R(Y))))))));
}
GET(require_coordinate_walk,"coordinateWalkR",coordinate_walk)

static Symbol advance_coordinate_walk(DefinitionState *s) {
  Symbol append=require_append_walk(s),end=require_walk_end(s),following=require_following_coordinate(s);
  return E(A(append,R(X),A(following,U(end,R(X)),R(Y))));
}
GET(require_advance_coordinate_walk,"advanceCoordinateWalkR",advance_coordinate_walk)

/* The coordinate grid spanned by an arbitrary point set. */
static Symbol coordinate_grid(DefinitionState *s) {
  Operations o=operations(s);Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),image=definition_symbol(s,"set.Image");
  return E(PAIR(A(image,R(X),U(re,B)),A(image,R(X),U(im,B))));
}
Symbol require_coordinate_grid(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.grid.coordinateGridC.v2","coordinateGridC",1,0,coordinate_grid,NULL};
  return definition_require(s,&r);
}

static Symbol walk_family_vertices(DefinitionState *s) {
  Operations o=operations(s);Symbol range=require_function_image(s),iunion=definition_symbol(s,"set.Iunion");
  return E(A(iunion,R(X),U(range,B)));
}
Symbol require_walk_family_vertices(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.grid.walkFamilyVertices.v2","walkFamilyVertices",1,0,walk_family_vertices,NULL};
  return definition_require(s,&r);
}

/* A simple open walk plus a separate closing edge.  The last vertex is not
 * duplicated in the stored graph; length at least two excludes one-edge
 * backtracking as a polygon. */
static Symbol grid_polygon(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),start=require_walk_start(s),end=require_walk_end(s);
  return E(AND(U(simple,R(X)),AND(A(edges,R(X),A(edge,B,L(R(Y)))),AND(A(edge,PAIR(R(end),R(start)),R(Y)),IN(ONE,WC(R(X)))))));
}
GET(require_grid_polygon,"gridPolygonC",grid_polygon)
static Symbol polygon_trace(DefinitionState *s) {
  Symbol trace=require_walk_trace(s),axis=require_axis_trace(s),start=require_walk_start(s),end=require_walk_end(s),join=definition_symbol(s,"set.Union2");
  return E(A(join,R(trace),A(axis,R(end),R(start))));
}
Symbol require_polygon_trace(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.grid.polygonTraceC.v2","polygonTraceC",1,0,polygon_trace,NULL};
  return definition_require(s,&r);
}

/* Grid lines include all complex points having at least one grid coordinate. */
static Symbol grid_lines(DefinitionState *s) {
  Operations o=operations(s);Symbol complexes=require_complex_set(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),select=require_select(s);
  return E(SELECT(R(complexes),OR(IN(U(re,B),L(R(o.p0))),IN(U(im,B),L(R(o.p1))))));
}
Symbol require_grid_lines(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.grid.gridLinesC.v2","gridLinesC",1,0,grid_lines,NULL};
  return definition_require(s,&r);
}
static Symbol grid_cell(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s);
  return E(AND(A(next,R(o.p0),P0(R(Y))),A(next,R(o.p1),P1(R(Y)))));
}
GET(require_grid_cell,"gridCellC",grid_cell)

/* Endpoint pairs represent undirected edges; no pair surjectivity is used. */
static Symbol same_edge(DefinitionState *s) {
  Operations o=operations(s);
  return E(OR(AND(EQ(R(o.p0),P0(R(Y))),EQ(R(o.p1),P1(R(Y)))),AND(EQ(R(o.p0),P1(R(Y))),EQ(R(o.p1),P0(R(Y))))));
}
GET(require_same_grid_edge,"sameEdgeC",same_edge)
static Symbol edge_interior(DefinitionState *s) {
  Operations o=operations(s);Symbol axis=require_axis_trace(s),upair=definition_symbol(s,"set.Upair"),select=require_select(s);
  return E(SELECT(A(axis,R(o.p0),R(o.p1)),NOT(IN(B,L(A(upair,R(o.p0),R(o.p1)))))));
}
Symbol require_grid_edge_interior(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.grid.edgeInteriorC.v2","edgeInteriorC",1,0,edge_interior,NULL};
  return definition_require(s,&r);
}

/* Omission checks the open walk and its separately stored closing edge. */
static Symbol polygon_omits_edge(DefinitionState *s) {
  Operations o=operations(s);Symbol edges=require_walk_edges(s),same=require_same_grid_edge(s),start=require_walk_start(s),end=require_walk_end(s);
  return E(AND(A(edges,R(X),NOT(A(same,B,L(R(Y))))),NOT(A(same,PAIR(R(end),R(start)),R(Y)))));
}
GET(require_polygon_omits_edge,"polygonOmitsEdgeC",polygon_omits_edge)

/* A chosen interior representative; meaningful when the cell is nonempty. */
static Symbol cell_point(DefinitionState *s) {
  Operations o=operations(s);Symbol rectangle=require_open_rectangle(s);
  return E(CHOOSE(IN(B,L(A(rectangle,R(o.p0),R(o.p1))))));
}
Symbol require_grid_cell_point(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.grid.cellPointC.v2","cellPointC",1,0,cell_point,NULL};
  return definition_require(s,&r);
}

/* Canonical cells across an omitted grid side, in either traversal direction.
   The single witness packs ((a,(b,c)),(d,e)); its coordinates are consecutive. */
static Symbol cell_adjacency_branch(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),polygon=require_grid_polygon(s),omit=require_polygon_omits_edge(s),pair=require_complex_pair(s),same=require_same_grid_edge(s);
  const DefinitionExpr *triple=P0(B),*span=P1(B),*a=P0(triple),*b=P0(P1(triple)),*c=P1(P1(triple)),*d=P0(span),*e=P1(span),*grid=L(P0(R(Y))),*w=L(P1(R(Y)));
  const DefinitionExpr *left=PAIR(a,b),*right=PAIR(b,c),*normal=vertical?P0(grid):P1(grid),*varying=vertical?P1(grid):P0(grid);
  const DefinitionExpr *edge=PAIR(A(pair,vertical?b:d,vertical?d:b),A(pair,vertical?b:e,vertical?e:b));
  const DefinitionExpr *conditions=AND(AND(A(next,left,normal),A(next,right,normal)),A(next,span,varying));
  const DefinitionExpr *cells=PAIR(PAIR(vertical?left:span,vertical?span:left),PAIR(vertical?right:span,vertical?span:right));
  return E(EX(AND(AND(conditions,AND(A(polygon,w,grid),A(omit,w,edge))),A(same,L(R(X)),cells))));
}
static Symbol cell_adjacent(DefinitionState *s) {
  Operations o=operations(s);Symbol horizontal=cell_adjacency_branch(s,false),vertical=cell_adjacency_branch(s,true);
  return E(OR(R(horizontal),R(vertical)));
}
GET(require_grid_cell_adjacent,"cellAdjacentC",cell_adjacent)

/* Explicit pair records: the projection-based predicate alone does not impose
 * pair shape on arbitrary objects. */
static Symbol grid_cells(DefinitionState *s) {
  Operations o=operations(s);Symbol product=definition_symbol(s,"set.CartProd"),select=require_select(s),cell=require_grid_cell(s);
  const DefinitionExpr *horizontal=P0(R(X)),*vertical=P1(R(X));
  const DefinitionExpr *records=A(product,A(product,horizontal,horizontal),A(product,vertical,vertical));
  return E(SELECT(records,A(cell,B,L(R(X)))));
}
Symbol require_grid_cells(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.grid.gridCellsC.v2","gridCellsC",1,0,grid_cells,NULL};
  return definition_require(s,&r);
}

static Symbol cell_record(DefinitionState *s) {
  Operations o=operations(s);
  return E(PAIR(PAIR(P0(P0(R(X))),P1(P0(R(X)))),PAIR(P0(P1(R(X))),P1(P1(R(X))))));
}
Symbol require_grid_cell_record(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.grid.cellRecordC.v2","cellRecordC",1,0,cell_record,NULL};
  return definition_require(s,&r);
}

static Symbol padded_grid(DefinitionState *s) {
  Operations o=operations(s);Symbol join=definition_symbol(s,"set.Union2"),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *h=P0(R(Y)),*v=P1(R(Y));
  return E(PAIR(A(join,P0(R(X)),A(upair,P0(h),P1(h))),A(join,P1(R(X)),A(upair,P0(v),P1(v)))));
}
GET(require_padded_grid,"paddedGridC",padded_grid)

/* Count edges by index, including the separately stored closing edge. */
static Symbol polygon_edge(DefinitionState *s) {
  Operations o=operations(s);Symbol apply=require_graph_apply(s),start=require_walk_start(s),next=require_natural_successor(s),normalize=require_to_nat(s);
  const DefinitionExpr *last=U(normalize,WC(R(X))),*graph=(R(X)),*first=A(apply,graph,R(Y));
  const DefinitionExpr *second=ITE(EQ(R(Y),last),U(start,R(X)),A(apply,graph,U(next,R(Y))));
  return E(PAIR(first,second));
}
GET(require_polygon_edge,"polygonEdgeC",polygon_edge)
static Symbol polygon_edge_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_polygon_edge(s),trace=require_axis_trace(s);
  return E(A(trace,P0(R(edge)),P1(R(edge))));
}
GET(require_polygon_edge_trace,"polygonEdgeTraceC",polygon_edge_trace)
/* Half-open vertical interval: a vertex hit is counted on just one side.
 * Reversing the endpoints leaves this predicate unchanged. */
static Symbol ray_crossing(DefinitionState *s) {
  Operations o=operations(s);Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),le=require_real_le(s),lt=require_real_less(s);
  const DefinitionExpr *a=U(im,V0),*b=U(im,V1),*height=U(im,R(Y)),*x=U(re,V0),*y=U(re,V1);
  const DefinitionExpr *up=AND(A(le,a,height),A(lt,height,b)),*down=AND(A(le,b,height),A(lt,height,a));
  return E(AND(EQ(x,y),AND(A(lt,U(re,R(Y)),x),OR(up,down))));
}
GET(require_ray_crossing,"rayCrossingC",ray_crossing)
/* Contribution of a vertex during a vertical move Y=(oldOrigin,newOrigin). */
static Symbol ray_endpoint_change(DefinitionState *s) {
  Operations o=operations(s);Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),le=require_real_le(s),lt=require_real_less(s);
  return E(AND(A(lt,U(re,P0(R(Y))),U(re,R(X))),AND(A(lt,U(im,P0(R(Y))),U(im,R(X))),A(le,U(im,R(X)),U(im,P1(R(Y)))))));
}
GET(require_ray_endpoint_change,"rayEndpointChangeC",ray_endpoint_change)
static Symbol polygon_endpoint_values(DefinitionState *s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),next=require_natural_successor(s),apply=require_graph_apply(s),delta=require_ray_endpoint_change(s);
  return E(A(graph,U(next,WC(R(X))),A(delta,A(apply,L(R(X)),B),L(R(Y)))));
}
GET(require_polygon_endpoint_values,"polygonEndpointValuesC",polygon_endpoint_values)
static Symbol polygon_crossings(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),next=require_natural_successor(s),edge=require_polygon_edge(s),cross=require_ray_crossing(s);
  return E(SELECT(U(next,WC(R(X))),A(cross,A(edge,L(R(X)),B),L(R(Y)))));
}
GET(require_polygon_crossings,"polygonCrossingsC",polygon_crossings)
static Symbol polygon_parity(DefinitionState *s) {
  Symbol crossings=require_polygon_crossings(s),parity=require_set_parity(s);
  return E(U(parity,R(crossings)));
}
GET(require_polygon_parity,"polygonParityC",polygon_parity)

/* A finite family of traces, omitting one cyclic index; duplicate traces in
 * malformed walks are harmless. The geometric union is a separate name. */
static Symbol polygon_other_edges(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_natural_successor(s),select=require_select(s),image=definition_symbol(s,"set.Image"),trace=require_polygon_edge_trace(s);
  const DefinitionExpr *indices=SELECT(U(next,WC(R(X))),NOT(EQ(B,L(R(Y)))));
  return E(A(image,indices,A(trace,L(R(X)),B)));
}
GET(require_polygon_other_edges,"polygonOtherEdgesC",polygon_other_edges)
static Symbol polygon_other_trace(DefinitionState *s) {
  Symbol family=require_polygon_other_edges(s),join=definition_symbol(s,"set.Bigunion");
  return E(U(join,R(family)));
}
GET(require_polygon_other_trace,"polygonOtherTraceC",polygon_other_trace)
