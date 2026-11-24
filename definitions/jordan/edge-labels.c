#include "internal.h"

/* X is the point; Y=(grid,ambient set). Canonical cells avoid pair eta. */
static Symbol grid_point_components(DefinitionState *s) {
  Operations o=operations(s);
  Symbol cells=require_grid_cells(s),closed=require_closed_rectangle(s),select=require_select(s);
  Symbol image=definition_symbol(s,"set.Image"),point=require_grid_cell_point(s),component=require_path_component(s);
  const DefinitionExpr *selected=SELECT(U(cells,P0(R(Y))),IN(L(R(X)),A(closed,P0(B),P1(B))));
  return E(A(image,selected,A(component,U(point,B),L(P1(R(Y))))));
}
GET(require_grid_point_components,"gridPointComponentsC",2,grid_point_components)

/* Arithmetic coordinate midpoint of the endpoint pair X, also for reversed
 * edges. No selection from a possibly degenerate rectangle is involved. */
static Symbol edge_midpoint(DefinitionState *s) {
  Operations o=operations(s);
  Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),pair=require_complex_pair(s);
  Symbol add=require_real_add(s),mul=require_real_mul(s),inv=require_real_inv(s);
  const DefinitionExpr *half=U(inv,A(add,ONE,ONE));
  const DefinitionExpr *r=A(mul,A(add,U(re,V0),U(re,V1)),half);
  const DefinitionExpr *i=A(mul,A(add,U(im,V0),U(im,V1)),half);
  return E(A(pair,r,i));
}
GET(require_edge_midpoint,"edgeMidpointC",1,edge_midpoint)

static Symbol grid_edge_components(DefinitionState *s) {
  Symbol midpoint=require_edge_midpoint(s),labels=require_grid_point_components(s);
  return E(A(labels,U(midpoint,R(X)),R(Y)));
}
GET(require_grid_edge_components,"gridEdgeComponentsC",2,grid_edge_components)

/* X=polygon, Y=(grid,(point,component label)). */
static Symbol grid_point_label_closure(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),outside=require_plane_complement(s),labels=require_grid_point_components(s),closure=require_plane_closure(s);
  const DefinitionExpr *grid=P0(R(Y)),*p=P0(P1(R(Y))),*k=P1(P1(R(Y))),*ambient=U(outside,U(trace,R(X)));
  return E(IMP(AND(A(polygon,R(X),grid),IN(k,A(labels,p,PAIR(grid,ambient)))),IN(p,U(closure,k))));
}
static Symbol polygon_edge_component_closure(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),outside=require_plane_complement(s),component=require_path_component(s),closure=require_plane_closure(s),mid=require_edge_midpoint(s),edge=require_polygon_edge(s),succ=require_successor(s);
  const DefinitionExpr *grid=P0(R(Y)),*i=P0(P1(R(Y))),*z=P1(P1(R(Y))),*ambient=U(outside,U(trace,R(X)));
  return E(IMP(AND(A(polygon,R(X),grid),AND(IN(i,U(succ,WC(R(X)))),IN(z,ambient))),IN(U(mid,A(edge,R(X),i)),U(closure,A(component,z,ambient)))));
}
JORDAN_LAW("grid-point-label-closure","A point adheres to every adjacent cell component in a grid polygon complement",grid_point_label_closure);
JORDAN_LAW("polygon-edge-component-closure","Every polygon edge midpoint adheres to every complementary component",polygon_edge_component_closure);
/* Two cycles can be compared at an edge of the first without introducing
 * faces of their union. X=(first polygon,second polygon), Y=(grid,((q,z),i)). */
static Symbol polygon_component_trap(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),outside=require_plane_complement(s),component=require_path_component(s),mid=require_edge_midpoint(s),edge=require_polygon_edge(s),succ=require_successor(s);
  const DefinitionExpr *grid=P0(R(Y)),*data=P1(R(Y)),*q=P0(P0(data)),*z=P1(P0(data)),*i=P1(data);
  const DefinitionExpr *a=U(outside,U(trace,V0)),*b=U(outside,U(trace,V1)),*u=A(component,q,a),*v=A(component,z,b),*p=U(mid,A(edge,V0,i));
  const DefinitionExpr *given=AND(AND(A(polygon,V0,grid),A(polygon,V1,grid)),AND(IN(q,a),AND(IN(i,U(succ,WC(V0))),AND(SUBSET(u,b),IN(p,v)))));
  return E(IMP(given,SUBSET(u,v)));
}
JORDAN_LAW("polygon-component-trap","A complementary component avoiding a second cycle is trapped on the side containing an edge midpoint of its boundary",polygon_component_trap);

static Symbol real_midpoint_diagonal(DefinitionState *s) {
  Operations o=operations(s);Symbol add=require_real_add(s),mul=require_real_mul(s),inv=require_real_inv(s),to=require_to_real(s);
  return E(EQ(A(mul,A(add,R(X),R(X)),U(inv,A(add,ONE,ONE))),U(to,R(X))));
}
static Symbol real_midpoint_bounds(DefinitionState *s) {
  Operations o=operations(s);Symbol add=require_real_add(s),mul=require_real_mul(s),inv=require_real_inv(s),lt=require_real_less(s),real=require_real(s);
  const DefinitionExpr *mean=A(mul,A(add,R(X),R(Y)),U(inv,A(add,ONE,ONE)));
  return E(IMP(A(lt,R(X),R(Y)),AND(U(real,mean),AND(A(lt,R(X),mean),A(lt,mean,R(Y))))));
}
static Symbol edge_midpoint_reverse(DefinitionState *s) {
  Operations o=operations(s);Symbol midpoint=require_edge_midpoint(s);
  return E(EQ(U(midpoint,PAIR(V1,V0)),U(midpoint,R(X))));
}
JORDAN_LAW("real-midpoint-diagonal","Averaging an object with itself gives its real normalization",real_midpoint_diagonal);
JORDAN_LAW("real-midpoint-bounds","The arithmetic midpoint lies strictly between ordered endpoints",real_midpoint_bounds);
JORDAN_LAW("edge-midpoint-reverse","Reversing an endpoint pair preserves its arithmetic midpoint",edge_midpoint_reverse);

static Symbol grid_edge_midpoint_interior(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),mid=require_edge_midpoint(s),inside=require_grid_edge_interior(s);
  return E(IMP(R(edge),IN(U(mid,R(X)),U(inside,R(X)))));
}
JORDAN_LAW("grid-edge-midpoint-interior","The arithmetic midpoint of an elementary grid edge belongs to its open interior",grid_edge_midpoint_interior);

static Symbol axis_edge_midpoint(DefinitionState *s) {
  Operations o=operations(s);Symbol midpoint=require_edge_midpoint(s),pair=require_complex_pair(s),add=require_real_add(s),mul=require_real_mul(s),inv=require_real_inv(s);
  const DefinitionExpr *b=V0,*d=P0(V1),*e=P1(V1),*mean=A(mul,A(add,d,e),U(inv,A(add,ONE,ONE)));
  const DefinitionExpr *vertical=PAIR(A(pair,b,d),A(pair,b,e)),*horizontal=PAIR(A(pair,d,b),A(pair,e,b));
  return E(AND(EQ(U(midpoint,vertical),A(pair,b,mean)),EQ(U(midpoint,horizontal),A(pair,mean,b))));
}
static Symbol edge_components(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),pair=require_complex_pair(s),labels=require_grid_edge_components(s),point=require_grid_cell_point(s),component=require_path_component(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *a=P0(V0),*b=P0(P1(V0)),*c=P1(P1(V0)),*d=P0(V1),*e=P1(V1),*grid=P0(R(Y)),*ambient=P1(R(Y));
  const DefinitionExpr *normal=vertical?P0(grid):P1(grid),*tangent=vertical?P1(grid):P0(grid),*left=PAIR(a,b),*right=PAIR(b,c),*span=PAIR(d,e);
  const DefinitionExpr *first=PAIR(vertical?left:span,vertical?span:left),*second=PAIR(vertical?right:span,vertical?span:right);
  const DefinitionExpr *edge=PAIR(A(pair,vertical?b:d,vertical?d:b),A(pair,vertical?b:e,vertical?e:b));
  const DefinitionExpr *given=AND(AND(A(next,left,normal),A(next,right,normal)),A(next,V1,tangent));
  return E(IMP(given,EQ(A(labels,edge,R(Y)),A(upair,A(component,U(point,first),ambient),A(component,U(point,second),ambient)))));
}
static Symbol vertical_edge_components(DefinitionState *s){return edge_components(s,true);}
static Symbol horizontal_edge_components(DefinitionState *s){return edge_components(s,false);}
static Symbol grid_edge_components_reverse(DefinitionState *s) {
  Operations o=operations(s);Symbol labels=require_grid_edge_components(s);
  return E(EQ(A(labels,PAIR(V1,V0),R(Y)),A(labels,R(X),R(Y))));
}
JORDAN_LAW("axis-edge-midpoint","Arithmetic midpoints of vertical and horizontal endpoint pairs",axis_edge_midpoint);
JORDAN_LAW("vertical-edge-components","The canonical label of a vertical edge is its flanking component pair",vertical_edge_components);
JORDAN_LAW("horizontal-edge-components","The canonical label of a horizontal edge is its flanking component pair",horizontal_edge_components);
JORDAN_LAW("grid-edge-components-reverse","Canonical component labels ignore edge orientation",grid_edge_components_reverse);
static Symbol grid_edge_components_same(DefinitionState *s) {
  Operations o=operations(s);Symbol labels=require_grid_edge_components(s),same=require_same_grid_edge(s);
  return E(IMP(A(same,V0,V1),EQ(A(labels,V0,R(Y)),A(labels,V1,R(Y)))));
}
JORDAN_LAW("grid-edge-components-same","Unoriented endpoint equality preserves the canonical component label",grid_edge_components_same);

/* One four-sector characterization shared by every vertex transition. */
static Symbol grid_vertex_labels(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),pair=require_complex_pair(s),labels=require_grid_edge_components(s),point=require_grid_cell_point(s),component=require_path_component(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *a=P0(V0),*b=P0(P1(V0)),*c=P1(P1(V0)),*d=P0(V1),*e=P0(P1(V1)),*f=P1(P1(V1));
  const DefinitionExpr *h[]={PAIR(a,b),PAIR(b,c)},*v[]={PAIR(d,e),PAIR(e,f)},*grid=P0(R(Y)),*ambient=P1(R(Y)),*center=A(pair,b,e);
  const DefinitionExpr *radial[]={PAIR(A(pair,b,d),center),PAIR(center,A(pair,c,e)),PAIR(center,A(pair,b,f)),PAIR(A(pair,a,e),center)};
  const DefinitionExpr *cells[]={PAIR(h[0],v[0]),PAIR(h[1],v[0]),PAIR(h[1],v[1]),PAIR(h[0],v[1])};
  const DefinitionExpr *k[]={A(component,U(point,cells[0]),ambient),A(component,U(point,cells[1]),ambient),A(component,U(point,cells[2]),ambient),A(component,U(point,cells[3]),ambient)};
  const DefinitionExpr *coordinates=AND(AND(A(next,h[0],P0(grid)),A(next,h[1],P0(grid))),AND(A(next,v[0],P1(grid)),A(next,v[1],P1(grid))));
  const DefinitionExpr *south=EQ(A(labels,radial[0],R(Y)),A(upair,k[0],k[1])),*east=EQ(A(labels,radial[1],R(Y)),A(upair,k[1],k[2]));
  const DefinitionExpr *north=EQ(A(labels,radial[2],R(Y)),A(upair,k[2],k[3])),*west=EQ(A(labels,radial[3],R(Y)),A(upair,k[3],k[0]));
  return E(IMP(coordinates,AND(AND(south,east),AND(north,west))));
}
JORDAN_LAW("grid-vertex-labels","The four radial labels are the neighboring unordered sector-component pairs",grid_vertex_labels);

static Symbol grid_vertex_points_distinct(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),pair=require_complex_pair(s);
  const DefinitionExpr *a=P0(V0),*b=P0(P1(V0)),*c=P1(P1(V0)),*d=P0(V1),*e=P0(P1(V1)),*f=P1(P1(V1));
  const DefinitionExpr *points[]={A(pair,b,d),A(pair,c,e),A(pair,b,f),A(pair,a,e),A(pair,b,e)};
  const DefinitionExpr *coordinates=AND(AND(A(next,PAIR(a,b),P0(R(Y))),A(next,PAIR(b,c),P0(R(Y)))),AND(A(next,PAIR(d,e),P1(R(Y))),A(next,PAIR(e,f),P1(R(Y)))));
  Symbol facts=0;
  for(unsigned i=0;i<5;++i)for(unsigned j=i+1;j<5;++j){
    Symbol fact=E(NOT(EQ(points[i],points[j])));
    facts=facts?definition_term(s,o.and,facts,fact):fact;
  }
  return E(IMP(coordinates,R(facts)));
}
JORDAN_LAW("grid-vertex-points-distinct","The four radial neighbors and their central vertex are pairwise distinct",grid_vertex_points_distinct);

static Symbol edge_endpoint_separator(DefinitionState *s) {
  Operations o=operations(s);Symbol same=require_same_grid_edge(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *first=A(upair,P0(V0),P1(V0)),*second=A(upair,P0(V1),P1(V1));
  return E(IMP(AND(IN(R(Y),first),NOT(IN(R(Y),second))),NOT(A(same,V0,V1))));
}
JORDAN_LAW("edge-endpoint-separator","An endpoint absent from another edge proves the two edges different",edge_endpoint_separator);

/* Same coordinate layout as edge-cell-classification, but Y=(grid,ambient).
 * The ambient set need not yet be a polygon complement. */
static Symbol edge_point_components(DefinitionState *s,bool vertical) {
  Operations o=operations(s);
  Symbol next=require_next_coordinate(s),real=require_real(s),lt=require_real_less(s),pair=require_complex_pair(s);
  Symbol labels=require_grid_point_components(s),point=require_grid_cell_point(s),component=require_path_component(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *triple=V0,*span=P0(V1),*t=P1(V1),*a=P0(triple),*b=P0(P1(triple)),*c=P1(P1(triple));
  const DefinitionExpr *d=P0(span),*e=P1(span),*grid=P0(R(Y)),*ambient=P1(R(Y));
  const DefinitionExpr *normal=vertical?P0(grid):P1(grid),*tangent=vertical?P1(grid):P0(grid);
  const DefinitionExpr *left=PAIR(a,b),*right=PAIR(b,c),*tangentPair=PAIR(d,e);
  const DefinitionExpr *cells[]={PAIR(vertical?left:tangentPair,vertical?tangentPair:left),PAIR(vertical?right:tangentPair,vertical?tangentPair:right)};
  const DefinitionExpr *coords=AND(AND(A(next,left,normal),A(next,right,normal)),A(next,span,tangent));
  const DefinitionExpr *given=AND(coords,AND(U(real,t),AND(A(lt,d,t),A(lt,t,e))));
  const DefinitionExpr *p=A(pair,vertical?b:t,vertical?t:b);
  return E(IMP(given,EQ(A(labels,p,R(Y)),A(upair,A(component,U(point,cells[0]),ambient),A(component,U(point,cells[1]),ambient)))));
}
static Symbol vertical_edge_point_components(DefinitionState *s){return edge_point_components(s,true);}
static Symbol horizontal_edge_point_components(DefinitionState *s){return edge_point_components(s,false);}
JORDAN_LAW("vertical-edge-point-components","The label at an interior vertical edge point is the pair of flanking cell components",vertical_edge_point_components);
JORDAN_LAW("horizontal-edge-point-components","The label at an interior horizontal edge point is the pair of flanking cell components",horizontal_edge_point_components);

/* Contract A: X=polygon, Y=(grid,outer rectangle). The finite coordinate sets
 * contain the frame endpoints; the trace is strictly inside that rectangle.
 * Quantify all ordSucc(length) edges, including the closing edge. */
static Symbol framed_grid_common_boundary_pair(DefinitionState *s) {
  Operations o=operations(s);
  Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),open=require_open_rectangle(s),finite=require_finite(s),reals=require_real_set(s);
  Symbol labels=require_grid_edge_components(s),edge=require_polygon_edge(s),comp=require_plane_complement(s),succ=require_successor(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *grid=P0(R(Y)),*box=P1(R(Y)),*axes[]={P0(grid),P1(grid)},*spans[]={P0(box),P1(box)},*conditions[2];
  conditions[0]=AND(U(finite,axes[0]),AND(SUBSET(axes[0],R(reals)),AND(IN(P0(spans[0]),axes[0]),IN(P1(spans[0]),axes[0]))));
  conditions[1]=AND(U(finite,axes[1]),AND(SUBSET(axes[1],R(reals)),AND(IN(P0(spans[1]),axes[1]),IN(P1(spans[1]),axes[1]))));
  const DefinitionExpr *given=AND(A(polygon,R(X),grid),AND(AND(conditions[0],conditions[1]),SUBSET(U(trace,R(X)),A(open,spans[0],spans[1]))));
  const DefinitionExpr *domain=U(succ,WC(R(X))),*data=PAIR(grid,U(comp,U(trace,R(X)))),*components=A(upair,P0(B),P1(B));
  const DefinitionExpr *every=AI(IN(B,L(L(domain))),EQ(A(labels,A(edge,L(L(R(X))),B),L(L(data))),L(components)));
  return E(IMP(given,EX(every)));
}
JORDAN_LAW("framed-grid-common-boundary-pair","Every edge of a framed grid polygon has one common pair of complementary cell components",framed_grid_common_boundary_pair);

/* X=coordinate star, Y=(grid,(walk,(incoming index,outgoing index))).
 * The incidence equalities state the common center explicitly; no choice of
 * radial directions or omitted edges is part of the premise. */
static Symbol grid_vertex_label_transport(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),pair=require_complex_pair(s),polygon=require_grid_polygon(s),edge=require_polygon_edge(s),succ=require_successor(s),labels=require_grid_edge_components(s),comp=require_plane_complement(s),trace=require_polygon_trace(s);
  const DefinitionExpr *grid=P0(R(Y)),*w=P0(P1(R(Y))),*indices=P1(P1(R(Y))),*i=P0(indices),*k=P1(indices);
  const DefinitionExpr *a=P0(V0),*b=P0(P1(V0)),*c=P1(P1(V0)),*d=P0(V1),*e=P0(P1(V1)),*f=P1(P1(V1));
  const DefinitionExpr *coords=AND(AND(A(next,PAIR(a,b),P0(grid)),A(next,PAIR(b,c),P0(grid))),AND(A(next,PAIR(d,e),P1(grid)),A(next,PAIR(e,f),P1(grid))));
  const DefinitionExpr *center=A(pair,b,e),*incoming=A(edge,w,i),*outgoing=A(edge,w,k),*domain=U(succ,WC(w));
  const DefinitionExpr *incidence=AND(EQ(P1(incoming),center),EQ(P0(outgoing),center));
  const DefinitionExpr *given=AND(coords,AND(A(polygon,w,grid),AND(AND(IN(i,domain),IN(k,domain)),incidence)));
  const DefinitionExpr *data=PAIR(grid,U(comp,U(trace,w)));
  return E(IMP(given,EQ(A(labels,incoming,data),A(labels,outgoing,data))));
}
JORDAN_LAW("grid-vertex-label-transport","The incoming and outgoing polygon edges at a framed grid vertex have equal canonical labels",grid_vertex_label_transport);
