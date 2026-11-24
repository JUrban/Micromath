#include "internal.h"

/* X=(length,label graph), Y=event graph. The terminal index is an implicit
 * stopping event, so neither a nonempty event set nor a choice of stop is an
 * assumption. A single witness records the untouched prefix. */
static Symbol finite_stopping(DefinitionState *s,bool labels) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),next=require_natural_successor(s),apply=require_graph_apply(s),round=definition_symbol(s,"ite.RoundBool");
  const DefinitionExpr *n=V0,*f=V1;
  const DefinitionExpr *before=AI(IN(B,L(B)),NOT(U(round,A(apply,L(L(R(Y))),B))));
  const DefinitionExpr *stop=OR(EQ(B,L(n)),U(round,A(apply,L(R(Y)),B)));
  const DefinitionExpr *at=AND(before,stop),*premise=U(nat,n);
  if(labels){
    at=AND(EQ(A(apply,L(f),ZERO),A(apply,L(f),B)),at);
    const DefinitionExpr *event=U(round,A(apply,L(R(Y)),B));
    const DefinitionExpr *same=EQ(A(apply,L(f),B),A(apply,L(f),U(next,B)));
    premise=AND(premise,AI(IN(B,L(n)),IMP(NOT(event),same)));
    return E(IMP(premise,EA(IN(B,L(U(succ,n))),at)));
  }
  return E(IMP(premise,EA(IN(B,L(U(succ,n))),at)));
}
static Symbol finite_first_event(DefinitionState *s){return finite_stopping(s,false);}
static Symbol finite_stopped_sequence(DefinitionState *s){return finite_stopping(s,true);}
JORDAN_LAW("finite-first-event","A finite event sequence has a first event or an event-free prefix reaching its terminal index",finite_first_event);
JORDAN_LAW("finite-stopped-sequence","Labels unchanged before events agree with their initial value at the first event or terminal index",finite_stopped_sequence);

/* Modes 0/2 retain the layout and witness of the framed component cover:
 * X=(outer rectangle,walk), Y=(grid,inner rectangle). Mode 0 permits the
 * exterior alternative; mode 2 proves full boundary reachability. Mode 1 uses
 * Y=(grid,(inner rectangle,p)) to label the supplied exterior component. */
static Symbol framed_grid_route(DefinitionState *s,unsigned mode) {
  Operations o=operations(s);Symbol open=require_open_rectangle(s),closed=require_closed_rectangle(s),polygon=require_grid_polygon(s),trace=require_polygon_trace(s),comp=require_plane_complement(s),component=require_path_component(s),cells=require_grid_cells(s),point=require_grid_cell_point(s),exterior=require_rectangle_exterior(s),finite=require_finite(s),reals=require_real_set(s),edge=require_polygon_edge(s),labels=require_grid_edge_components(s),succ=require_successor(s);
  const DefinitionExpr *rectangle=V0,*walk=V1,*grid=P0(R(Y)),*inner=mode==1?P0(P1(R(Y))):P1(R(Y)),*curve=U(trace,walk),*outside=U(comp,curve);
  const DefinitionExpr *axes[]={P0(grid),P1(grid)},*spans[]={P0(rectangle),P1(rectangle)},*conditions[2];
  conditions[0]=AND(U(finite,axes[0]),AND(SUBSET(axes[0],R(reals)),AND(IN(P0(spans[0]),axes[0]),IN(P1(spans[0]),axes[0]))));
  conditions[1]=AND(U(finite,axes[1]),AND(SUBSET(axes[1],R(reals)),AND(IN(P0(spans[1]),axes[1]),IN(P1(spans[1]),axes[1]))));
  const DefinitionExpr *innerSet=A(closed,P0(inner),P1(inner)),*outerSet=A(open,P0(rectangle),P1(rectangle));
  const DefinitionExpr *given=AND(AND(AND(conditions[0],conditions[1]),A(polygon,walk,grid)),AND(SUBSET(curve,innerSet),SUBSET(innerSet,outerSet)));
  if(mode==1){
    const DefinitionExpr *p=P1(P1(R(Y))),*ext=A(component,p,outside),*data=PAIR(grid,outside);
    const DefinitionExpr *included=SUBSET(A(exterior,P0(inner),P1(inner)),ext);
    const DefinitionExpr *hit=EA(IN(B,L(U(succ,WC(walk)))),IN(L(ext),A(labels,A(edge,L(walk),B),L(data))));
    return E(IMP(AND(given,included),hit));
  }
  const DefinitionExpr *ambient=L(L(outside));
  const DefinitionExpr *same=EQ(A(component,B,ambient),A(component,L(B),ambient));
  const DefinitionExpr *cell=EA(IN(B,L(L(L(U(cells,grid))))),EQ(A(component,L(B),L(ambient)),A(component,U(point,B),L(ambient))));
  const DefinitionExpr *everyCell=AI(IN(B,ambient),OR(same,cell));
  const DefinitionExpr *data=PAIR(grid,outside),*domain=U(succ,WC(walk));
  const DefinitionExpr *onBoundary=EA(IN(B,L(L(L(domain)))),IN(A(component,L(B),L(ambient)),A(labels,A(edge,L(L(L(walk))),B),L(L(L(data))))));
  const DefinitionExpr *everyBoundary=AI(IN(B,ambient),mode==2?onBoundary:OR(same,onBoundary));
  const DefinitionExpr *included=SUBSET(L(A(exterior,P0(inner),P1(inner))),A(component,B,L(outside)));
  if(mode==2){
    const DefinitionExpr *extHit=EA(IN(B,L(L(domain))),IN(A(component,L(B),L(L(outside))),A(labels,A(edge,L(L(walk)),B),L(L(data)))));
    return E(IMP(given,EA(AND(IN(B,L(outside)),included),AND(everyCell,AND(extHit,everyBoundary)))));
  }
  return E(IMP(given,EA(AND(IN(B,L(outside)),included),AND(everyCell,everyBoundary))));
}
static Symbol framed_grid_boundary_or_exterior(DefinitionState *s){return framed_grid_route(s,0);}
static Symbol framed_grid_exterior_boundary_label(DefinitionState *s){return framed_grid_route(s,1);}
static Symbol framed_grid_boundary_reachability(DefinitionState *s){return framed_grid_route(s,2);}
JORDAN_LAW("framed-grid-exterior-boundary-label","The specified exterior component belongs to a polygon edge label",framed_grid_exterior_boundary_label);
JORDAN_LAW("framed-grid-boundary-reachability","Every complementary component reaches a boundary label, retaining the original exterior witness",framed_grid_boundary_reachability);
JORDAN_LAW("framed-grid-boundary-or-exterior","Every complementary component reaches a polygon edge label or the same distinguished exterior component",framed_grid_boundary_or_exterior);

/* A single-cell witness for the label image; no neighboring cell or polygon
 * hypothesis is needed. X=(edge,cell), Y=(grid,ambient). */
static Symbol grid_cell_edge_label(DefinitionState *s) {
  Operations o=operations(s);Symbol cell=require_grid_cell(s),midpoint=require_edge_midpoint(s),closed=require_closed_rectangle(s),component=require_path_component(s),point=require_grid_cell_point(s),labels=require_grid_edge_components(s);
  const DefinitionExpr *e=V0,*c=V1,*grid=P0(R(Y)),*ambient=P1(R(Y));
  const DefinitionExpr *given=AND(A(cell,c,grid),IN(U(midpoint,e),A(closed,P0(c),P1(c))));
  return E(IMP(given,IN(A(component,U(point,c),ambient),A(labels,e,R(Y)))));
}
JORDAN_LAW("grid-cell-edge-label","A cell whose closed rectangle contains an edge midpoint contributes its component to the edge label",grid_cell_edge_label);
static Symbol grid_cell_vertical_side_labels(DefinitionState *s) {
  Operations o=operations(s);Symbol cell=require_grid_cell(s),pair=require_complex_pair(s),component=require_path_component(s),point=require_grid_cell_point(s),labels=require_grid_edge_components(s);
  const DefinitionExpr *a=P0(V0),*b=P1(V0),*d=P0(V1),*e=P1(V1),*grid=P0(R(Y)),*ambient=P1(R(Y));
  const DefinitionExpr *left=PAIR(A(pair,a,d),A(pair,a,e)),*right=PAIR(A(pair,b,d),A(pair,b,e)),*c=A(component,U(point,R(X)),ambient);
  return E(IMP(A(cell,R(X),grid),AND(IN(c,A(labels,left,R(Y))),IN(c,A(labels,right,R(Y))))));
}
JORDAN_LAW("grid-cell-vertical-side-labels","A grid cell contributes its component to the canonical labels of both vertical sides",grid_cell_vertical_side_labels);
static Symbol grid_cell_vertical_side_midpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol cell=require_grid_cell(s),pair=require_complex_pair(s),midpoint=require_edge_midpoint(s),closed=require_closed_rectangle(s);
  const DefinitionExpr *a=P0(V0),*b=P1(V0),*d=P0(V1),*e=P1(V1),*grid=P0(R(Y));
  const DefinitionExpr *left=PAIR(A(pair,a,d),A(pair,a,e)),*right=PAIR(A(pair,b,d),A(pair,b,e)),*box=A(closed,V0,V1);
  return E(IMP(A(cell,R(X),grid),AND(IN(U(midpoint,left),box),IN(U(midpoint,right),box))));
}
JORDAN_LAW("grid-cell-vertical-side-midpoints","Both vertical side midpoints lie in the closed grid cell",grid_cell_vertical_side_midpoints);

static Symbol polygon_occupied_edge_index(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),omit=require_polygon_omits_edge(s),edge=require_polygon_edge(s),same=require_same_grid_edge(s);
  return E(IMP(AND(U(nat,WC(R(X))),NOT(A(omit,R(X),R(Y)))),EA(IN(B,L(U(succ,WC(R(X))))),A(same,A(edge,L(R(X)),B),L(R(Y))))));
}
JORDAN_LAW("polygon-occupied-edge-index","A side not omitted by a finite polygon equals some indexed edge, including its closing edge",polygon_occupied_edge_index);
static Symbol polygon_occupied_label(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),omit=require_polygon_omits_edge(s),edge=require_polygon_edge(s),labels=require_grid_edge_components(s),trace=require_polygon_trace(s),comp=require_plane_complement(s);
  const DefinitionExpr *w=V0,*e=V1,*grid=P0(R(Y)),*c=P1(R(Y)),*data=PAIR(grid,U(comp,U(trace,w)));
  return E(IMP(AND(U(nat,WC(w)),AND(NOT(A(omit,w,e)),IN(c,A(labels,e,data)))),EA(IN(B,L(U(succ,WC(w)))),IN(L(c),A(labels,A(edge,L(w),B),L(data))))));
}
JORDAN_LAW("polygon-occupied-label","A component in an occupied side label belongs to the label of an actual polygon edge",polygon_occupied_label);

/* X=(horizontal vertex graph,vertical span), Y=index. */
static Symbol grid_row_cell(DefinitionState *s) {
  Operations o=operations(s);Symbol apply=require_graph_apply(s),next=require_natural_successor(s);
  return E(PAIR(PAIR(A(apply,V0,R(Y)),A(apply,V0,U(next,R(Y)))),V1));
}
GET(require_grid_row_cell,"gridRowCellC",2,grid_row_cell)
static Symbol grid_row_side(DefinitionState *s) {
  Operations o=operations(s);Symbol apply=require_graph_apply(s),pair=require_complex_pair(s);
  const DefinitionExpr *x=A(apply,V0,R(Y));
  return E(PAIR(A(pair,x,P0(V1)),A(pair,x,P1(V1))));
}
GET(require_grid_row_side,"gridRowSideC",2,grid_row_side)

/* A finite row advances rightward until its first occupied vertical side or
 * its terminal side. In exterior mode, the terminal midpoint lies in the
 * supplied exterior component. In occupied mode the terminal side is occupied,
 * so a boundary label must be reached. No replacement witness is selected.
 * X=(polygon,(grid,vertical span)), Y=(coordinate walk,exterior point);
 * the latter point is unused in occupied mode. */
static Symbol grid_row_route(DefinitionState *s,bool occupied) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),cw=require_coordinate_walk(s),next=require_next_coordinate(s),rowCell=require_grid_row_cell(s),rowSide=require_grid_row_side(s),midpoint=require_edge_midpoint(s),point=require_grid_cell_point(s),component=require_path_component(s),comp=require_plane_complement(s),trace=require_polygon_trace(s),labels=require_grid_edge_components(s),edge=require_polygon_edge(s),succ=require_successor(s);
  const DefinitionExpr *w=V0,*grid=P0(V1),*span=P1(V1),*q=P0(R(Y)),*p=P1(R(Y)),*n=WC(q),*row=PAIR((q),span),*outside=U(comp,U(trace,w)),*ext=A(component,p,outside);
  const DefinitionExpr *typed=AND(A(cw,q,P0(grid)),A(next,span,P1(grid)));
  const DefinitionExpr *terminal=occupied?NOT(A(require_polygon_omits_edge(s),w,A(rowSide,row,n))):IN(U(midpoint,A(rowSide,row,n)),ext);
  const DefinitionExpr *given=AND(A(polygon,w,grid),AND(typed,AND(NOT(EQ(n,ZERO)),terminal)));
  const DefinitionExpr *first=A(component,U(point,A(rowCell,row,ZERO)),outside),*data=PAIR(grid,outside);
  const DefinitionExpr *hit=EA(IN(B,L(U(succ,WC(w)))),IN(L(first),A(labels,A(edge,L(w),B),L(data))));
  return E(IMP(given,occupied?hit:OR(EQ(first,ext),hit)));
}
static Symbol grid_row_boundary_or_exterior(DefinitionState *s){return grid_row_route(s,false);}
static Symbol grid_row_boundary_label(DefinitionState *s){return grid_row_route(s,true);}
JORDAN_LAW("grid-row-boundary-label","A finite row ending at an occupied side reaches a polygon edge label",grid_row_boundary_label);
JORDAN_LAW("grid-row-boundary-or-exterior","Following a finite row reaches its first occupied side or its specified exterior component",grid_row_boundary_or_exterior);

static Symbol polygon_indexed_edge_occupied(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),edge=require_polygon_edge(s),omit=require_polygon_omits_edge(s);
  return E(IMP(AND(U(nat,WC(R(X))),IN(R(Y),U(succ,WC(R(X))))),NOT(A(omit,R(X),R(edge)))));
}
JORDAN_LAW("polygon-indexed-edge-occupied","An indexed cyclic edge is not omitted by its polygon",polygon_indexed_edge_occupied);
