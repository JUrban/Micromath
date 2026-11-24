#include "internal.h"

/* A private expression builder: the two finite coordinate sets contain the
 * rectangle endpoints. No extra predicate symbol or axiom is introduced. */
static Symbol finite_grid_box_condition(DefinitionState *s,const DefinitionExpr *rectangle,const DefinitionExpr *grid) {
  Operations o=operations(s);Symbol finite=require_finite(s),reals=require_real_set(s);
  const DefinitionExpr *sets[]={P0(grid),P1(grid)},*spans[]={P0(rectangle),P1(rectangle)},*axis[2];
  axis[0]=AND(U(finite,sets[0]),AND(SUBSET(sets[0],R(reals)),AND(IN(P0(spans[0]),sets[0]),IN(P1(spans[0]),sets[0]))));
  axis[1]=AND(U(finite,sets[1]),AND(SUBSET(sets[1],R(reals)),AND(IN(P0(spans[1]),sets[1]),IN(P1(spans[1]),sets[1]))));
  return E(AND(axis[0],axis[1]));
}
static Symbol next_coordinate_restrict(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s);
  const DefinitionExpr *old=P0(R(Y)),*small=P1(R(Y));
  return E(IMP(AND(A(next,R(X),old),AND(SUBSET(small,old),AND(IN(V0,small),IN(V1,small)))),A(next,R(X),small)));
}
static Symbol grid_neighbor_restrict(DefinitionState *s) {
  Operations o=operations(s);Symbol neighbor=require_grid_neighbor(s);
  const DefinitionExpr *old=P0(R(Y)),*small=P1(R(Y));
  return E(IMP(AND(A(neighbor,R(X),old),AND(SUBSET(small,old),AND(IN(V0,small),IN(V1,small)))),A(neighbor,R(X),small)));
}
static Symbol grid_edge_restrict(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),vertex=require_grid_vertex(s);
  const DefinitionExpr *old=P0(R(Y)),*small=P1(R(Y));
  const DefinitionExpr *subsets=AND(SUBSET(P0(small),P0(old)),SUBSET(P1(small),P1(old)));
  return E(IMP(AND(A(edge,R(X),old),AND(subsets,AND(A(vertex,V0,small),A(vertex,V1,small)))),A(edge,R(X),small)));
}
static Symbol next_coordinate_union(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),lt=require_real_less(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *added=P1(R(Y)),*old=P0(R(Y)),*gap=NOT(AND(A(lt,L(V0),B),A(lt,B,L(V1))));
  return E(IMP(AND(A(next,R(X),old),AI(IN(B,L(added)),gap)),A(next,R(X),A(join,old,added))));
}
static Symbol next_coordinate_padding(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),le=require_real_le(s),join=definition_symbol(s,"set.Union2"),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *old=P0(R(Y)),*bounds=P1(R(Y)),*a=P0(bounds),*b=P1(bounds);
  return E(IMP(AND(A(next,R(X),old),AND(A(le,a,V0),A(le,V1,b))),A(next,R(X),A(join,old,A(upair,a,b)))));
}
static Symbol grid_neighbor_padding(DefinitionState *s) {
  Operations o=operations(s);Symbol neighbor=require_grid_neighbor(s),le=require_real_le(s),join=definition_symbol(s,"set.Union2"),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *old=P0(R(Y)),*bounds=P1(R(Y)),*a=P0(bounds),*b=P1(bounds);
  const DefinitionExpr *inside=AND(AND(A(le,a,V0),A(le,V0,b)),AND(A(le,a,V1),A(le,V1,b)));
  return E(IMP(AND(A(neighbor,R(X),old),inside),A(neighbor,R(X),A(join,old,A(upair,a,b)))));
}
static Symbol padded_grid_frame(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),pad=require_padded_grid(s),reals=require_real_set(s);
  const DefinitionExpr *axes[]={V0,V1},*bounds[]={P0(R(Y)),P1(R(Y))},*conditions[2];
  conditions[0]=AND(U(finite,axes[0]),AND(SUBSET(axes[0],R(reals)),AND(IN(P0(bounds[0]),R(reals)),IN(P1(bounds[0]),R(reals)))));
  conditions[1]=AND(U(finite,axes[1]),AND(SUBSET(axes[1],R(reals)),AND(IN(P0(bounds[1]),R(reals)),IN(P1(bounds[1]),R(reals)))));
  Symbol out=finite_grid_box_condition(s,R(Y),A(pad,R(X),R(Y)));
  return E(IMP(AND(conditions[0],conditions[1]),R(out)));
}
static Symbol padded_grid_finite(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),pad=require_padded_grid(s);
  const DefinitionExpr *out=A(pad,R(X),R(Y));
  return E(IMP(AND(U(finite,V0),U(finite,V1)),AND(U(finite,P0(out)),U(finite,P1(out)))));
}
static Symbol grid_vertex_padding(DefinitionState *s) {
  Operations o=operations(s);Symbol vertex=require_grid_vertex(s),pad=require_padded_grid(s);
  return E(IMP(A(vertex,R(X),P0(R(Y))),A(vertex,R(X),A(pad,P0(R(Y)),P1(R(Y))))));
}
static Symbol grid_edge_padding(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),pad=require_padded_grid(s),closed=require_closed_rectangle(s);
  const DefinitionExpr *grid=P0(R(Y)),*bounds=P1(R(Y)),*rectangle=A(closed,P0(bounds),P1(bounds));
  return E(IMP(AND(A(edge,R(X),grid),AND(IN(V0,rectangle),IN(V1,rectangle))),A(edge,R(X),A(pad,grid,bounds))));
}
static Symbol grid_cell_record_geometry(DefinitionState *s) {
  Operations o=operations(s);Symbol record=require_grid_cell_record(s),closed=require_closed_rectangle(s),point=require_grid_cell_point(s);
  const DefinitionExpr *c=U(record,R(X));
  return E(AND(EQ(A(closed,P0(c),P1(c)),A(closed,V0,V1)),EQ(U(point,c),U(point,R(X)))));
}
static Symbol grid_cell_record_validity(DefinitionState *s) {
  Operations o=operations(s);Symbol record=require_grid_cell_record(s),cell=require_grid_cell(s);
  return E(EQ(A(cell,U(record,R(X)),R(Y)),A(cell,R(X),R(Y))));
}
static Symbol grid_cell_record_member(DefinitionState *s) {
  Operations o=operations(s);Symbol record=require_grid_cell_record(s),cell=require_grid_cell(s),cells=require_grid_cells(s);
  return E(IMP(A(cell,R(X),R(Y)),IN(U(record,R(X)),U(cells,R(Y)))));
}
static Symbol grid_cells_membership(DefinitionState *s) {
  Operations o=operations(s);Symbol cells=require_grid_cells(s),cell=require_grid_cell(s),product=definition_symbol(s,"set.CartProd");
  const DefinitionExpr *records=A(product,A(product,V0,V0),A(product,V1,V1));
  return E(EQ(IN(R(Y),U(cells,R(X))),AND(IN(R(Y),records),A(cell,R(Y),R(X)))));
}
static Symbol grid_cells_finite(DefinitionState *s) {
  Operations o=operations(s);Symbol cells=require_grid_cells(s),finite=require_finite(s);
  return E(IMP(AND(U(finite,V0),U(finite,V1)),U(finite,U(cells,R(X)))));
}
static Symbol grid_cells_valid(DefinitionState *s) {
  Operations o=operations(s);Symbol cells=require_grid_cells(s),cell=require_grid_cell(s);
  return E(IMP(IN(R(Y),U(cells,R(X))),A(cell,R(Y),R(X))));
}
static Symbol finite_grid_cell_cover(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_open_rectangle(s),closed=require_closed_rectangle(s),cell=require_grid_cell(s);
  const DefinitionExpr *grid=P0(R(Y)),*point=P1(R(Y));Symbol bounds=finite_grid_box_condition(s,R(X),grid);
  return E(IMP(AND(R(bounds),IN(point,A(open,V0,V1))),EA(A(cell,B,L(grid)),IN(L(point),A(closed,P0(B),P1(B))))));
}
static Symbol finite_grid_component_cover(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_open_rectangle(s),cell=require_grid_cell(s),polygon=require_grid_polygon(s),comp=require_plane_complement(s),trace=require_polygon_trace(s),component=require_path_component(s),point=require_grid_cell_point(s);
  const DefinitionExpr *rectangle=V0,*walk=V1,*grid=P0(R(Y)),*p=P1(R(Y)),*outside=U(comp,U(trace,walk));
  Symbol bounds=finite_grid_box_condition(s,rectangle,grid);
  const DefinitionExpr *guard=AND(AND(R(bounds),IN(p,A(open,P0(rectangle),P1(rectangle)))),AND(A(polygon,walk,grid),IN(p,outside)));
  return E(IMP(guard,EA(A(cell,B,L(grid)),EQ(L(A(component,p,outside)),A(component,U(point,B),L(outside))))));
}
static Symbol finite_grid_set_cover(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_open_rectangle(s),closed=require_closed_rectangle(s),cells=require_grid_cells(s);
  const DefinitionExpr *grid=P0(R(Y)),*point=P1(R(Y));Symbol bounds=finite_grid_box_condition(s,R(X),grid);
  return E(IMP(AND(R(bounds),IN(point,A(open,V0,V1))),EA(IN(B,U(cells,L(grid))),IN(L(point),A(closed,P0(B),P1(B))))));
}
static Symbol framed_grid_cover(DefinitionState *s,bool retainExterior) {
  Operations o=operations(s);Symbol open=require_open_rectangle(s),closed=require_closed_rectangle(s),polygon=require_grid_polygon(s),trace=require_polygon_trace(s),comp=require_plane_complement(s),component=require_path_component(s),cells=require_grid_cells(s),point=require_grid_cell_point(s);
  const DefinitionExpr *rectangle=V0,*walk=V1,*grid=P0(R(Y)),*inner=P1(R(Y)),*curve=U(trace,walk),*outside=U(comp,curve);
  const DefinitionExpr *innerSet=A(closed,P0(inner),P1(inner)),*outerSet=A(open,P0(rectangle),P1(rectangle));
  Symbol frame=finite_grid_box_condition(s,rectangle,grid);
  const DefinitionExpr *given=AND(AND(R(frame),A(polygon,walk,grid)),AND(SUBSET(curve,innerSet),SUBSET(innerSet,outerSet)));
  const DefinitionExpr *ambient=L(L(outside));
  const DefinitionExpr *same=EQ(A(component,B,ambient),A(component,L(B),ambient));
  const DefinitionExpr *cell=EA(IN(B,L(L(L(U(cells,grid))))),EQ(A(component,L(B),L(ambient)),A(component,U(point,B),L(ambient))));
  const DefinitionExpr *every=AI(IN(B,ambient),OR(same,cell));
  if(retainExterior){
    Symbol exterior=require_rectangle_exterior(s);
    const DefinitionExpr *included=SUBSET(L(A(exterior,P0(inner),P1(inner))),A(component,B,L(outside)));
    return E(IMP(given,EA(AND(IN(B,L(outside)),included),every)));
  }
  return E(IMP(given,EA(IN(B,L(outside)),every)));
}
static Symbol framed_grid_component_cover(DefinitionState *s){return framed_grid_cover(s,false);}
static Symbol framed_grid_exterior_component_cover(DefinitionState *s){return framed_grid_cover(s,true);}
static Symbol finite_grid_set_component_cover(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_open_rectangle(s),cells=require_grid_cells(s),polygon=require_grid_polygon(s),comp=require_plane_complement(s),trace=require_polygon_trace(s),component=require_path_component(s),point=require_grid_cell_point(s);
  const DefinitionExpr *rectangle=V0,*walk=V1,*grid=P0(R(Y)),*p=P1(R(Y)),*outside=U(comp,U(trace,walk));
  Symbol bounds=finite_grid_box_condition(s,rectangle,grid);
  const DefinitionExpr *guard=AND(AND(R(bounds),IN(p,A(open,P0(rectangle),P1(rectangle)))),AND(A(polygon,walk,grid),IN(p,outside)));
  return E(IMP(guard,EA(IN(B,U(cells,L(grid))),EQ(L(A(component,p,outside)),A(component,U(point,B),L(outside))))));
}
static Symbol finite_grid_bracket(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),reals=require_real_set(s),le=require_real_le(s),lt=require_real_less(s),next=require_next_coordinate(s);
  const DefinitionExpr *set=P0(R(Y)),*t=P1(R(Y));
  return E(IMP(AND(U(finite,set),AND(SUBSET(set,R(reals)),AND(AND(IN(V0,set),IN(V1,set)),AND(A(le,V0,t),A(lt,t,V1))))),EA(A(next,B,L(set)),AND(A(le,P0(B),L(t)),A(lt,L(t),P1(B))))));
}
static Symbol adjacent_cell_points_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol adjacent=require_grid_cell_adjacent(s),point=require_grid_cell_point(s),joined=require_path_joined(s),comp=require_plane_complement(s),trace=require_polygon_trace(s);
  return E(IMP(R(adjacent),A(joined,PAIR(U(point,V0),U(point,V1)),U(comp,U(trace,P1(R(Y)))))));
}
static Symbol grid_cell_point_member(DefinitionState *s) {
  Operations o=operations(s);Symbol point=require_grid_cell_point(s),cell=require_grid_cell(s),rectangle=require_open_rectangle(s);
  return E(IMP(R(cell),IN(R(point),A(rectangle,V0,V1))));
}
static Symbol grid_neighbor_symmetric(DefinitionState *s) {
  Operations o=operations(s);Symbol neighbors=require_grid_neighbor(s);
  return E(EQ(R(neighbors),A(neighbors,PAIR(R(o.p1),R(o.p0)),R(Y))));
}
static Symbol next_coordinate_interval(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),interval=require_real_interval(s);
  const DefinitionExpr *set=P0(R(Y)),*x=P1(R(Y));
  return E(IMP(AND(A(next,R(X),set),AND(IN(x,set),IN(x,A(interval,R(o.p0),R(o.p1))))),OR(EQ(x,R(o.p0)),EQ(x,R(o.p1)))));
}
static Symbol grid_neighbor_ordered(DefinitionState *s) {
  Operations o=operations(s);Symbol neighbor=require_grid_neighbor(s),next=require_next_coordinate(s),min=require_real_min(s),max=require_real_max(s);
  return E(IMP(R(neighbor),A(next,PAIR(A(min,R(o.p0),R(o.p1)),A(max,R(o.p0),R(o.p1))),R(Y))));
}
static Symbol grid_neighbor_same_span(DefinitionState *s) {
  Operations o=operations(s);Symbol neighbor=require_grid_neighbor(s),min=require_real_min(s),max=require_real_max(s);
  const DefinitionExpr *e=R(o.p0),*f=R(o.p1),*a=P0(e),*b=P1(e),*c=P0(f),*d=P1(f);
  const DefinitionExpr *same=AND(EQ(A(min,a,b),A(min,c,d)),EQ(A(max,a,b),A(max,c,d)));
  const DefinitionExpr *matching=OR(AND(EQ(a,c),EQ(b,d)),AND(EQ(a,d),EQ(b,c)));
  return E(IMP(AND(AND(A(neighbor,e,R(Y)),A(neighbor,f,R(Y))),same),matching));
}
static Symbol grid_neighbor_overlap(DefinitionState *s) {
  Operations o=operations(s);Symbol neighbor=require_grid_neighbor(s),min=require_real_min(s),max=require_real_max(s),interval=require_real_interval(s);
  const DefinitionExpr *e=R(o.p0),*f=R(o.p1),*a=P0(e),*b=P1(e),*c=P0(f),*d=P1(f),*set=P0(R(Y)),*w=P1(R(Y));
  const DefinitionExpr *adjacent=AND(A(neighbor,e,set),A(neighbor,f,set)),*members=AND(IN(w,A(interval,A(min,a,b),A(max,a,b))),IN(w,A(interval,A(min,c,d),A(max,c,d))));
  const DefinitionExpr *matching=OR(AND(EQ(a,c),EQ(b,d)),AND(EQ(a,d),EQ(b,c)));
  return E(IMP(AND(adjacent,members),OR(matching,AND(OR(EQ(w,a),EQ(w,b)),OR(EQ(w,c),EQ(w,d))))));
}
static Symbol next_coordinate_upper_bound(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),lt=require_real_less(s),le=require_real_le(s);
  const DefinitionExpr *set=P0(R(Y)),*x=P1(R(Y));
  return E(IMP(AND(A(next,R(X),set),AND(IN(x,set),A(lt,R(o.p0),x))),A(le,R(o.p1),x)));
}
static Symbol next_coordinate_unique(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s);const DefinitionExpr *a=R(o.p0),*b=P0(R(o.p1)),*c=P1(R(o.p1));
  return E(IMP(AND(A(next,PAIR(a,b),R(Y)),A(next,PAIR(a,c),R(Y))),EQ(b,c)));
}
static Symbol next_coordinate_overlap(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),interval=require_real_interval(s);
  const DefinitionExpr *e=R(o.p0),*f=R(o.p1),*a=P0(e),*b=P1(e),*c=P0(f),*d=P1(f),*set=P0(R(Y)),*w=P1(R(Y));
  const DefinitionExpr *adjacent=AND(A(next,e,set),A(next,f,set)),*members=AND(IN(w,A(interval,a,b)),IN(w,A(interval,c,d)));
  return E(IMP(AND(adjacent,members),OR(AND(EQ(a,c),EQ(b,d)),AND(OR(EQ(w,a),EQ(w,b)),OR(EQ(w,c),EQ(w,d))))));
}
static Symbol grid_neighbor_members(DefinitionState *s) {
  Operations o=operations(s);Symbol neighbors=require_grid_neighbor(s),real=require_real(s);
  return E(IMP(R(neighbors),AND(AND(U(real,R(o.p0)),U(real,R(o.p1))),AND(IN(R(o.p0),R(Y)),IN(R(o.p1),R(Y))))));
}
static Symbol grid_neighbor_interval(DefinitionState *s) {
  Operations o=operations(s);Symbol neighbors=require_grid_neighbor(s),interval=require_real_interval(s);
  const DefinitionExpr *set=P0(R(Y)),*x=P1(R(Y));
  return E(IMP(AND(A(neighbors,R(X),set),AND(IN(x,set),IN(x,A(interval,R(o.p0),R(o.p1))))),OR(EQ(x,R(o.p0)),EQ(x,R(o.p1)))));
}
static Symbol grid_neighbor_span(DefinitionState *s) {
  Operations o=operations(s);Symbol neighbors=require_grid_neighbor(s),interval=require_real_interval(s),min=require_real_min(s),max=require_real_max(s);
  const DefinitionExpr *set=P0(R(Y)),*x=P1(R(Y)),*a=R(o.p0),*b=R(o.p1);
  return E(IMP(AND(A(neighbors,R(X),set),AND(IN(x,set),IN(x,A(interval,A(min,a,b),A(max,a,b))))),OR(EQ(x,a),EQ(x,b))));
}
static Symbol grid_neighbor_distinct(DefinitionState *s) {
  Operations o=operations(s);Symbol neighbor=require_grid_neighbor(s);
  return E(IMP(R(neighbor),NOT(EQ(R(o.p0),R(o.p1)))));
}
static Symbol grid_edge_orientation(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),re=require_complex_real_part(s),im=require_complex_imag_part(s);
  const DefinitionExpr *c=EQ(U(re,R(o.p0)),U(re,R(o.p1))),*d=EQ(U(im,R(o.p0)),U(im,R(o.p1)));
  return E(IMP(R(edge),OR(AND(c,NOT(d)),AND(NOT(c),d))));
}
static Symbol grid_edge_trace_fixed(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),trace=require_axis_trace(s),re=require_complex_real_part(s),im=require_complex_imag_part(s);
  const DefinitionExpr *e=R(o.p0),*w=R(o.p1),*p=P0(e),*q=P1(e);
  return E(IMP(AND(A(edge,e,R(Y)),IN(w,A(trace,p,q))),AND(IMP(EQ(U(re,p),U(re,q)),EQ(U(re,w),U(re,p))),IMP(EQ(U(im,p),U(im,q)),EQ(U(im,w),U(im,p))))));
}
static Symbol grid_transverse_intersection(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),trace=require_axis_trace(s),re=require_complex_real_part(s),im=require_complex_imag_part(s);
  const DefinitionExpr *e=R(o.p0),*f=R(o.p1),*grid=P0(R(Y)),*w=P1(R(Y)),*p=P0(e),*q=P1(e),*r=P0(f),*t=P1(f);
  const DefinitionExpr *edges=AND(A(edge,e,grid),A(edge,f,grid)),*directions=AND(EQ(U(re,p),U(re,q)),EQ(U(im,r),U(im,t)));
  const DefinitionExpr *members=AND(IN(w,A(trace,p,q)),IN(w,A(trace,r,t)));
  return E(IMP(AND(edges,AND(directions,members)),AND(OR(EQ(w,p),EQ(w,q)),OR(EQ(w,r),EQ(w,t)))));
}
static Symbol grid_oriented_trace(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),trace=require_axis_trace(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),neighbor=require_grid_neighbor(s),interval=require_real_interval(s),min=require_real_min(s),max=require_real_max(s);
  Symbol fixed=vertical?re:im,moving=vertical?im:re;
  const DefinitionExpr *e=R(o.p0),*w=R(o.p1),*p=P0(e),*q=P1(e),*a=U(moving,p),*b=U(moving,q);
  const DefinitionExpr *direction=EQ(U(fixed,p),U(fixed,q)),*member=IN(w,A(trace,p,q));
  return E(IMP(AND(A(edge,e,R(Y)),AND(direction,member)),AND(A(neighbor,PAIR(a,b),vertical?P1(R(Y)):P0(R(Y))),AND(EQ(U(fixed,w),U(fixed,p)),IN(U(moving,w),A(interval,A(min,a,b),A(max,a,b)))))));
}
static Symbol grid_vertical_trace(DefinitionState *s){return grid_oriented_trace(s,true);}
static Symbol grid_horizontal_trace(DefinitionState *s){return grid_oriented_trace(s,false);}
static Symbol grid_parallel_intersection(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),trace=require_axis_trace(s),coordinate=vertical?require_complex_real_part(s):require_complex_imag_part(s);
  const DefinitionExpr *e=R(o.p0),*f=R(o.p1),*grid=P0(R(Y)),*w=P1(R(Y)),*p=P0(e),*q=P1(e),*r=P0(f),*t=P1(f);
  const DefinitionExpr *edges=AND(A(edge,e,grid),A(edge,f,grid)),*directions=AND(EQ(U(coordinate,p),U(coordinate,q)),EQ(U(coordinate,r),U(coordinate,t))),*members=AND(IN(w,A(trace,p,q)),IN(w,A(trace,r,t)));
  const DefinitionExpr *matching=OR(AND(EQ(p,r),EQ(q,t)),AND(EQ(p,t),EQ(q,r))),*endpoints=AND(OR(EQ(w,p),EQ(w,q)),OR(EQ(w,r),EQ(w,t)));
  return E(IMP(AND(edges,AND(directions,members)),OR(matching,endpoints)));
}
static Symbol grid_vertical_intersection(DefinitionState *s){return grid_parallel_intersection(s,true);}
static Symbol grid_horizontal_intersection(DefinitionState *s){return grid_parallel_intersection(s,false);}
static Symbol grid_edge_intersection(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),trace=require_axis_trace(s);
  const DefinitionExpr *e=R(o.p0),*f=R(o.p1),*grid=P0(R(Y)),*w=P1(R(Y)),*p=P0(e),*q=P1(e),*r=P0(f),*t=P1(f);
  const DefinitionExpr *edges=AND(A(edge,e,grid),A(edge,f,grid)),*members=AND(IN(w,A(trace,p,q)),IN(w,A(trace,r,t)));
  const DefinitionExpr *matching=OR(AND(EQ(p,r),EQ(q,t)),AND(EQ(p,t),EQ(q,r))),*endpoints=AND(OR(EQ(w,p),EQ(w,q)),OR(EQ(w,r),EQ(w,t)));
  return E(IMP(AND(edges,members),OR(matching,endpoints)));
}
static Symbol upper_coordinates_membership(DefinitionState *s) {
  Operations o=operations(s);Symbol upper=require_upper_coordinates(s),lt=require_real_less(s);
  return E(EQ(IN(R(o.p1),A(upper,R(o.p0),R(Y))),AND(IN(R(o.p1),R(Y)),A(lt,R(o.p0),R(o.p1)))));
}
static Symbol next_coordinate_from_least(DefinitionState *s) {
  Operations o=operations(s);Symbol upper=require_upper_coordinates(s),least=require_real_least(s),real=require_real(s),next=require_next_coordinate(s);
  return E(IMP(AND(U(real,R(o.p0)),AND(IN(R(o.p0),R(Y)),A(least,R(o.p1),A(upper,R(o.p0),R(Y))))),A(next,R(X),R(Y))));
}
static Symbol next_coordinate_tail(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),upper=require_upper_coordinates(s),reals=require_real_set(s),join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *a=R(o.p0),*b=R(o.p1),*tail=A(upper,b,R(Y));
  return E(IMP(AND(R(next),SUBSET(R(Y),R(reals))),AND(EQ(A(upper,a,R(Y)),A(join,tail,U(single,b))),NOT(IN(b,tail)))));
}
static Symbol walk_family_grid_refinement(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),finite=require_finite(s),vertices=require_walk_family_vertices(s),grid=require_coordinate_grid(s),trace=require_walk_trace(s),inside=require_walk_in(s),start=require_walk_start(s),end=require_walk_end(s),edges=require_walk_edges(s),edge=require_grid_edge(s);
  const DefinitionExpr *g=U(grid,U(vertices,R(X))),*old=L(B);
  const DefinitionExpr *ends=AND(EQ(U(start,B),U(start,old)),EQ(U(end,B),U(end,old)));
  const DefinitionExpr *predicate=A(edge,B,L(L(L(g))));
  const DefinitionExpr *refinement=EA(A(inside,B,U(trace,old)),AND(ends,A(edges,B,predicate)));
  return E(IMP(AND(U(finite,R(X)),AI(IN(B,L(R(X))),U(valid,B))),AI(IN(B,L(R(X))),refinement)));
}
/* Refine every member on the same grid, then retain that grid during reduction. */
static Symbol walk_family_simple_grid_refinement(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),finite=require_finite(s),vertices=require_walk_family_vertices(s),grid=require_coordinate_grid(s),trace=require_walk_trace(s),inside=require_walk_in(s),start=require_walk_start(s),end=require_walk_end(s),edges=require_walk_edges(s),edge=require_grid_edge(s),simple=require_vertex_simple_walk(s);
  const DefinitionExpr *g=U(grid,U(vertices,R(X))),*old=L(B);
  const DefinitionExpr *ends=AND(EQ(U(start,B),U(start,old)),EQ(U(end,B),U(end,old)));
  const DefinitionExpr *predicate=A(edge,B,L(L(L(g))));
  const DefinitionExpr *refinement=EA(A(inside,B,U(trace,old)),AND(ends,AND(A(edges,B,predicate),U(simple,B))));
  return E(IMP(AND(U(finite,R(X)),AI(IN(B,L(R(X))),U(valid,B))),AI(IN(B,L(R(X))),refinement)));
}
JORDAN_LAW("walk-family-simple-grid-refinement","A finite family has vertex-simple refinements on one common grid",walk_family_simple_grid_refinement);
static Symbol walk_grid_refinement(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),range=require_function_image(s),grid=require_coordinate_grid(s),trace=require_walk_trace(s),inside=require_walk_in(s),start=require_walk_start(s),end=require_walk_end(s),edges=require_walk_edges(s),edge=require_grid_edge(s);
  const DefinitionExpr *g=U(grid,U(range,R(X))),*ends=AND(EQ(U(start,B),L(U(start,R(X)))),EQ(U(end,B),L(U(end,R(X)))));
  return E(IMP(U(valid,R(X)),EA(A(inside,B,L(U(trace,R(X)))),AND(ends,A(edges,B,A(edge,B,L(L(g))))))));
}
static Symbol walk_simple_grid_refinement(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),simple=require_vertex_simple_walk(s),range=require_function_image(s),grid=require_coordinate_grid(s),trace=require_walk_trace(s),inside=require_walk_in(s),start=require_walk_start(s),end=require_walk_end(s),edges=require_walk_edges(s),edge=require_grid_edge(s);
  const DefinitionExpr *g=U(grid,U(range,R(X))),*ends=AND(EQ(U(start,B),L(U(start,R(X)))),EQ(U(end,B),L(U(end,R(X)))));
  return E(IMP(U(valid,R(X)),EA(A(inside,B,L(U(trace,R(X)))),AND(ends,AND(A(edges,B,A(edge,B,L(L(g)))),U(simple,B))))));
}
static Symbol coordinate_grid_finite(DefinitionState *s) {
  Operations o=operations(s);Symbol grid=require_coordinate_grid(s),finite=require_finite(s);
  return E(IMP(U(finite,R(X)),AND(U(finite,P0(U(grid,R(X)))),U(finite,P1(U(grid,R(X)))))));
}
static Symbol coordinate_grid_contained(DefinitionState *s) {
  Operations o=operations(s);Symbol grid=require_coordinate_grid(s),vertex=require_grid_vertex(s);
  const DefinitionExpr *made=U(grid,R(X));
  return E(IMP(AI(IN(B,L(R(X))),A(vertex,B,L(R(Y)))),AND(SUBSET(P0(made),P0(R(Y))),SUBSET(P1(made),P1(R(Y))))));
}
static Symbol coordinate_grid_real(DefinitionState *s) {
  Operations o=operations(s);Symbol grid=require_coordinate_grid(s),reals=require_real_set(s);
  return E(AND(SUBSET(P0(U(grid,R(X))),R(reals)),SUBSET(P1(U(grid,R(X))),R(reals))));
}
static Symbol coordinate_grid_member(DefinitionState *s) {
  Operations o=operations(s);Symbol grid=require_coordinate_grid(s),vertex=require_grid_vertex(s),complexes=require_complex_set(s);
  return E(IMP(AND(IN(R(Y),R(X)),IN(R(Y),R(complexes))),A(vertex,R(Y),U(grid,R(X)))));
}
static Symbol finite_walk_grid_refinement(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),reals=require_real_set(s),vertex=require_grid_vertex(s),valid=require_rectilinear_walk(s),next=require_natural_successor(s),apply=require_graph_apply(s),trace=require_walk_trace(s),inside=require_walk_in(s),start=require_walk_start(s),end=require_walk_end(s),edges=require_walk_edges(s),edge=require_grid_edge(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y));
  const DefinitionExpr *vertices=AI(IN(B,L(U(next,WC(R(X))))),A(vertex,A(apply,L((R(X))),B),L(R(Y))));
  const DefinitionExpr *premise=AND(AND(U(finite,a),U(finite,b)),AND(AND(SUBSET(a,R(reals)),SUBSET(b,R(reals))),AND(U(valid,R(X)),vertices)));
  const DefinitionExpr *ends=AND(EQ(U(start,B),L(U(start,R(X)))),EQ(U(end,B),L(U(end,R(X)))));
  return E(IMP(premise,EA(A(inside,B,L(U(trace,R(X)))),AND(ends,A(edges,B,A(edge,B,L(L(R(Y)))))))));
}
static Symbol finite_axis_grid_refinement(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),reals=require_real_set(s),vertex=require_grid_vertex(s),aligned=require_axis_aligned(s),trace=require_axis_trace(s),inside=require_walk_in(s),start=require_walk_start(s),end=require_walk_end(s),edges=require_walk_edges(s),edge=require_grid_edge(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*p=V0,*q=V1;
  const DefinitionExpr *premise=AND(AND(U(finite,a),U(finite,b)),AND(AND(SUBSET(a,R(reals)),SUBSET(b,R(reals))),AND(AND(A(vertex,p,R(Y)),A(vertex,q,R(Y))),A(aligned,p,q))));
  const DefinitionExpr *ends=AND(EQ(U(start,B),L(p)),EQ(U(end,B),L(q)));
  return E(IMP(premise,EA(A(inside,B,L(A(trace,p,q))),AND(ends,A(edges,B,A(edge,B,L(L(R(Y)))))))));
}
static Symbol grid_edge_symmetric(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s);
  return E(IMP(A(edge,R(X),R(Y)),A(edge,PAIR(V1,V0),R(Y))));
}
static Symbol finite_grid_refinement(DefinitionState *s,bool vertical,bool ordered) {
  Operations o=operations(s);Symbol finite=require_finite(s),reals=require_real_set(s),real=require_real(s),le=require_real_le(s),segment=vertical?require_vertical_segment(s):require_horizontal_segment(s),image=require_curve_image(s),inside=require_walk_in(s),start=require_walk_start(s),end=require_walk_end(s),pair=require_complex_pair(s),edges=require_walk_edges(s),edge=require_grid_edge(s);
  const DefinitionExpr *a=R(o.p0),*b=R(o.p1),*set=P0(R(Y)),*c=P0(P1(R(Y))),*stationary=P1(P1(R(Y)));
  const DefinitionExpr *members=AND(IN(a,set),IN(b,set));
  const DefinitionExpr *coordinate=AND(U(finite,set),AND(SUBSET(set,R(reals)),ordered?AND(members,A(le,a,b)):members));
  const DefinitionExpr *grid=vertical?PAIR(stationary,set):PAIR(set,stationary),*target=U(image,A(segment,PAIR(a,b),c));
  const DefinitionExpr *first=vertical?A(pair,c,a):A(pair,a,c),*last=vertical?A(pair,c,b):A(pair,b,c);
  const DefinitionExpr *ends=AND(EQ(U(start,B),L(first)),EQ(U(end,B),L(last)));
  return E(IMP(AND(coordinate,AND(U(real,c),IN(c,stationary))),EA(A(inside,B,L(target)),AND(ends,A(edges,B,A(edge,B,L(L(grid))))))));
}
static Symbol finite_horizontal_grid_refinement(DefinitionState *s){return finite_grid_refinement(s,false,true);}
static Symbol finite_vertical_grid_refinement(DefinitionState *s){return finite_grid_refinement(s,true,true);}
static Symbol finite_horizontal_grid_refinement_any_order(DefinitionState *s){return finite_grid_refinement(s,false,false);}
static Symbol finite_vertical_grid_refinement_any_order(DefinitionState *s){return finite_grid_refinement(s,true,false);}
static Symbol grid_edges_disjoint_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),trace=require_axis_trace(s),upair=definition_symbol(s,"set.Upair"),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *p=P0(V0),*q=P1(V0),*r=P0(V1),*t=P1(V1);
  return E(IMP(AND(AND(A(edge,V0,R(Y)),A(edge,V1,R(Y))),A(disjoint,A(upair,p,q),A(upair,r,t))),A(disjoint,A(trace,p,q),A(trace,r,t))));
}
static Symbol grid_neighbor_separated(DefinitionState *s) {
  Operations o=operations(s);Symbol neighbor=require_grid_neighbor(s),less=require_real_less(s);
  return E(IMP(R(neighbor),OR(A(less,V0,V1),A(less,V1,V0))));
}
static Symbol grid_edge_arc(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),curve=require_axis_curve(s),arc=require_plane_arc(s),apply=require_graph_apply(s),image=require_curve_image(s),trace=require_axis_trace(s);
  const DefinitionExpr *f=A(curve,V0,V1);
  return E(IMP(R(edge),AND(U(arc,f),AND(AND(EQ(A(apply,f,ZERO),V0),EQ(A(apply,f,ONE),V1)),EQ(U(image,f),A(trace,V0,V1))))));
}
static Symbol grid_edge_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),trace=require_axis_trace(s);
  const DefinitionExpr *a=A(trace,V0,V1);
  return E(IMP(A(edge,R(X),R(Y)),AND(IN(V0,a),IN(V1,a))));
}
static Symbol grid_edges_excluded_endpoint(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),trace=require_axis_trace(s),inter=require_intersection(s),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *a=V0,*b=V1,*p=P0(a),*q=P1(a),*r=P0(b),*t=P1(b);
  return E(IMP(AND(AND(A(edge,a,R(Y)),A(edge,b,R(Y))),AND(NOT(EQ(p,t)),NOT(EQ(q,t)))),SUBSET(A(inter,A(trace,p,q),A(trace,r,t)),U(single,r))));
}
static Symbol grid_edges_distinct_intersection(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),trace=require_axis_trace(s),inter=require_intersection(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *a=V0,*b=V1,*p=P0(a),*q=P1(a),*r=P0(b),*t=P1(b);
  const DefinitionExpr *different=AND(NOT(AND(EQ(p,r),EQ(q,t))),NOT(AND(EQ(p,t),EQ(q,r))));
  return E(IMP(AND(AND(A(edge,a,R(Y)),A(edge,b,R(Y))),different),SUBSET(A(inter,A(trace,p,q),A(trace,r,t)),A(upair,r,t))));
}
static Symbol grid_lines_membership(DefinitionState *s) {
  Operations o=operations(s);Symbol lines=require_grid_lines(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),complexes=require_complex_set(s);
  return E(EQ(IN(R(Y),R(lines)),AND(IN(R(Y),R(complexes)),OR(IN(U(re,R(Y)),R(o.p0)),IN(U(im,R(Y)),R(o.p1))))));
}
static Symbol grid_cell_nonempty(DefinitionState *s) {
  Operations o=operations(s);Symbol rectangle=require_open_rectangle(s),cell=require_grid_cell(s);
  return E(IMP(R(cell),NOT(EQ(A(rectangle,R(o.p0),R(o.p1)),ZERO))));
}
static Symbol grid_cell_closed_closure(DefinitionState *s) {
  Operations o=operations(s);Symbol cell=require_grid_cell(s),closed=require_closed_rectangle(s),open=require_open_rectangle(s),closure=require_plane_closure(s);
  return E(IMP(R(cell),SUBSET(A(closed,R(o.p0),R(o.p1)),U(closure,A(open,R(o.p0),R(o.p1))))));
}
static Symbol grid_cell_boundary_component(DefinitionState *s) {
  Operations o=operations(s);Symbol cell=require_grid_cell(s),polygon=require_grid_polygon(s),open=require_open_rectangle(s),closed=require_closed_rectangle(s),trace=require_polygon_trace(s),complement=require_plane_complement(s),component=require_path_component(s);
  const DefinitionExpr *c=R(o.p0),*w=R(o.p1),*grid=P0(R(Y)),*p=P1(R(Y)),*outside=U(complement,U(trace,w));
  return E(IMP(AND(AND(A(cell,c,grid),A(polygon,w,grid)),AND(IN(p,A(closed,P0(c),P1(c))),IN(p,outside))),SUBSET(A(open,P0(c),P1(c)),A(component,p,outside))));
}
static Symbol grid_cell_boundary_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol cell=require_grid_cell(s),polygon=require_grid_polygon(s),closed=require_closed_rectangle(s),trace=require_polygon_trace(s),comp=require_plane_complement(s),point=require_grid_cell_point(s),joined=require_path_joined(s);
  const DefinitionExpr *c=R(o.p0),*w=R(o.p1),*grid=P0(R(Y)),*p=P1(R(Y)),*outside=U(comp,U(trace,w));
  return E(IMP(AND(AND(A(cell,c,grid),A(polygon,w,grid)),AND(IN(p,A(closed,P0(c),P1(c))),IN(p,outside))),A(joined,PAIR(p,U(point,c)),outside)));
}
static Symbol grid_closed_cell_component(DefinitionState *s) {
  Operations o=operations(s);Symbol cell=require_grid_cell(s),polygon=require_grid_polygon(s),closed=require_closed_rectangle(s),trace=require_polygon_trace(s),comp=require_plane_complement(s),point=require_grid_cell_point(s),component=require_path_component(s),inter=require_intersection(s);
  const DefinitionExpr *c=R(o.p0),*w=R(o.p1),*outside=U(comp,U(trace,w)),*rectangle=A(closed,P0(c),P1(c));
  return E(IMP(AND(A(cell,c,R(Y)),A(polygon,w,R(Y))),SUBSET(A(inter,rectangle,outside),A(component,U(point,c),outside))));
}
static Symbol grid_cells_common_boundary_equal(DefinitionState *s) {
  Operations o=operations(s);Symbol cell=require_grid_cell(s),polygon=require_grid_polygon(s),closed=require_closed_rectangle(s),trace=require_polygon_trace(s),comp=require_plane_complement(s),component=require_path_component(s),point=require_grid_cell_point(s);
  const DefinitionExpr *c=P0(R(o.p0)),*d=P1(R(o.p0)),*w=R(o.p1),*grid=P0(R(Y)),*p=P1(R(Y)),*outside=U(comp,U(trace,w));
  const DefinitionExpr *shapes=AND(AND(A(cell,c,grid),A(cell,d,grid)),A(polygon,w,grid));
  const DefinitionExpr *member=AND(AND(IN(p,A(closed,P0(c),P1(c))),IN(p,A(closed,P0(d),P1(d)))),IN(p,outside));
  return E(IMP(AND(shapes,member),EQ(A(component,U(point,c),outside),A(component,U(point,d),outside))));
}
static Symbol grid_cells_common_boundary_component(DefinitionState *s) {
  Operations o=operations(s);Symbol cell=require_grid_cell(s),polygon=require_grid_polygon(s),open=require_open_rectangle(s),closed=require_closed_rectangle(s),trace=require_polygon_trace(s),complement=require_plane_complement(s),component=require_path_component(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *c=P0(R(o.p0)),*d=P1(R(o.p0)),*w=R(o.p1),*grid=P0(R(Y)),*p=P1(R(Y)),*outside=U(complement,U(trace,w));
  const DefinitionExpr *shapes=AND(AND(A(cell,c,grid),A(cell,d,grid)),A(polygon,w,grid));
  const DefinitionExpr *point=AND(AND(IN(p,A(closed,P0(c),P1(c))),IN(p,A(closed,P0(d),P1(d)))),IN(p,outside));
  return E(IMP(AND(shapes,point),SUBSET(A(join,A(open,P0(c),P1(c)),A(open,P0(d),P1(d))),A(component,p,outside))));
}
static Symbol grid_edge_interior_vertex(DefinitionState *s) {
  Operations o=operations(s);Symbol interior=require_grid_edge_interior(s),edge=require_grid_edge(s),vertex=require_grid_vertex(s);
  return E(IMP(AND(A(edge,R(o.p0),R(Y)),A(vertex,R(o.p1),R(Y))),NOT(IN(R(o.p1),U(interior,R(o.p0))))));
}
static Symbol grid_edge_interior_disjoint(DefinitionState *s) {
  Operations o=operations(s);Symbol interior=require_grid_edge_interior(s),edge=require_grid_edge(s),same=require_same_grid_edge(s),axis=require_axis_trace(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a=R(o.p0),*b=R(o.p1);
  return E(IMP(AND(AND(A(edge,a,R(Y)),A(edge,b,R(Y))),NOT(A(same,a,b))),A(disjoint,A(axis,P0(a),P1(a)),U(interior,b))));
}
static Symbol grid_cells_unused_edge_component(DefinitionState *s) {
  Operations o=operations(s);Symbol cell=require_grid_cell(s),polygon=require_grid_polygon(s),edge=require_grid_edge(s),omit=require_polygon_omits_edge(s),interior=require_grid_edge_interior(s),open=require_open_rectangle(s),closed=require_closed_rectangle(s),trace=require_polygon_trace(s),comp=require_plane_complement(s),component=require_path_component(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *c=P0(R(o.p0)),*d=P1(R(o.p0)),*w=R(o.p1),*grid=P0(R(Y)),*e=P0(P1(R(Y))),*p=P1(P1(R(Y))),*outside=U(comp,U(trace,w));
  const DefinitionExpr *shapes=AND(AND(A(cell,c,grid),A(cell,d,grid)),A(polygon,w,grid));
  const DefinitionExpr *unused=AND(A(edge,e,grid),A(omit,w,e)),*point=AND(AND(IN(p,A(closed,P0(c),P1(c))),IN(p,A(closed,P0(d),P1(d)))),IN(p,U(interior,e)));
  return E(IMP(AND(shapes,AND(unused,point)),SUBSET(A(join,A(open,P0(c),P1(c)),A(open,P0(d),P1(d))),A(component,p,outside))));
}
static Symbol grid_edge_trace_lines(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),trace=require_axis_trace(s),lines=require_grid_lines(s);
  return E(IMP(R(edge),SUBSET(A(trace,R(o.p0),R(o.p1)),U(lines,R(Y)))));
}
static Symbol grid_vertex_lines(DefinitionState *s) {
  Operations o=operations(s);Symbol vertex=require_grid_vertex(s),lines=require_grid_lines(s);
  return E(IMP(R(vertex),IN(R(X),U(lines,R(Y)))));
}
static Symbol grid_cell_edge_disjoint(DefinitionState *s) {
  Operations o=operations(s);Symbol cell=require_grid_cell(s),edge=require_grid_edge(s),rectangle=require_open_rectangle(s),trace=require_axis_trace(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *c=R(o.p0),*e=R(o.p1);
  return E(IMP(AND(A(cell,c,R(Y)),A(edge,e,R(Y))),A(disjoint,A(rectangle,P0(c),P1(c)),A(trace,P0(e),P1(e)))));
}
static Symbol grid_cell_lines_disjoint(DefinitionState *s) {
  Operations o=operations(s);Symbol cell=require_grid_cell(s),rectangle=require_open_rectangle(s),lines=require_grid_lines(s),disjoint=definition_symbol(s,"set.Disjoint");
  return E(IMP(R(cell),A(disjoint,A(rectangle,R(o.p0),R(o.p1)),U(lines,R(Y)))));
}
static Symbol grid_edge_prefix_arc(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),axis=require_axis_curve(s),apply=require_graph_apply(s),arc=require_walk_arc(s);
  const DefinitionExpr *p=A(apply,R(X),ZERO),*q=A(apply,R(X),ONE);
  return E(IMP(A(edge,PAIR(p,q),R(Y)),A(arc,A(axis,p,q),WP(ONE,R(X)))));
}
static Symbol grid_edges_shared_endpoint(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),trace=require_axis_trace(s),intersect=require_intersection(s),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *p=P0(V0),*q=P1(V0),*r=V1;
  return E(IMP(AND(AND(A(edge,PAIR(p,q),R(Y)),A(edge,PAIR(q,r),R(Y))),NOT(EQ(p,r))),EQ(A(intersect,A(trace,p,q),A(trace,q,r)),U(single,q))));
}
static Symbol next_coordinate_cardinality(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),upper=require_upper_coordinates(s),next=require_next_coordinate(s),reals=require_real_set(s),card=require_cardinality(s),nat=require_natural(s),succ=require_successor(s);
  const DefinitionExpr *a=U(card,A(upper,R(o.p0),R(Y))),*b=U(card,A(upper,R(o.p1),R(Y)));
  return E(IMP(AND(U(finite,R(Y)),AND(SUBSET(R(Y),R(reals)),R(next))),AND(U(nat,b),EQ(a,U(succ,b)))));
}
static Symbol finite_next_coordinate(DefinitionState *s) {
  Operations o=operations(s);Symbol upper=require_upper_coordinates(s),following=require_following_coordinate(s),next=require_next_coordinate(s),finite=require_finite(s),reals=require_real_set(s);
  return E(IMP(AND(U(finite,R(Y)),AND(SUBSET(R(Y),R(reals)),AND(IN(R(X),R(Y)),NOT(EQ(A(upper,R(X),R(Y)),ZERO))))),A(next,PAIR(R(X),A(following,R(X),R(Y))),R(Y))));
}
static Symbol finite_next_coordinate_bounded(DefinitionState *s) {
  Operations o=operations(s);Symbol following=require_following_coordinate(s),next=require_next_coordinate(s),finite=require_finite(s),reals=require_real_set(s),lt=require_real_less(s),le=require_real_le(s);
  const DefinitionExpr *a=R(o.p0),*b=R(o.p1),*c=A(following,a,R(Y));
  return E(IMP(AND(U(finite,R(Y)),AND(SUBSET(R(Y),R(reals)),AND(AND(IN(a,R(Y)),IN(b,R(Y))),A(lt,a,b)))),AND(A(next,PAIR(a,c),R(Y)),A(le,c,b))));
}
static Symbol grid_edge_vertex_endpoint(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),vertex=require_grid_vertex(s),trace=require_axis_trace(s);
  const DefinitionExpr *ends=R(o.p0),*z=R(o.p1),*p=P0(ends),*q=P1(ends);
  return E(IMP(AND(A(edge,ends,R(Y)),AND(A(vertex,z,R(Y)),IN(z,A(trace,p,q)))),OR(EQ(z,p),EQ(z,q))));
}
static Symbol grid_edge_vertices(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),vertex=require_grid_vertex(s);
  return E(IMP(R(edge),AND(A(vertex,R(o.p0),R(Y)),A(vertex,R(o.p1),R(Y)))));
}
static Symbol grid_edge_aligned(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),aligned=require_axis_aligned(s);
  return E(IMP(R(edge),A(aligned,R(o.p0),R(o.p1))));
}


/* Named statements in the public catalogue. */
JORDAN_LAW("grid-cell-point-member","The chosen cell representative belongs to its open interior",grid_cell_point_member);
JORDAN_LAW("adjacent-cell-points-joined","Geometrically adjacent cells across an omitted polygon edge have joined representatives",adjacent_cell_points_joined);
JORDAN_LAW("finite-grid-bracket","A finite real grid brackets each point between an included lower and strict upper bound",finite_grid_bracket);
JORDAN_LAW("finite-grid-cell-cover","Points inside a finite grid bounding rectangle belong to closed grid cells",finite_grid_cell_cover);
JORDAN_LAW("finite-grid-component-cover","Points outside a polygon inside a finite grid box have cell representative components",finite_grid_component_cover);
JORDAN_LAW("grid-cells-membership","Grid cell set membership is canonical record membership and the grid cell predicate",grid_cells_membership);
JORDAN_LAW("grid-cells-finite","Two finite coordinate sets have a finite set of canonical grid cells",grid_cells_finite);
JORDAN_LAW("grid-cells-valid","Members of the grid cell set satisfy the grid cell predicate",grid_cells_valid);
JORDAN_LAW("grid-cell-record-geometry","Canonicalizing a cell preserves its closed rectangle and interior representative",grid_cell_record_geometry);
JORDAN_LAW("grid-cell-record-validity","Canonicalizing a cell preserves its grid validity predicate",grid_cell_record_validity);
JORDAN_LAW("grid-cell-record-member","The canonical record of a valid cell belongs to the grid cell set",grid_cell_record_member);
JORDAN_LAW("finite-grid-set-cover","The canonical finite cell set covers the interior of its bounding rectangle",finite_grid_set_cover);
JORDAN_LAW("framed-grid-component-cover","A framed polygon complement is covered by its finite cell representatives and one exterior component",framed_grid_component_cover);
JORDAN_LAW("finite-grid-set-component-cover","Every complementary component meeting the grid box has a canonical cell representative",finite_grid_set_component_cover);
JORDAN_LAW("next-coordinate-restrict","Consecutive coordinates stay consecutive in a subset containing both endpoints",next_coordinate_restrict);
JORDAN_LAW("grid-neighbor-restrict","Neighboring coordinates stay neighbors when unrelated coordinates are removed",grid_neighbor_restrict);
JORDAN_LAW("grid-edge-restrict","A grid edge survives restriction retaining its endpoint vertices",grid_edge_restrict);
JORDAN_LAW("next-coordinate-union","Adding coordinates outside a consecutive interval preserves consecutiveness",next_coordinate_union);
JORDAN_LAW("next-coordinate-padding","Adjoining outer bounding coordinates preserves a consecutive interval",next_coordinate_padding);
JORDAN_LAW("grid-neighbor-padding","Adjoining outer bounds preserves undirected coordinate adjacency",grid_neighbor_padding);
JORDAN_LAW("grid-vertex-padding","Adding bounding coordinates preserves every existing grid vertex",grid_vertex_padding);
JORDAN_LAW("grid-edge-padding","Adding an outer coordinate frame preserves grid edges inside the bounding rectangle",grid_edge_padding);
JORDAN_LAW("padded-grid-frame","Finite real coordinates and real bounds form a finite padded frame",padded_grid_frame);
JORDAN_LAW("padded-grid-finite","Padding finite coordinate sets preserves finiteness",padded_grid_finite);
JORDAN_LAW("walk-family-grid-refinement","A finite family of valid walks can be refined on one common grid",walk_family_grid_refinement);
JORDAN_LAW("walk-grid-refinement","Every valid rectilinear walk refines in its own finite coordinate grid",walk_grid_refinement);
JORDAN_LAW("coordinate-grid-finite","Finite point sets span finite coordinate grids",coordinate_grid_finite);
JORDAN_LAW("coordinate-grid-contained","The coordinate grid of points already on a grid is contained in that grid",coordinate_grid_contained);
JORDAN_LAW("coordinate-grid-real","Coordinate grids contain only real coordinates",coordinate_grid_real);
JORDAN_LAW("coordinate-grid-member","Each complex member belongs to the grid spanned by its point set",coordinate_grid_member);
JORDAN_LAW("finite-walk-grid-refinement","A finite rectilinear walk admits grid refinement with the same endpoints inside its trace",finite_walk_grid_refinement);
JORDAN_LAW("finite-axis-grid-refinement","An aligned pair of finite-grid vertices admits a grid refinement",finite_axis_grid_refinement);
JORDAN_LAW("grid-edge-symmetric","Grid edges may be traversed in either direction",grid_edge_symmetric);
JORDAN_LAW("finite-horizontal-grid-refinement-any-order","Horizontal grid refinement without endpoint ordering",finite_horizontal_grid_refinement_any_order);
JORDAN_LAW("finite-vertical-grid-refinement-any-order","Vertical grid refinement without endpoint ordering",finite_vertical_grid_refinement_any_order);
JORDAN_LAW("grid-neighbor-symmetric","Coordinate adjacency is symmetric",grid_neighbor_symmetric);
JORDAN_LAW("next-coordinate-interval","A grid coordinate in an adjacent closed interval is an endpoint",next_coordinate_interval);
JORDAN_LAW("grid-neighbor-members","Adjacent coordinates are real members of the coordinate set",grid_neighbor_members);
JORDAN_LAW("grid-neighbor-interval","A grid coordinate between adjacent endpoints equals an endpoint",grid_neighbor_interval);
JORDAN_LAW("grid-edge-vertices","Both endpoints of a grid edge are grid vertices",grid_edge_vertices);
JORDAN_LAW("grid-neighbor-span","A grid coordinate in the unoriented adjacent span is an endpoint",grid_neighbor_span);
JORDAN_LAW("grid-edge-orientation","A grid edge has exactly one orientation",grid_edge_orientation);
JORDAN_LAW("grid-edge-trace-fixed","A grid edge trace preserves its fixed coordinate",grid_edge_trace_fixed);
JORDAN_LAW("grid-transverse-intersection","Transverse grid edges meet only at common endpoints",grid_transverse_intersection);
JORDAN_LAW("next-coordinate-upper-bound","Every later grid coordinate is at least the next coordinate",next_coordinate_upper_bound);
JORDAN_LAW("next-coordinate-unique","The next coordinate from a fixed lower endpoint is unique",next_coordinate_unique);
JORDAN_LAW("next-coordinate-overlap","Overlapping consecutive intervals coincide or meet at endpoints",next_coordinate_overlap);
JORDAN_LAW("grid-neighbor-ordered","Min and max orient neighboring coordinates increasingly",grid_neighbor_ordered);
JORDAN_LAW("grid-neighbor-same-span","Equal adjacent spans have equal unordered endpoints",grid_neighbor_same_span);
JORDAN_LAW("grid-neighbor-overlap","Adjacent spans coincide up to reversal or meet at endpoints",grid_neighbor_overlap);
JORDAN_LAW("grid-vertical-trace","Coordinates of a vertical grid-edge trace",grid_vertical_trace);
JORDAN_LAW("grid-horizontal-trace","Coordinates of a horizontal grid-edge trace",grid_horizontal_trace);
JORDAN_LAW("grid-vertical-intersection","Vertical grid edges coincide or meet at common endpoints",grid_vertical_intersection);
JORDAN_LAW("grid-horizontal-intersection","Horizontal grid edges coincide or meet at common endpoints",grid_horizontal_intersection);
JORDAN_LAW("grid-edge-intersection","Grid edges coincide up to reversal or intersect only at endpoints",grid_edge_intersection);
JORDAN_LAW("upper-coordinates-membership","Membership in coordinates strictly above a point",upper_coordinates_membership);
JORDAN_LAW("next-coordinate-from-least","The least larger coordinate is adjacent",next_coordinate_from_least);
JORDAN_LAW("next-coordinate-tail","Passing the next coordinate removes exactly that member from the upper tail",next_coordinate_tail);
JORDAN_LAW("finite-horizontal-grid-refinement","Refine an ordered horizontal segment into a finite grid walk inside that segment",finite_horizontal_grid_refinement);
JORDAN_LAW("finite-vertical-grid-refinement","Refine an ordered vertical segment into a finite grid walk inside that segment",finite_vertical_grid_refinement);
JORDAN_LAW("walk-simple-grid-refinement","Every finite walk has a vertex-simple refinement in its coordinate grid",walk_simple_grid_refinement);
JORDAN_LAW("grid-edges-disjoint-endpoints","Grid edges with disjoint endpoint sets have disjoint traces",grid_edges_disjoint_endpoints);
JORDAN_LAW("grid-neighbor-separated","Neighbor coordinates are strictly separated in one direction",grid_neighbor_separated);
JORDAN_LAW("grid-edge-arc","A directed grid edge has its exact endpoints and trace as an arc",grid_edge_arc);
JORDAN_LAW("grid-edge-endpoints","A grid edge contains both of its endpoints",grid_edge_endpoints);
JORDAN_LAW("grid-edges-excluded-endpoint","An excluded far endpoint restricts two grid-edge traces to their other endpoint",grid_edges_excluded_endpoint);
JORDAN_LAW("grid-edges-distinct-intersection","Distinct grid edges meet only at endpoints of the second edge",grid_edges_distinct_intersection);
JORDAN_LAW("grid-cell-nonempty","Strict coordinate bounds give a nonempty rectangle",grid_cell_nonempty);
JORDAN_LAW("grid-cell-closed-closure","The closed grid cell lies in the closure of its interior",grid_cell_closed_closure);
JORDAN_LAW("grid-cell-boundary-component","A cell boundary point outside a grid polygon joins the cell interior",grid_cell_boundary_component);
JORDAN_LAW("grid-cells-common-boundary-component","Cells sharing a closed-cell point outside the polygon have interiors in one component",grid_cells_common_boundary_component);
JORDAN_LAW("grid-cell-boundary-joined","Every closed-cell point outside the polygon joins its interior representative",grid_cell_boundary_joined);
JORDAN_LAW("grid-closed-cell-component","A closed cell minus the polygon lies in its representative component",grid_closed_cell_component);
JORDAN_LAW("grid-cells-common-boundary-equal","Cells meeting outside the polygon have equal representative components",grid_cells_common_boundary_equal);
JORDAN_LAW("grid-edge-interior-vertex","The interior of a grid edge contains no grid vertex",grid_edge_interior_vertex);
JORDAN_LAW("grid-edge-interior-disjoint","A distinct grid edge avoids the interior of another grid edge",grid_edge_interior_disjoint);
JORDAN_LAW("grid-cells-unused-edge-component","An interior point of an omitted edge connects the cells whose closures contain it",grid_cells_unused_edge_component);
JORDAN_LAW("grid-lines-membership","Membership in the union of a grid's coordinate lines",grid_lines_membership);
JORDAN_LAW("grid-edge-trace-lines","Every point of a grid edge lies on a grid coordinate line",grid_edge_trace_lines);
JORDAN_LAW("grid-cell-lines-disjoint","The interior of a consecutive grid cell avoids all grid lines",grid_cell_lines_disjoint);
JORDAN_LAW("grid-cell-edge-disjoint","Grid edges avoid the interiors of consecutive grid cells",grid_cell_edge_disjoint);
JORDAN_LAW("grid-vertex-lines","A grid vertex belongs to the grid lines",grid_vertex_lines);
JORDAN_LAW("grid-edge-prefix-arc","The first grid edge parametrizes the one-edge prefix exactly",grid_edge_prefix_arc);
JORDAN_LAW("grid-edges-shared-endpoint","Distinct grid edges joined end to end intersect only at the join",grid_edges_shared_endpoint);
JORDAN_LAW("next-coordinate-cardinality","Advancing to the next coordinate decreases the finite tail cardinality by one",next_coordinate_cardinality);
JORDAN_LAW("finite-next-coordinate","A finite real set has a next coordinate when larger coordinates exist",finite_next_coordinate);
JORDAN_LAW("finite-next-coordinate-bounded","The next coordinate does not pass a given larger member",finite_next_coordinate_bounded);
JORDAN_LAW("grid-neighbor-distinct","Adjacent coordinates are distinct",grid_neighbor_distinct);
JORDAN_LAW("grid-edge-vertex-endpoint","A grid vertex on a grid edge is an endpoint",grid_edge_vertex_endpoint);
JORDAN_LAW("grid-edge-aligned","Grid edges are axis aligned",grid_edge_aligned);

JORDAN_LAW("framed-grid-exterior-component-cover","A framed cell cover retaining the exterior inclusion for its distinguished component",framed_grid_exterior_component_cover);

static Symbol finite_previous_coordinate(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),finite=require_finite(s),reals=require_real_set(s),lt=require_real_less(s);
  const DefinitionExpr *a=R(o.p0),*b=R(o.p1);
  return E(IMP(AND(U(finite,R(Y)),AND(SUBSET(R(Y),R(reals)),AND(AND(IN(a,R(Y)),IN(b,R(Y))),A(lt,a,b)))),EX(A(next,PAIR(B,L(b)),L(R(Y))))));
}
static Symbol finite_coordinate_neighbors(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),finite=require_finite(s),reals=require_real_set(s),lt=require_real_less(s);
  const DefinitionExpr *a=V0,*b=P0(V1),*c=P1(V1),*set=R(Y);
  const DefinitionExpr *given=AND(U(finite,set),AND(SUBSET(set,R(reals)),AND(AND(IN(a,set),AND(IN(b,set),IN(c,set))),AND(A(lt,a,b),A(lt,b,c)))));
  return E(IMP(given,EX(AND(A(next,PAIR(P0(B),L(b)),L(set)),A(next,PAIR(L(b),P1(B)),L(set))))));
}
JORDAN_LAW("finite-previous-coordinate","A finite real set has a preceding coordinate whenever a smaller member exists",finite_previous_coordinate);
JORDAN_LAW("finite-coordinate-neighbors","A strict interior member of a finite real grid has both adjacent coordinates",finite_coordinate_neighbors);

/* X=(outer rectangle, point), Y=grid; output is the local star's two triples. */
static Symbol framed_grid_vertex_neighborhood(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),vertex=require_grid_vertex(s),open=require_open_rectangle(s),pair=require_complex_pair(s);
  const DefinitionExpr *rectangle=V0,*point=V1,*grid=R(Y);
  Symbol frame=finite_grid_box_condition(s,rectangle,grid);
  const DefinitionExpr *given=AND(R(frame),AND(A(vertex,point,grid),IN(point,A(open,P0(rectangle),P1(rectangle)))));
  const DefinitionExpr *h=P0(B),*v=P1(B),*a=P0(h),*b=P0(P1(h)),*c=P1(P1(h)),*d=P0(v),*e=P0(P1(v)),*f=P1(P1(v));
  const DefinitionExpr *coords=AND(AND(A(next,PAIR(a,b),L(P0(grid))),A(next,PAIR(b,c),L(P0(grid)))),AND(A(next,PAIR(d,e),L(P1(grid))),A(next,PAIR(e,f),L(P1(grid)))));
  return E(IMP(given,EX(AND(coords,EQ(L(point),A(pair,b,e))))));
}
JORDAN_LAW("framed-grid-vertex-neighborhood","Every interior vertex of a finite framed grid admits the four-sector coordinate layout",framed_grid_vertex_neighborhood);
