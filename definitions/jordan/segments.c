#include "internal.h"

static Symbol axis_trace_vertical_coordinate(DefinitionState *s) {
  Operations o=operations(s);Symbol re=require_complex_real_part(s),trace=require_axis_trace(s);
  return E(IMP(AND(EQ(U(re,V0),U(re,V1)),IN(R(Y),A(trace,V0,V1))),EQ(U(re,R(Y)),U(re,V0))));
}
static Symbol vertical_isolated_crossing(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),lt=require_real_less(s),pair=require_complex_pair(s),sep=require_plane_point_separated(s),cross=require_ray_crossing(s),trace=require_axis_trace(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *l=P0(V0),*u=P1(V0),*c=V1,*t=P0(R(Y)),*obstacle=P1(R(Y)),*edge=PAIR(A(pair,c,l),A(pair,c,u)),*a=P0(B),*b=P1(B),*left=A(pair,a,L(t)),*right=A(pair,b,L(t));
  return E(IMP(AND(AND(A(lt,l,t),A(lt,t,u)),A(sep,A(pair,c,t),obstacle)),EX(AND(AND(U(real,a),U(real,b)),AND(AND(A(lt,a,L(c)),A(lt,L(c),b)),AND(AND(A(cross,L(edge),left),NOT(A(cross,L(edge),right))),A(disjoint,L(obstacle),A(trace,left,right))))))));
}
static Symbol horizontal_avoiding_straddle(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),lt=require_real_less(s),ball=require_plane_ball(s),pair=require_complex_pair(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),trace=require_axis_trace(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *r=P0(R(Y)),*obstacle=P1(R(Y)),*a=P0(B),*b=P1(B),*cx=L(U(re,R(X))),*height=L(U(im,R(X))),*neighborhood=A(ball,L(R(X)),L(r)),*left=A(pair,a,height),*right=A(pair,b,height);
  return E(IMP(AND(A(lt,ZERO,r),A(disjoint,obstacle,A(ball,R(X),r))),EX(AND(AND(U(real,a),U(real,b)),AND(AND(A(lt,a,cx),A(lt,cx,b)),AND(AND(IN(left,neighborhood),IN(right,neighborhood)),A(disjoint,L(obstacle),A(trace,left,right))))))));
}
static Symbol horizontal_ball_straddle(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),lt=require_real_less(s),ball=require_plane_ball(s),pair=require_complex_pair(s),re=require_complex_real_part(s),im=require_complex_imag_part(s);
  const DefinitionExpr *a=P0(B),*b=P1(B),*center=L(R(X)),*cx=L(U(re,R(X))),*t=L(U(im,R(X))),*neighborhood=A(ball,center,L(R(Y)));
  return E(IMP(A(lt,ZERO,R(Y)),EX(AND(AND(U(real,a),U(real,b)),AND(AND(A(lt,a,cx),A(lt,cx,b)),AND(IN(A(pair,a,t),neighborhood),IN(A(pair,b,t),neighborhood)))))));
}
static Symbol axis_trace_avoiding_ball(DefinitionState *s) {
  Operations o=operations(s);Symbol aligned=require_axis_aligned(s),trace=require_axis_trace(s),ball=require_plane_ball(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *set=P0(R(Y)),*neighborhood=A(ball,P0(P1(R(Y))),P1(P1(R(Y))));
  return E(IMP(AND(A(disjoint,set,neighborhood),AND(A(aligned,V0,V1),AND(IN(V0,neighborhood),IN(V1,neighborhood)))),A(disjoint,set,A(trace,V0,V1))));
}
static Symbol vertical_ray_crossing_step(DefinitionState *s) {
  Operations o=operations(s);Symbol cross=require_ray_crossing(s),pair=require_complex_pair(s),le=require_real_le(s),lt=require_real_less(s);
  const DefinitionExpr *l=P0(V0),*u=P1(V0),*c=V1,*a=P0(P0(R(Y))),*b=P1(P0(R(Y))),*t=P1(R(Y));
  const DefinitionExpr *edge=PAIR(A(pair,c,l),A(pair,c,u));
  return E(IMP(AND(AND(A(le,l,t),A(lt,t,u)),AND(A(lt,a,c),A(le,c,b))),AND(A(cross,edge,A(pair,a,t)),NOT(A(cross,edge,A(pair,b,t))))));
}
static Symbol horizontal_edge_endpoint_change(DefinitionState *s) {
  Operations o=operations(s);Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),trace=require_axis_trace(s),delta=require_ray_endpoint_change(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*aligned=AND(EQ(U(im,V0),U(im,V1)),EQ(U(re,a),U(re,b)));
  return E(IMP(AND(aligned,A(disjoint,A(trace,V0,V1),A(trace,a,b))),EQ(A(delta,V0,R(Y)),A(delta,V1,R(Y)))));
}
static Symbol horizontal_edge_gap_sides(DefinitionState *s) {
  Operations o=operations(s);Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),le=require_real_le(s),lt=require_real_less(s),trace=require_axis_trace(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*height=U(im,V0),*x=U(re,a);
  const DefinitionExpr *aligned=AND(EQ(U(im,V0),U(im,V1)),EQ(U(re,a),U(re,b))),*gap=AND(A(lt,U(im,a),height),A(le,height,U(im,b)));
  return E(IMP(AND(aligned,AND(A(disjoint,A(trace,V0,V1),A(trace,a,b)),gap)),EQ(A(lt,x,U(re,V0)),A(lt,x,U(re,V1)))));
}
static Symbol horizontal_edge_vertical_intersection(DefinitionState *s) {
  Operations o=operations(s);Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),le=require_real_le(s),lt=require_real_less(s),trace=require_axis_trace(s),pair=require_complex_pair(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*x=U(re,a),*h=U(im,V0),*p=A(pair,x,h);
  const DefinitionExpr *aligned=AND(EQ(U(im,V0),U(im,V1)),EQ(U(re,a),U(re,b)));
  const DefinitionExpr *horizontal=AND(A(le,U(re,V0),x),A(lt,x,U(re,V1))),*vertical=AND(A(lt,U(im,a),h),A(le,h,U(im,b)));
  return E(IMP(AND(aligned,AND(horizontal,vertical)),AND(IN(p,A(trace,V0,V1)),IN(p,A(trace,a,b)))));
}
static Symbol segment_parameter_continuous(DefinitionState *s) {
  Symbol segment=require_segment_parameter(s),cont=require_real_continuous(s);
  return E(U(cont,A(segment,R(X),R(Y))));
}
static Symbol coordinate_segment_arc(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol op=vertical?require_vertical_segment(s):require_horizontal_segment(s),arc=require_plane_arc(s),less=require_real_less(s);
  return E(IMP(A(less,V0,V1),U(arc,A(op,R(X),R(Y)))));
}
static Symbol horizontal_segment_arc(DefinitionState *s){return coordinate_segment_arc(s,false);}
static Symbol vertical_segment_arc(DefinitionState *s){return coordinate_segment_arc(s,true);}
static Symbol coordinate_segment_arc_any_order(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol op=vertical?require_vertical_segment(s):require_horizontal_segment(s),arc=require_plane_arc(s),less=require_real_less(s);
  return E(IMP(OR(A(less,V0,V1),A(less,V1,V0)),U(arc,A(op,R(X),R(Y)))));
}
static Symbol horizontal_segment_arc_any_order(DefinitionState *s){return coordinate_segment_arc_any_order(s,false);}
static Symbol vertical_segment_arc_any_order(DefinitionState *s){return coordinate_segment_arc_any_order(s,true);}
static Symbol segment_parameter_injective_any_order(DefinitionState *s) {
  Operations o=operations(s);Symbol segment=require_segment_parameter(s),injective=require_graph_injective_on(s),reals=require_real_set(s),less=require_real_less(s);
  return E(IMP(OR(A(less,R(X),R(Y)),A(less,R(Y),R(X))),A(injective,A(segment,R(X),R(Y)),R(reals))));
}
static Symbol segment_parameter_recovery(DefinitionState *s) {
  Operations o=operations(s);Symbol segment=require_segment_parameter(s),apply=require_graph_apply(s),real=require_real(s),less=require_real_less(s),sub=require_real_sub(s),mul=require_real_mul(s),inv=require_real_inv(s);
  const DefinitionExpr *value=A(apply,A(segment,V0,V1),R(Y));
  return E(IMP(AND(A(less,V0,V1),U(real,R(Y))),EQ(A(mul,A(sub,value,V0),U(inv,A(sub,V1,V0))),R(Y))));
}
static Symbol segment_parameter_injective(DefinitionState *s) {
  Operations o=operations(s);Symbol segment=require_segment_parameter(s),injective=require_graph_injective_on(s),reals=require_real_set(s),less=require_real_less(s);
  return E(IMP(A(less,R(X),R(Y)),A(injective,A(segment,R(X),R(Y)),R(reals))));
}
static Symbol segment_parameter_value(DefinitionState *s) {
  Operations o=operations(s);Symbol segment=require_segment_parameter(s),apply=require_graph_apply(s),real=require_real(s),add=require_real_add(s),mul=require_real_mul(s),sub=require_real_sub(s);
  return E(IMP(U(real,R(Y)),EQ(A(apply,A(segment,V0,V1),R(Y)),A(add,A(mul,A(sub,V1,V0),R(Y)),V0))));
}
static Symbol coordinate_segment_reversal(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol segment=vertical?require_vertical_segment(s):require_horizontal_segment(s),image=require_curve_image(s);
  return E(EQ(U(image,A(segment,R(X),R(Y))),U(image,A(segment,PAIR(V1,V0),R(Y)))));
}
static Symbol horizontal_segment_reversal(DefinitionState *s){return coordinate_segment_reversal(s,false);}
static Symbol vertical_segment_reversal(DefinitionState *s){return coordinate_segment_reversal(s,true);}
static Symbol segment_parameter_reversal(DefinitionState *s) {
  Operations o=operations(s);Symbol segment=require_segment_parameter(s),apply=require_graph_apply(s),real=require_real(s),reverse=require_unit_reverse(s);
  return E(IMP(U(real,R(Y)),EQ(A(apply,A(segment,V0,V1),R(Y)),A(apply,A(segment,V1,V0),U(reverse,R(Y))))));
}
static Symbol segment_parameter_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol segment=require_segment_parameter(s),apply=require_graph_apply(s),to=require_to_real(s);const DefinitionExpr *curve=A(segment,R(X),R(Y));
  return E(AND(EQ(A(apply,curve,ZERO),U(to,R(X))),EQ(A(apply,curve,ONE),U(to,R(Y)))));
}
static Symbol coordinate_segment_covers(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol segment=vertical?require_vertical_segment(s):require_horizontal_segment(s),image=require_curve_image(s),interval=require_real_interval(s),pair=require_complex_pair(s);
  const DefinitionExpr *fixed=P0(R(Y)),*z=P1(R(Y));
  return E(IMP(IN(z,A(interval,V0,V1)),IN(A(pair,vertical?fixed:z,vertical?z:fixed),U(image,A(segment,R(X),fixed)))));
}
static Symbol horizontal_segment_covers(DefinitionState *s){return coordinate_segment_covers(s,false);}
static Symbol vertical_segment_covers(DefinitionState *s){return coordinate_segment_covers(s,true);}
static Symbol coordinate_segment_contains(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol segment=vertical?require_vertical_segment(s):require_horizontal_segment(s),image=require_curve_image(s),interval=require_real_interval(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),to=require_to_real(s),complexes=require_complex_set(s);
  const DefinitionExpr *fixed=P0(R(Y)),*z=P1(R(Y));
  return E(IMP(AND(IN(z,R(complexes)),AND(EQ(U(vertical?re:im,z),U(to,fixed)),IN(U(vertical?im:re,z),A(interval,V0,V1)))),IN(z,U(image,A(segment,R(X),fixed)))));
}
static Symbol horizontal_segment_contains(DefinitionState *s){return coordinate_segment_contains(s,false);}
static Symbol vertical_segment_contains(DefinitionState *s){return coordinate_segment_contains(s,true);}
static Symbol segment_parameter_covers(DefinitionState *s) {
  Operations o=operations(s);Symbol segment=require_segment_parameter(s),apply=require_graph_apply(s),unit=require_real_unit_interval(s),interval=require_real_interval(s);
  return E(IMP(IN(R(Y),A(interval,V0,V1)),EA(IN(B,L(R(unit))),EQ(A(apply,A(segment,L(V0),L(V1)),B),L(R(Y))))));
}
static Symbol segment_parameter_inverse(DefinitionState *s) {
  Operations o=operations(s);Symbol segment=require_segment_parameter(s),apply=require_graph_apply(s),unit=require_real_unit_interval(s),interval=require_real_interval(s),lt=require_real_less(s),sub=require_real_sub(s),mul=require_real_mul(s),inv=require_real_inv(s);
  const DefinitionExpr *t=A(mul,A(sub,R(Y),V0),U(inv,A(sub,V1,V0)));
  return E(IMP(AND(A(lt,V0,V1),IN(R(Y),A(interval,V0,V1))),AND(IN(t,R(unit)),EQ(A(apply,A(segment,V0,V1),t),R(Y)))));
}
static Symbol segment_parameter_range(DefinitionState *s) {
  Operations o=operations(s);Symbol segment=require_segment_parameter(s),apply=require_graph_apply(s),unit=require_real_unit_interval(s),interval=require_real_interval(s),min=require_real_min(s),max=require_real_max(s);
  return E(IMP(IN(R(Y),R(unit)),IN(A(apply,A(segment,V0,V1),R(Y)),A(interval,A(min,V0,V1),A(max,V0,V1)))));
}
static Symbol coordinate_value_challenge(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol curve=vertical?require_vertical_curve(s):require_horizontal_curve(s),apply=require_graph_apply(s),real=require_real(s),pair=require_complex_pair(s);
  return E(IMP(U(real,R(Y)),EQ(A(apply,U(curve,R(X)),R(Y)),A(pair,vertical?R(X):R(Y),vertical?R(Y):R(X)))));
}
static Symbol horizontal_value(DefinitionState *s){return coordinate_value_challenge(s,false);}
static Symbol vertical_value(DefinitionState *s){return coordinate_value_challenge(s,true);}
static Symbol coordinate_segment_continuous(DefinitionState *s,bool vertical) {
  Symbol curve=vertical?require_vertical_segment(s):require_horizontal_segment(s),continuous=require_real_complex_continuous(s);
  return E(U(continuous,A(curve,R(X),R(Y))));
}
static Symbol horizontal_segment_continuous(DefinitionState *s){return coordinate_segment_continuous(s,false);}
static Symbol vertical_segment_continuous(DefinitionState *s){return coordinate_segment_continuous(s,true);}
static Symbol coordinate_segment_value(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol curve=vertical?require_vertical_segment(s):require_horizontal_segment(s),segment=require_segment_parameter(s),apply=require_graph_apply(s),real=require_real(s),pair=require_complex_pair(s);
  const DefinitionExpr *a=A(o.p0,V0,V0),*b=A(o.p1,V0,V0),*value=A(apply,A(segment,a,b),R(Y));
  return E(IMP(U(real,R(Y)),EQ(A(apply,A(curve,V0,V1),R(Y)),A(pair,vertical?V1:value,vertical?value:V1))));
}
static Symbol horizontal_segment_value(DefinitionState *s){return coordinate_segment_value(s,false);}
static Symbol vertical_segment_value(DefinitionState *s){return coordinate_segment_value(s,true);}
static Symbol coordinate_segment_endpoints(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol curve=vertical?require_vertical_segment(s):require_horizontal_segment(s),apply=require_graph_apply(s),pair=require_complex_pair(s);
  const DefinitionExpr *f=A(curve,R(X),R(Y));
  return E(AND(EQ(A(apply,f,ZERO),A(pair,vertical?R(Y):V0,vertical?V0:R(Y))),EQ(A(apply,f,ONE),A(pair,vertical?R(Y):V1,vertical?V1:R(Y)))));
}
static Symbol horizontal_segment_endpoints(DefinitionState *s){return coordinate_segment_endpoints(s,false);}
static Symbol vertical_segment_endpoints(DefinitionState *s){return coordinate_segment_endpoints(s,true);}
static Symbol coordinate_segment_ball(DefinitionState *s,bool vertical,bool path) {
  Operations o=operations(s);Symbol segment=vertical?require_vertical_segment(s):require_horizontal_segment(s),pair=require_complex_pair(s),ball=require_plane_ball(s),image=require_curve_image(s),pathop=require_path_in(s);
  const DefinitionExpr *h=P0(R(Y)),*center=P0(P1(R(Y))),*r=P1(P1(R(Y))),*set=A(ball,center,r),*curve=A(segment,R(X),h);
  const DefinitionExpr *a=A(pair,vertical?h:R(o.p0),vertical?R(o.p0):h),*b=A(pair,vertical?h:R(o.p1),vertical?R(o.p1):h);
  return E(IMP(AND(IN(a,set),IN(b,set)),path?A(pathop,curve,set):SUBSET(U(image,curve),set)));
}
static Symbol horizontal_segment_ball(DefinitionState *s){return coordinate_segment_ball(s,false,false);}
static Symbol vertical_segment_ball(DefinitionState *s){return coordinate_segment_ball(s,true,false);}
static Symbol horizontal_path_ball(DefinitionState *s){return coordinate_segment_ball(s,false,true);}
static Symbol vertical_path_ball(DefinitionState *s){return coordinate_segment_ball(s,true,true);}
static Symbol axis_curve_continuous(DefinitionState *s) {
  Symbol curve=require_axis_curve(s),continuous=require_real_complex_continuous(s);
  return E(U(continuous,A(curve,R(X),R(Y))));
}
static Symbol axis_curve_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol curve=require_axis_curve(s),aligned=require_axis_aligned(s),apply=require_graph_apply(s),to=require_to_cpx(s);const DefinitionExpr *f=A(curve,R(X),R(Y));
  return E(IMP(A(aligned,R(X),R(Y)),AND(EQ(A(apply,f,ZERO),U(to,R(X))),EQ(A(apply,f,ONE),U(to,R(Y))))));
}
static Symbol axis_trace_symmetric(DefinitionState *s) {
  Operations o=operations(s);Symbol trace=require_axis_trace(s),aligned=require_axis_aligned(s);
  return E(IMP(A(aligned,R(X),R(Y)),EQ(A(trace,R(X),R(Y)),A(trace,R(Y),R(X)))));
}
static Symbol axis_trace_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol trace=require_axis_trace(s),aligned=require_axis_aligned(s),to=require_to_cpx(s);const DefinitionExpr *a=A(trace,R(X),R(Y));
  return E(IMP(A(aligned,R(X),R(Y)),AND(IN(U(to,R(X)),a),IN(U(to,R(Y)),a))));
}
static Symbol axis_trace_connected(DefinitionState *s) {
  Symbol trace=require_axis_trace(s),connected=require_plane_connected(s);
  return E(U(connected,A(trace,R(X),R(Y))));
}
static Symbol axis_trace_compact(DefinitionState *s) {
  Symbol trace=require_axis_trace(s),compact=require_plane_compact(s);
  return E(U(compact,A(trace,R(X),R(Y))));
}
static Symbol axis_trace_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol trace=require_axis_trace(s),aligned=require_axis_aligned(s),to=require_to_cpx(s),joined=require_path_joined(s);
  return E(IMP(A(aligned,R(X),R(Y)),A(joined,PAIR(U(to,R(X)),U(to,R(Y))),A(trace,R(X),R(Y)))));
}
static Symbol axis_trace_ball(DefinitionState *s) {
  Operations o=operations(s);Symbol aligned=require_axis_aligned(s),trace=require_axis_trace(s),ball=require_plane_ball(s);
  const DefinitionExpr *ambient=A(ball,P0(R(Y)),P1(R(Y))),*a=R(o.p0),*b=R(o.p1);
  return E(IMP(AND(A(aligned,a,b),AND(IN(a,ambient),IN(b,ambient))),SUBSET(A(trace,a,b),ambient)));
}
static Symbol coordinate_segment_coordinates(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol op=vertical?require_vertical_segment(s):require_horizontal_segment(s),image=require_curve_image(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),to=require_to_real(s),interval=require_real_interval(s),min=require_real_min(s),max=require_real_max(s);
  const DefinitionExpr *fixed=P0(R(Y)),*z=P1(R(Y)),*a=R(o.p0),*b=R(o.p1);
  return E(IMP(IN(z,U(image,A(op,R(X),fixed))),AND(EQ(U(vertical?re:im,z),U(to,fixed)),IN(U(vertical?im:re,z),A(interval,A(min,a,b),A(max,a,b))))));
}
static Symbol vertical_segment_coordinates(DefinitionState *s){return coordinate_segment_coordinates(s,true);}
static Symbol horizontal_segment_coordinates(DefinitionState *s){return coordinate_segment_coordinates(s,false);}

static Symbol axis_trace_complex(DefinitionState *s) {
  Operations o=operations(s);Symbol trace=require_axis_trace(s),complexes=require_complex_set(s);
  return E(SUBSET(R(trace),R(complexes)));
}
static Symbol coordinate_grid_edge(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol pair=require_complex_pair(s),real=require_real(s),neighbor=require_grid_neighbor(s),edge=require_grid_edge(s);
  const DefinitionExpr *a=R(o.p0),*b=R(o.p1),*fixed=P0(R(Y)),*grid=P1(R(Y)),*varying=vertical?P1(grid):P0(grid),*stationary=vertical?P0(grid):P1(grid);
  const DefinitionExpr *p=A(pair,vertical?fixed:a,vertical?a:fixed),*q=A(pair,vertical?fixed:b,vertical?b:fixed);
  return E(IMP(AND(A(neighbor,PAIR(a,b),varying),AND(U(real,fixed),IN(fixed,stationary))),A(edge,PAIR(p,q),grid)));
}
static Symbol horizontal_grid_edge(DefinitionState *s){return coordinate_grid_edge(s,false);}
static Symbol vertical_grid_edge(DefinitionState *s){return coordinate_grid_edge(s,true);}
static Symbol grid_trace_containment(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol edge=require_grid_edge(s),trace=require_axis_trace(s),image=require_curve_image(s),segment=vertical?require_vertical_segment(s):require_horizontal_segment(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),interval=require_real_interval(s);
  const DefinitionExpr *e=R(o.p0),*grid=R(o.p1),*p=P0(e),*q=P1(e),*c=U(vertical?re:im,p),*d=U(vertical?re:im,q),*u=U(vertical?im:re,p),*v=U(vertical?im:re,q),*bounds=A(interval,P0(R(Y)),P1(R(Y)));
  return E(IMP(AND(A(edge,e,grid),AND(EQ(c,d),AND(IN(u,bounds),IN(v,bounds)))),SUBSET(A(trace,p,q),U(image,A(segment,R(Y),c)))));
}
static Symbol horizontal_grid_trace_containment(DefinitionState *s){return grid_trace_containment(s,false);}
static Symbol vertical_grid_trace_containment(DefinitionState *s){return grid_trace_containment(s,true);}
static Symbol coordinate_segment_rectangle(DefinitionState *s,bool vertical,bool path,bool closed) {
  Operations o=operations(s);Symbol segment=vertical?require_vertical_segment(s):require_horizontal_segment(s),pair=require_complex_pair(s),rectangle=closed?require_closed_rectangle(s):require_open_rectangle(s),image=require_curve_image(s),pathop=require_path_in(s);
  const DefinitionExpr *h=P0(R(Y)),*limits=P1(R(Y)),*set=A(rectangle,P0(limits),P1(limits)),*curve=A(segment,R(X),h);
  const DefinitionExpr *a=A(pair,vertical?h:R(o.p0),vertical?R(o.p0):h),*b=A(pair,vertical?h:R(o.p1),vertical?R(o.p1):h);
  return E(IMP(AND(IN(a,set),IN(b,set)),path?A(pathop,curve,set):SUBSET(U(image,curve),set)));
}
static Symbol horizontal_segment_rectangle(DefinitionState *s){return coordinate_segment_rectangle(s,false,false,false);}
static Symbol vertical_segment_rectangle(DefinitionState *s){return coordinate_segment_rectangle(s,true,false,false);}
static Symbol horizontal_path_rectangle(DefinitionState *s){return coordinate_segment_rectangle(s,false,true,false);}
static Symbol vertical_path_rectangle(DefinitionState *s){return coordinate_segment_rectangle(s,true,true,false);}
static Symbol coordinate_edge_interior_point(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol real=require_real(s),lt=require_real_less(s),pair=require_complex_pair(s),interior=require_grid_edge_interior(s);
  const DefinitionExpr *a=R(o.p0),*b=R(o.p1),*c=P0(R(Y)),*t=P1(R(Y));
  const DefinitionExpr *p=A(pair,vertical?c:a,vertical?a:c),*q=A(pair,vertical?c:b,vertical?b:c),*z=A(pair,vertical?c:t,vertical?t:c);
  return E(IMP(AND(AND(AND(U(real,a),U(real,b)),AND(U(real,c),U(real,t))),AND(A(lt,a,t),A(lt,t,b))),IN(z,U(interior,PAIR(p,q)))));
}
static Symbol horizontal_edge_interior_point(DefinitionState *s){return coordinate_edge_interior_point(s,false);}
static Symbol vertical_edge_interior_point(DefinitionState *s){return coordinate_edge_interior_point(s,true);}
static Symbol common_side_witness(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol real=require_real(s),lt=require_real_less(s),pair=require_complex_pair(s),closed=require_closed_rectangle(s),interior=require_grid_edge_interior(s);
  const DefinitionExpr *a=R(o.p0),*b=P0(R(o.p1)),*c=P1(R(o.p1)),*d=P0(R(Y)),*e=P1(R(Y));
  const DefinitionExpr *types=AND(AND(U(real,a),U(real,b)),AND(U(real,c),AND(U(real,d),U(real,e))));
  const DefinitionExpr *order=AND(AND(A(lt,a,b),A(lt,b,c)),A(lt,d,e)),*left=PAIR(a,b),*right=PAIR(b,c);
  const DefinitionExpr *first=A(closed,vertical?left:R(Y),vertical?R(Y):left),*second=A(closed,vertical?right:R(Y),vertical?R(Y):right);
  const DefinitionExpr *p=A(pair,vertical?b:d,vertical?d:b),*q=A(pair,vertical?b:e,vertical?e:b),*edge=PAIR(p,q);
  return E(IMP(AND(types,order),EX(AND(AND(IN(B,L(first)),IN(B,L(second))),IN(B,U(interior,L(edge)))))));
}
static Symbol horizontal_common_side_witness(DefinitionState *s){return common_side_witness(s,false);}
static Symbol vertical_common_side_witness(DefinitionState *s){return common_side_witness(s,true);}
static Symbol grid_cell_crossing(DefinitionState *s,bool vertical,bool representatives) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),polygon=require_grid_polygon(s),omit=require_polygon_omits_edge(s),pair=require_complex_pair(s),open=require_open_rectangle(s),trace=require_polygon_trace(s),comp=require_plane_complement(s),component=require_path_component(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *triple=R(o.p0),*span=R(o.p1),*a=P0(triple),*b=P0(P1(triple)),*c=P1(P1(triple)),*d=P0(span),*e=P1(span),*grid=P0(R(Y)),*w=P1(R(Y));
  const DefinitionExpr *left=PAIR(a,b),*right=PAIR(b,c),*normal=vertical?P0(grid):P1(grid),*varying=vertical?P1(grid):P0(grid);
  const DefinitionExpr *edge=PAIR(A(pair,vertical?b:d,vertical?d:b),A(pair,vertical?b:e,vertical?e:b));
  const DefinitionExpr *conditions=AND(AND(A(next,left,normal),A(next,right,normal)),A(next,span,varying)),*outside=U(comp,U(trace,w));
  const DefinitionExpr *united=A(join,A(open,vertical?left:span,vertical?span:left),A(open,vertical?right:span,vertical?span:right));
  const DefinitionExpr *guard=AND(conditions,AND(A(polygon,w,grid),A(omit,w,edge)));
  if(representatives){
    Symbol point=require_grid_cell_point(s),joined=require_path_joined(s);
    const DefinitionExpr *first=PAIR(vertical?left:span,vertical?span:left),*second=PAIR(vertical?right:span,vertical?span:right);
    return E(IMP(guard,A(joined,PAIR(U(point,first),U(point,second)),outside)));
  }
  return E(IMP(guard,EX(AND(IN(B,L(outside)),SUBSET(L(united),A(component,B,L(outside)))))));
}
static Symbol horizontal_grid_cell_crossing(DefinitionState *s){return grid_cell_crossing(s,false,false);}
static Symbol vertical_grid_cell_crossing(DefinitionState *s){return grid_cell_crossing(s,true,false);}
static Symbol horizontal_cell_points_joined(DefinitionState *s){return grid_cell_crossing(s,false,true);}
static Symbol vertical_cell_points_joined(DefinitionState *s){return grid_cell_crossing(s,true,true);}

/* Named statements in the public catalogue. */
JORDAN_LAW("horizontal-cell-points-joined","Chosen points across an omitted horizontal cell side are path joined",horizontal_cell_points_joined);
JORDAN_LAW("vertical-cell-points-joined","Chosen points across an omitted vertical cell side are path joined",vertical_cell_points_joined);
JORDAN_LAW("axis-trace-vertical-coordinate","Vertical axis traces preserve the real coordinate",axis_trace_vertical_coordinate);
JORDAN_LAW("vertical-isolated-crossing","An isolated interior height of a vertical edge admits a crossing avoiding the obstacle",vertical_isolated_crossing);
JORDAN_LAW("horizontal-avoiding-straddle","An avoiding ball supplies a horizontal straddling segment avoiding the same set",horizontal_avoiding_straddle);
JORDAN_LAW("horizontal-ball-straddle","Every positive-radius ball has horizontal points on both sides of its center",horizontal_ball_straddle);
JORDAN_LAW("axis-trace-avoiding-ball","A segment inside an avoiding ball avoids the same set",axis_trace_avoiding_ball);
JORDAN_LAW("vertical-ray-crossing-step","A rightward move across a vertical half-open span loses its crossing",vertical_ray_crossing_step);
JORDAN_LAW("horizontal-edge-endpoint-change","Disjoint horizontal edges have equal endpoint contributions during a vertical move",horizontal_edge_endpoint_change);
JORDAN_LAW("horizontal-edge-gap-sides","A horizontal edge avoiding a vertical move has equal endpoint side tests in the height gap",horizontal_edge_gap_sides);
JORDAN_LAW("horizontal-edge-vertical-intersection","A horizontal edge straddling a vertical move shares their coordinate intersection",horizontal_edge_vertical_intersection);
JORDAN_LAW("horizontal-segment-ball","horizontal segment ball",horizontal_segment_ball);
JORDAN_LAW("vertical-segment-ball","vertical segment ball",vertical_segment_ball);
JORDAN_LAW("horizontal-path-ball","horizontal path ball",horizontal_path_ball);
JORDAN_LAW("vertical-path-ball","vertical path ball",vertical_path_ball);
JORDAN_LAW("axis-curve-continuous","axis curve continuous",axis_curve_continuous);
JORDAN_LAW("axis-curve-endpoints","axis curve endpoints",axis_curve_endpoints);
JORDAN_LAW("axis-trace-symmetric","Aligned axis traces are symmetric",axis_trace_symmetric);
JORDAN_LAW("axis-trace-endpoints","axis trace endpoints",axis_trace_endpoints);
JORDAN_LAW("axis-trace-connected","axis trace connected",axis_trace_connected);
JORDAN_LAW("axis-trace-compact","axis trace compact",axis_trace_compact);
JORDAN_LAW("axis-trace-joined","axis trace joined",axis_trace_joined);
JORDAN_LAW("vertical-segment-coordinates","Coordinate bounds for points on a vertical segment",vertical_segment_coordinates);
JORDAN_LAW("horizontal-segment-coordinates","Coordinate bounds for points on a horizontal segment",horizontal_segment_coordinates);
JORDAN_LAW("axis-trace-complex","Axis traces consist of complex points",axis_trace_complex);
JORDAN_LAW("horizontal-grid-edge","Neighboring coordinates embedded horizontally form a grid edge",horizontal_grid_edge);
JORDAN_LAW("vertical-grid-edge","Neighboring coordinates embedded vertically form a grid edge",vertical_grid_edge);
JORDAN_LAW("horizontal-grid-trace-containment","A horizontal grid edge stays inside a segment containing its endpoint coordinates",horizontal_grid_trace_containment);
JORDAN_LAW("vertical-grid-trace-containment","A vertical grid edge stays inside a segment containing its endpoint coordinates",vertical_grid_trace_containment);
JORDAN_LAW("horizontal-segment-rectangle","Horizontal segments between rectangle points stay inside",horizontal_segment_rectangle);
JORDAN_LAW("vertical-segment-rectangle","Vertical segments between rectangle points stay inside",vertical_segment_rectangle);
JORDAN_LAW("horizontal-path-rectangle","Horizontal segments between rectangle points are paths inside",horizontal_path_rectangle);
JORDAN_LAW("vertical-path-rectangle","Vertical segments between rectangle points are paths inside",vertical_path_rectangle);
JORDAN_LAW("horizontal-edge-interior-point","A strictly intermediate coordinate gives an interior point of an axis edge",horizontal_edge_interior_point);
JORDAN_LAW("vertical-edge-interior-point","A strictly intermediate coordinate gives an interior point of an axis edge",vertical_edge_interior_point);
JORDAN_LAW("horizontal-common-side-witness","Two nondegenerate rectangles sharing a horizontal side have a common edge-interior point",horizontal_common_side_witness);
JORDAN_LAW("vertical-common-side-witness","Two nondegenerate rectangles sharing a vertical side have a common edge-interior point",vertical_common_side_witness);
JORDAN_LAW("horizontal-grid-cell-crossing","Consecutive cells across an omitted side lie in one polygon complement component",horizontal_grid_cell_crossing);
JORDAN_LAW("vertical-grid-cell-crossing","Consecutive cells across an omitted side lie in one polygon complement component",vertical_grid_cell_crossing);
JORDAN_LAW("axis-trace-ball","An aligned segment between ball points stays in the ball",axis_trace_ball);
JORDAN_LAW("horizontal-value","horizontal value",horizontal_value);
JORDAN_LAW("vertical-value","vertical value",vertical_value);
JORDAN_LAW("horizontal-segment-continuous","horizontal segment continuous",horizontal_segment_continuous);
JORDAN_LAW("vertical-segment-continuous","vertical segment continuous",vertical_segment_continuous);
JORDAN_LAW("horizontal-segment-value","horizontal segment value",horizontal_segment_value);
JORDAN_LAW("vertical-segment-value","vertical segment value",vertical_segment_value);
JORDAN_LAW("horizontal-segment-endpoints","horizontal segment endpoints",horizontal_segment_endpoints);
JORDAN_LAW("vertical-segment-endpoints","vertical segment endpoints",vertical_segment_endpoints);
JORDAN_LAW("segment-parameter-continuous","Affine interval traversals are real-valued continuous parameters",segment_parameter_continuous);
JORDAN_LAW("segment-parameter-value","Evaluation of an affine interval traversal",segment_parameter_value);
JORDAN_LAW("horizontal-segment-reversal","Horizontal trace is unchanged by endpoint reversal",horizontal_segment_reversal);
JORDAN_LAW("vertical-segment-reversal","Vertical trace is unchanged by endpoint reversal",vertical_segment_reversal);
JORDAN_LAW("segment-parameter-reversal","Swapping segment endpoints reverses its parameter",segment_parameter_reversal);
JORDAN_LAW("segment-parameter-endpoints","Affine interval traversals have the specified normalized endpoints",segment_parameter_endpoints);
JORDAN_LAW("horizontal-segment-covers","A horizontal segment reaches every point between its endpoint coordinates",horizontal_segment_covers);
JORDAN_LAW("vertical-segment-covers","A vertical segment reaches every point between its endpoint coordinates",vertical_segment_covers);
JORDAN_LAW("horizontal-segment-contains","A complex point with the fixed coordinate and interval bounds belongs to the horizontal segment",horizontal_segment_contains);
JORDAN_LAW("vertical-segment-contains","A complex point with the fixed coordinate and interval bounds belongs to the vertical segment",vertical_segment_contains);
JORDAN_LAW("segment-parameter-covers","Every point of an ordered endpoint interval is reached by its segment parameter",segment_parameter_covers);
JORDAN_LAW("segment-parameter-injective-any-order","Strictly separated affine endpoints give injectivity in either direction",segment_parameter_injective_any_order);
JORDAN_LAW("horizontal-segment-arc-any-order","Horizontal segments with strictly separated endpoints are arcs",horizontal_segment_arc_any_order);
JORDAN_LAW("vertical-segment-arc-any-order","Vertical segments with strictly separated endpoints are arcs",vertical_segment_arc_any_order);
JORDAN_LAW("horizontal-segment-arc","Increasing horizontal segments are arcs",horizontal_segment_arc);
JORDAN_LAW("vertical-segment-arc","Increasing vertical segments are arcs",vertical_segment_arc);
JORDAN_LAW("segment-parameter-recovery","Increasing affine segments recover their real parameter",segment_parameter_recovery);
JORDAN_LAW("segment-parameter-injective","Increasing affine segments are injective on the reals",segment_parameter_injective);
JORDAN_LAW("segment-parameter-inverse","The affine inverse reaches every point of a positively oriented interval",segment_parameter_inverse);
JORDAN_LAW("segment-parameter-range","An affine interval traversal stays between its endpoints",segment_parameter_range);

static Symbol horizontal_segment_closed_rectangle(DefinitionState *s){return coordinate_segment_rectangle(s,false,false,true);}
static Symbol vertical_segment_closed_rectangle(DefinitionState *s){return coordinate_segment_rectangle(s,true,false,true);}
JORDAN_LAW("horizontal-segment-closed-rectangle","Horizontal segments stay in the closed rectangle of their endpoints",horizontal_segment_closed_rectangle);
JORDAN_LAW("vertical-segment-closed-rectangle","Vertical segments stay in the closed rectangle of their endpoints",vertical_segment_closed_rectangle);

static Symbol axis_trace_closed_rectangle(DefinitionState *s) {
  Operations o=operations(s);Symbol aligned=require_axis_aligned(s),axis=require_axis_trace(s),closed=require_closed_rectangle(s);
  const DefinitionExpr *region=A(closed,P0(R(Y)),P1(R(Y)));
  return E(IMP(AND(A(aligned,V0,V1),AND(IN(V0,region),IN(V1,region))),SUBSET(A(axis,V0,V1),region)));
}
JORDAN_LAW("axis-trace-closed-rectangle","An aligned segment between closed rectangle points stays inside",axis_trace_closed_rectangle);
