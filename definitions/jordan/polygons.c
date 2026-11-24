#include "internal.h"

/* Choose the enclosing rectangle externally; no radius choice is hidden here. */
static Symbol grid_polygon_frame(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),grid=require_coordinate_grid(s),range=require_function_image(s),pad=require_padded_grid(s),closed=require_closed_rectangle(s),reals=require_real_set(s);
  const DefinitionExpr *old=P0(R(Y)),*bounds=P1(R(Y)),*h=P0(bounds),*v=P1(bounds),*own=U(grid,U(range,R(X))),*padded=A(pad,own,bounds);
  const DefinitionExpr *ends=AND(AND(IN(P0(h),R(reals)),IN(P1(h),R(reals))),AND(IN(P0(v),R(reals)),IN(P1(v),R(reals))));
  const DefinitionExpr *given=AND(A(polygon,R(X),old),AND(SUBSET(U(trace,R(X)),A(closed,h,v)),ends));
  Symbol finite=require_finite(s),join=definition_symbol(s,"set.Union2"),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *axes[]={A(join,P0(own),A(upair,P0(h),P1(h))),A(join,P1(own),A(upair,P0(v),P1(v)))},*frameAxes[2];
  frameAxes[0]=AND(U(finite,axes[0]),AND(SUBSET(axes[0],R(reals)),AND(IN(P0(h),axes[0]),IN(P1(h),axes[0]))));
  frameAxes[1]=AND(U(finite,axes[1]),AND(SUBSET(axes[1],R(reals)),AND(IN(P0(v),axes[1]),IN(P1(v),axes[1]))));
  return E(IMP(given,AND(AND(frameAxes[0],frameAxes[1]),A(polygon,R(X),padded))));
}
static Symbol grid_polygon_framed(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),grid=require_coordinate_grid(s),range=require_function_image(s),pad=require_padded_grid(s),neg=require_real_neg(s),real=require_real(s),lt=require_real_less(s),open=require_open_rectangle(s);
  const DefinitionExpr *span=PAIR(U(neg,B),B),*square=PAIR(span,span),*own=U(grid,U(range,R(X))),*padded=A(pad,L(own),square);
  Symbol finite=require_finite(s),reals=require_real_set(s),join=definition_symbol(s,"set.Union2"),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *ends=A(upair,U(neg,B),B);
  const DefinitionExpr *axes[]={A(join,L(P0(own)),ends),A(join,L(P1(own)),ends)},*frameAxes[2];
  frameAxes[0]=AND(U(finite,axes[0]),AND(SUBSET(axes[0],L(R(reals))),AND(IN(U(neg,B),axes[0]),IN(B,axes[0]))));
  frameAxes[1]=AND(U(finite,axes[1]),AND(SUBSET(axes[1],L(R(reals))),AND(IN(U(neg,B),axes[1]),IN(B,axes[1]))));
  const DefinitionExpr *frame=AND(frameAxes[0],frameAxes[1]);
  const DefinitionExpr *enclosure=SUBSET(L(U(trace,R(X))),A(open,span,span));
  const DefinitionExpr *body=AND(AND(U(real,B),A(lt,ZERO,B)),AND(enclosure,AND(frame,A(polygon,L(R(X)),padded))));
  return E(IMP(A(polygon,R(X),R(Y)),EX(body)));
}
static Symbol grid_polygon_padding(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),pad=require_padded_grid(s),closed=require_closed_rectangle(s);
  const DefinitionExpr *grid=P0(R(Y)),*bounds=P1(R(Y));
  return E(IMP(AND(A(polygon,R(X),grid),SUBSET(U(trace,R(X)),A(closed,P0(bounds),P1(bounds)))),A(polygon,R(X),A(pad,grid,bounds))));
}
/* The box and the exterior together cover all complementary components. */
static Symbol polygon_edge_close(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_polygon_edge(s),normalize=require_to_nat(s),end=require_walk_end(s),start=require_walk_start(s);
  return E(EQ(A(edge,R(X),U(normalize,WC(R(X)))),PAIR(U(end,R(X)),U(start,R(X)))));
}
static Symbol polygon_edge_step(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_polygon_edge(s),normalize=require_to_nat(s),next=require_natural_successor(s),apply=require_graph_apply(s);
  return E(IMP(IN(R(Y),U(normalize,WC(R(X)))),EQ(R(edge),PAIR(A(apply,R(X),R(Y)),A(apply,R(X),U(next,R(Y)))))));
}
static Symbol grid_polygon_indexed_edges(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),indexed=require_polygon_edge(s),edge=require_grid_edge(s),next=require_natural_successor(s);
  return E(IMP(R(polygon),AI(IN(B,L(U(next,WC(R(X))))),A(edge,A(indexed,L(R(X)),B),L(R(Y))))));
}
static Symbol polygon_other_trace_inclusion(DefinitionState *s) {
  Operations o=operations(s);Symbol trace=require_polygon_edge_trace(s),other=require_polygon_other_trace(s),next=require_natural_successor(s);
  const DefinitionExpr *j=P0(R(Y)),*k=P1(R(Y));
  return E(IMP(AND(IN(j,U(next,WC(R(X)))),NOT(EQ(j,k))),SUBSET(A(trace,R(X),j),A(other,R(X),k))));
}
static Symbol polygon_parity_other_trace_crossing(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_polygon_parity(s),edge=require_polygon_edge(s),cross=require_ray_crossing(s),next=require_natural_successor(s),im=require_complex_imag_part(s),trace=require_axis_trace(s),disjoint=definition_symbol(s,"set.Disjoint"),other=require_polygon_other_trace(s);
  const DefinitionExpr *w=V0,*k=V1,*a=P0(R(Y)),*b=P1(R(Y)),*n=U(next,WC(w));
  const DefinitionExpr *g=AND(EQ(U(im,a),U(im,b)),AND(IN(k,n),AND(A(cross,A(edge,w,k),a),AND(NOT(A(cross,A(edge,w,k),b)),A(disjoint,A(other,w,k),A(trace,a,b))))));
  return E(IMP(g,EQ(A(parity,w,a),NOT(A(parity,w,b)))));
}
static Symbol polygon_other_edges_finite(DefinitionState *s) {
  Symbol family=require_polygon_other_edges(s),finite=require_finite(s);
  return E(U(finite,R(family)));
}
static Symbol polygon_edge_trace_compact(DefinitionState *s) {
  Symbol trace=require_polygon_edge_trace(s),compact=require_plane_compact(s);
  return E(U(compact,R(trace)));
}
static Symbol polygon_edge_isolation(DefinitionState *s,bool radius) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),edge=require_polygon_edge(s),interior=require_grid_edge_interior(s),next=require_natural_successor(s),other=require_polygon_other_trace(s),sep=require_plane_point_separated(s);
  const DefinitionExpr *grid=P0(R(Y)),*index=P0(P1(R(Y))),*point=P1(P1(R(Y)));
  Symbol real=require_real(s),lt=require_real_less(s),ball=require_plane_ball(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *target=radius?EA(AND(U(real,B),A(lt,ZERO,B)),A(disjoint,L(A(other,R(X),index)),A(ball,L(point),B))):A(sep,point,A(other,R(X),index));
  return E(IMP(AND(A(polygon,R(X),grid),AND(IN(index,U(next,WC(R(X)))),IN(point,U(interior,A(edge,R(X),index))))),target));
}
static Symbol polygon_edge_local_isolation(DefinitionState *s){return polygon_edge_isolation(s,false);}
static Symbol polygon_edge_isolating_ball(DefinitionState *s){return polygon_edge_isolation(s,true);}
static Symbol polygon_indexed_containment(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),edgeTrace=require_polygon_edge_trace(s),next=require_natural_successor(s);
  const DefinitionExpr *grid=P0(R(Y)),*target=P1(R(Y));
  return E(IMP(AND(A(polygon,R(X),grid),AI(IN(B,L(U(next,WC(R(X))))),SUBSET(A(edgeTrace,L(R(X)),B),L(target)))),SUBSET(U(trace,R(X)),target)));
}
static Symbol polygon_trace_split_cover(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),edgeTrace=require_polygon_edge_trace(s),other=require_polygon_other_trace(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *grid=P0(R(Y)),*index=P1(R(Y));
  return E(IMP(A(polygon,R(X),grid),SUBSET(U(trace,R(X)),A(join,A(edgeTrace,R(X),index),A(other,R(X),index)))));
}
static Symbol polygon_vertical_local_witness(DefinitionState *s,unsigned result) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),edge=require_polygon_edge(s),other=require_polygon_other_trace(s),next=require_natural_successor(s),real=require_real(s),lt=require_real_less(s),pair=require_complex_pair(s),trace=require_axis_trace(s),parity=require_polygon_parity(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *w=V0,*k=V1,*grid=P0(R(Y)),*data=P1(R(Y)),*levels=P0(data),*coords=P1(data),*l=P0(levels),*u=P1(levels),*c=P0(coords),*t=P1(coords),*canonical=PAIR(A(pair,c,l),A(pair,c,u));
  const DefinitionExpr *types=AND(AND(U(real,l),U(real,u)),AND(U(real,c),U(real,t))),*between=AND(A(lt,l,t),A(lt,t,u));
  const DefinitionExpr *g=AND(A(polygon,w,grid),AND(IN(k,U(next,WC(w))),AND(types,AND(between,EQ(A(edge,w,k),canonical)))));
  const DefinitionExpr *a=P0(B),*b=P1(B),*left=A(pair,a,L(t)),*right=A(pair,b,L(t));
  const DefinitionExpr *apart=A(disjoint,L(A(other,w,k)),A(trace,left,right));
  if(result>=2){
    Symbol comp=require_plane_complement(s),boundary=require_polygon_trace(s),component=require_path_component(s),joined=require_path_joined(s);
    const DefinitionExpr *outside=U(comp,U(boundary,w));
    if(result==3){Symbol connected=require_plane_connected(s);return E(IMP(g,NOT(U(connected,outside))));}
    const DefinitionExpr *p=P0(B),*q=P1(B),*region=L(outside);
    return E(IMP(g,EX(AND(AND(IN(p,region),IN(q,region)),AND(NOT(A(joined,PAIR(p,q),region)),NOT(EQ(A(component,p,region),A(component,q,region))))))));
  }
  if(result){Symbol comp=require_plane_complement(s),polygonTrace=require_polygon_trace(s);const DefinitionExpr *outside=L(U(comp,U(polygonTrace,w)));apart=AND(IN(left,outside),IN(right,outside));return E(IMP(g,EX(AND(AND(U(real,a),U(real,b)),AND(AND(A(lt,a,L(c)),A(lt,L(c),b)),AND(apart,EQ(A(parity,L(w),left),NOT(A(parity,L(w),right)))))))));}
  return E(IMP(g,EX(AND(AND(U(real,a),U(real,b)),AND(AND(A(lt,a,L(c)),A(lt,L(c),b)),AND(apart,EQ(A(parity,L(w),left),NOT(A(parity,L(w),right)))))))));
}
static Symbol polygon_vertical_local_parity(DefinitionState *s){return polygon_vertical_local_witness(s,false);}
static Symbol polygon_vertical_complement_parity(DefinitionState *s){return polygon_vertical_local_witness(s,true);}
static Symbol polygon_vertical_distinct_components(DefinitionState *s){return polygon_vertical_local_witness(s,2);}
static Symbol polygon_vertical_complement_disconnected(DefinitionState *s){return polygon_vertical_local_witness(s,3);}

static Symbol polygon_indexed_geometry(DefinitionState *s,bool interior) {
  Operations o=operations(s);Symbol inside=require_grid_edge_interior(s),disjoint=definition_symbol(s,"set.Disjoint");Symbol polygon=require_grid_polygon(s),edge=require_polygon_edge(s),trace=require_polygon_edge_trace(s),next=require_natural_successor(s),inter=require_intersection(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *grid=P0(R(Y)),*i=P0(P1(R(Y))),*j=P1(P1(R(Y))),*domain=U(next,WC(R(X))),*other=A(edge,R(X),j);
  const DefinitionExpr *result=interior?A(disjoint,A(trace,R(X),i),U(inside,other)):SUBSET(A(inter,A(trace,R(X),i),A(trace,R(X),j)),A(upair,P0(other),P1(other)));
  return E(IMP(AND(A(polygon,R(X),grid),AND(AND(IN(i,domain),IN(j,domain)),NOT(EQ(i,j)))),result));
}
static Symbol polygon_indexed_intersection(DefinitionState *s){return polygon_indexed_geometry(s,false);}
static Symbol polygon_indexed_interior_disjoint(DefinitionState *s){return polygon_indexed_geometry(s,true);}
static Symbol polygon_edge_unoriented_injective(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),succ=require_successor(s),edge=require_polygon_edge(s),same=require_same_grid_edge(s);
  const DefinitionExpr *i=P0(R(Y)),*j=P1(R(Y)),*domain=U(succ,WC(R(X)));
  return E(IMP(AND(U(simple,R(X)),AND(IN(ONE,WC(R(X))),AND(IN(i,domain),IN(j,domain)))),IMP(A(same,A(edge,R(X),i),A(edge,R(X),j)),EQ(i,j))));
}
static Symbol polygon_edge_first(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_polygon_edge(s),apply=require_graph_apply(s);
  return E(EQ(P0(R(edge)),A(apply,R(X),R(Y))));
}
static Symbol polygon_edge_injective(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),succ=require_successor(s),edge=require_polygon_edge(s);
  const DefinitionExpr *i=P0(R(Y)),*j=P1(R(Y)),*domain=U(succ,WC(R(X)));
  return E(IMP(AND(U(simple,R(X)),AND(IN(i,domain),IN(j,domain))),IMP(EQ(A(edge,R(X),i),A(edge,R(X),j)),EQ(i,j))));
}
static Symbol polygon_parity_isolated_crossing(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_polygon_parity(s),edge=require_polygon_edge(s),cross=require_ray_crossing(s),next=require_natural_successor(s),im=require_complex_imag_part(s),trace=require_axis_trace(s),disjoint=definition_symbol(s,"set.Disjoint"),edgeTrace=require_polygon_edge_trace(s);
  const DefinitionExpr *w=V0,*k=V1,*a=P0(R(Y)),*b=P1(R(Y)),*n=U(next,WC(w));
  const DefinitionExpr *others=AI(IN(B,L(n)),IMP(NOT(EQ(B,L(k))),A(disjoint,A(edgeTrace,L(w),B),A(trace,L(a),L(b)))));
  const DefinitionExpr *g=AND(EQ(U(im,a),U(im,b)),AND(IN(k,n),AND(A(cross,A(edge,w,k),a),AND(NOT(A(cross,A(edge,w,k),b)),others))));
  return E(IMP(g,EQ(A(parity,w,a),NOT(A(parity,w,b)))));
}
static Symbol polygon_single_loss(DefinitionState *s,bool parity) {
  Operations o=operations(s);Symbol crossings=require_polygon_crossings(s),edge=require_polygon_edge(s),cross=require_ray_crossing(s),next=require_natural_successor(s),join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *w=V0,*k=V1,*a=P0(R(Y)),*b=P1(R(Y)),*n=U(next,WC(w));
  const DefinitionExpr *unchanged=AI(IN(B,L(n)),IMP(NOT(EQ(B,L(k))),EQ(A(cross,A(edge,L(w),B),L(a)),A(cross,A(edge,L(w),B),L(b)))));
  const DefinitionExpr *g=AND(IN(k,n),AND(A(cross,A(edge,w,k),a),AND(NOT(A(cross,A(edge,w,k),b)),unchanged)));
  if(parity) {
    Symbol op=require_polygon_parity(s);
    return E(IMP(g,EQ(A(op,w,a),NOT(A(op,w,b)))));
  }
  return E(IMP(g,EQ(A(crossings,w,a),A(join,A(crossings,w,b),U(single,k)))));
}
static Symbol polygon_crossings_single_loss(DefinitionState *s){return polygon_single_loss(s,false);}
static Symbol polygon_parity_single_loss(DefinitionState *s){return polygon_single_loss(s,true);}
static Symbol polygon_crossings_disjoint_move(DefinitionState *s) {
  Operations o=operations(s);Symbol crossings=require_polygon_crossings(s),im=require_complex_imag_part(s),trace=require_axis_trace(s),polygon=require_polygon_trace(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y));
  return E(IMP(AND(EQ(U(im,a),U(im,b)),A(disjoint,U(polygon,R(X)),A(trace,a,b))),EQ(A(crossings,R(X),a),A(crossings,R(X),b))));
}
static Symbol polygon_parity_disjoint_move(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_polygon_parity(s),im=require_complex_imag_part(s),trace=require_axis_trace(s),polygon=require_polygon_trace(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y));
  return E(IMP(AND(EQ(U(im,a),U(im,b)),A(disjoint,U(polygon,R(X)),A(trace,a,b))),EQ(A(parity,R(X),a),A(parity,R(X),b))));
}
static Symbol polygon_edge_trace_contained(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_polygon_edge(s),trace=require_axis_trace(s),polygon=require_polygon_trace(s),next=require_natural_successor(s);
  const DefinitionExpr *e=R(edge);
  return E(IMP(IN(R(Y),U(next,WC(R(X)))),SUBSET(A(trace,P0(e),P1(e)),U(polygon,R(X)))));
}
static Symbol ray_crossing_disjoint_move(DefinitionState *s) {
  Operations o=operations(s);Symbol cross=require_ray_crossing(s),im=require_complex_imag_part(s),trace=require_axis_trace(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y));
  return E(IMP(AND(EQ(U(im,a),U(im,b)),A(disjoint,A(trace,V0,V1),A(trace,a,b))),EQ(A(cross,R(X),a),A(cross,R(X),b))));
}
static Symbol ray_crossing_lost_intersection(DefinitionState *s) {
  Operations o=operations(s);Symbol cross=require_ray_crossing(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),pair=require_complex_pair(s),trace=require_axis_trace(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*point=A(pair,U(re,V0),U(im,a));
  return E(IMP(AND(EQ(U(im,a),U(im,b)),AND(A(cross,R(X),a),NOT(A(cross,R(X),b)))),AND(IN(point,A(trace,V0,V1)),IN(point,A(trace,a,b)))));
}
static Symbol ray_crossing_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol cross=require_ray_crossing(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),pair=require_complex_pair(s),trace=require_axis_trace(s);
  return E(IMP(R(cross),IN(A(pair,U(re,V0),U(im,R(Y))),A(trace,V0,V1))));
}
static Symbol ray_crossing_lost(DefinitionState *s) {
  Operations o=operations(s);Symbol cross=require_ray_crossing(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),le=require_real_le(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*first=A(cross,R(X),a),*second=A(cross,R(X),b);
  return E(IMP(EQ(U(im,a),U(im,b)),EQ(AND(first,NOT(second)),AND(first,A(le,U(re,V0),U(re,b))))));
}
static Symbol ray_crossing_rightward(DefinitionState *s) {
  Operations o=operations(s);Symbol cross=require_ray_crossing(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),le=require_real_le(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y));
  return E(IMP(AND(EQ(U(im,a),U(im,b)),A(le,U(re,a),U(re,b))),IMP(A(cross,R(X),b),A(cross,R(X),a))));
}
static Symbol polygon_crossings_rightward(DefinitionState *s) {
  Operations o=operations(s);Symbol cross=require_polygon_crossings(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),le=require_real_le(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y));
  return E(IMP(AND(EQ(U(im,a),U(im,b)),A(le,U(re,a),U(re,b))),SUBSET(A(cross,R(X),b),A(cross,R(X),a))));
}
static Symbol ray_crossing_horizontal_excluded(DefinitionState *s) {
  Operations o=operations(s);Symbol cross=require_ray_crossing(s),im=require_complex_imag_part(s);
  return E(IMP(EQ(U(im,V0),U(im,V1)),NOT(R(cross))));
}
static Symbol ray_crossing_right_excluded(DefinitionState *s) {
  Operations o=operations(s);Symbol cross=require_ray_crossing(s),re=require_complex_real_part(s),le=require_real_le(s);
  return E(IMP(A(le,U(re,V0),U(re,R(Y))),NOT(R(cross))));
}
static Symbol ray_crossing_endpoint_change(DefinitionState *s) {
  Operations o=operations(s);Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),le=require_real_le(s),trace=require_axis_trace(s),aligned=require_axis_aligned(s),cross=require_ray_crossing(s),delta=require_ray_endpoint_change(s),xor=require_xor(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*move=AND(EQ(U(re,a),U(re,b)),A(le,U(im,a),U(im,b)));
  return E(IMP(AND(A(aligned,V0,V1),AND(move,A(disjoint,A(trace,V0,V1),A(trace,a,b)))),EQ(A(xor,A(cross,R(X),a),A(cross,R(X),b)),A(xor,A(delta,V0,R(Y)),A(delta,V1,R(Y))))));
}
static Symbol ray_crossing_vertical_change(DefinitionState *s) {
  Operations o=operations(s);Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),le=require_real_le(s),lt=require_real_less(s),cross=require_ray_crossing(s),xor=require_xor(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*h=U(im,a),*k=U(im,b),*u=U(im,V0),*v=U(im,V1);
  const DefinitionExpr *du=AND(A(lt,h,u),A(le,u,k)),*dv=AND(A(lt,h,v),A(le,v,k));
  return E(IMP(AND(EQ(U(re,a),U(re,b)),A(le,h,k)),EQ(A(xor,A(cross,R(X),a),A(cross,R(X),b)),AND(EQ(U(re,V0),U(re,V1)),AND(A(lt,U(re,a),U(re,V0)),A(xor,du,dv))))));
}
static Symbol ray_crossing_vertical_gap(DefinitionState *s) {
  Operations o=operations(s);Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),le=require_real_le(s),lt=require_real_less(s),cross=require_ray_crossing(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*h=U(im,a),*k=U(im,b),*u=U(im,V0),*v=U(im,V1);
  return E(IMP(AND(EQ(U(re,a),U(re,b)),AND(A(le,h,k),AND(NOT(AND(A(lt,h,u),A(le,u,k))),NOT(AND(A(lt,h,v),A(le,v,k)))))),EQ(A(cross,R(X),a),A(cross,R(X),b))));
}
/* X is the polygon walk; Y packs its grid and the two motion endpoints. */
static Symbol polygon_vertical_motion(DefinitionState *s,unsigned result) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),le=require_real_le(s),trace=require_axis_trace(s),boundary=require_polygon_trace(s),disjoint=definition_symbol(s,"set.Disjoint"),crossings=require_polygon_crossings(s),sym=require_symmetric_difference(s),cycle=require_cycle_changes(s),values=require_polygon_endpoint_values(s),parity=require_polygon_parity(s);
  const DefinitionExpr *grid=P0(R(Y)),*move=P1(R(Y)),*a=P0(move),*b=P1(move);
  const DefinitionExpr *vertical=EQ(U(re,a),U(re,b)),*apart=A(disjoint,U(boundary,R(X)),A(trace,a,b));
  const DefinitionExpr *motion=result==2?AND(vertical,apart):AND(AND(vertical,A(le,U(im,a),U(im,b))),apart);
  const DefinitionExpr *claim=result==0?EQ(A(sym,A(crossings,R(X),a),A(crossings,R(X),b)),A(cycle,WC(R(X)),A(values,R(X),move))):EQ(A(parity,R(X),a),A(parity,R(X),b));
  return E(IMP(AND(A(polygon,R(X),grid),motion),claim));
}
static Symbol polygon_crossings_cycle(DefinitionState *s){return polygon_vertical_motion(s,0);}
static Symbol polygon_parity_upward_move(DefinitionState *s){return polygon_vertical_motion(s,1);}
static Symbol polygon_parity_vertical_move(DefinitionState *s){return polygon_vertical_motion(s,2);}
/* Parity is transported through edges, finite walks, and open-set paths. */
static Symbol polygon_parity_aligned_move(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),aligned=require_axis_aligned(s),trace=require_axis_trace(s),boundary=require_polygon_trace(s),parity=require_polygon_parity(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *grid=P0(R(Y)),*move=P1(R(Y)),*a=P0(move),*b=P1(move);
  return E(IMP(AND(A(polygon,R(X),grid),AND(A(aligned,a,b),A(disjoint,U(boundary,R(X)),A(trace,a,b)))),EQ(A(parity,R(X),a),A(parity,R(X),b))));
}
static Symbol polygon_parity_transport(DefinitionState *s,unsigned kind) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),boundary=require_polygon_trace(s),comp=require_plane_complement(s),parity=require_polygon_parity(s);
  const DefinitionExpr *w=V0,*grid=V1,*outside=U(comp,U(boundary,w)),*a=P0(R(Y)),*b=P1(R(Y));
  if(!kind){
    Symbol inside=require_walk_in(s),start=require_walk_start(s),end=require_walk_end(s);
    return E(IMP(AND(A(polygon,w,grid),A(inside,R(Y),outside)),EQ(A(parity,w,U(start,R(Y))),A(parity,w,U(end,R(Y))))));
  }
  if(kind==3){
    Symbol component=require_path_component(s);
    return E(IMP(AND(A(polygon,w,grid),IN(b,A(component,a,outside))),EQ(A(parity,w,a),A(parity,w,b))));
  }
  Symbol joined=kind==1?require_rectilinear_joined(s):require_path_joined(s);
  return E(IMP(AND(A(polygon,w,grid),A(joined,R(Y),outside)),EQ(A(parity,w,a),A(parity,w,b))));
}
static Symbol polygon_parity_walk(DefinitionState *s){return polygon_parity_transport(s,0);}
static Symbol polygon_parity_rectilinear_joined(DefinitionState *s){return polygon_parity_transport(s,1);}
static Symbol polygon_parity_path_joined(DefinitionState *s){return polygon_parity_transport(s,2);}
static Symbol polygon_parity_component(DefinitionState *s){return polygon_parity_transport(s,3);}
static Symbol polygon_opposite_parity_separated(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),parity=require_polygon_parity(s),joined=require_path_joined(s),comp=require_plane_complement(s),boundary=require_polygon_trace(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*outside=U(comp,U(boundary,V0));
  return E(IMP(AND(A(polygon,V0,V1),EQ(A(parity,V0,a),NOT(A(parity,V0,b)))),NOT(A(joined,R(Y),outside))));
}

static Symbol ray_endpoint_change_rounded(DefinitionState *s) {
  Operations o=operations(s);Symbol delta=require_ray_endpoint_change(s);
  return E(EQ(U(definition_symbol(s,"ite.RoundBool"),R(delta)),R(delta)));
}
static Symbol polygon_endpoint_value(DefinitionState *s) {
  Operations o=operations(s);Symbol values=require_polygon_endpoint_values(s),next=require_natural_successor(s),apply=require_graph_apply(s),delta=require_ray_endpoint_change(s);
  const DefinitionExpr *w=V0,*move=V1;
  return E(IMP(IN(R(Y),U(next,WC(w))),EQ(A(apply,A(values,w,move),R(Y)),A(delta,A(apply,w,R(Y)),move))));
}
static Symbol polygon_endpoint_step(DefinitionState *s) {
  Operations o=operations(s);Symbol values=require_polygon_endpoint_values(s),next=require_natural_successor(s),nat=require_natural(s),apply=require_graph_apply(s),delta=require_ray_endpoint_change(s),edge=require_polygon_edge(s),xor=require_xor(s);
  const DefinitionExpr *move=P0(R(Y)),*k=P1(R(Y)),*e=A(edge,R(X),k),*f=A(values,R(X),move);
  const DefinitionExpr *lhs=A(xor,A(delta,P0(e),move),A(delta,P1(e),move)),*rhs=A(xor,U(definition_symbol(s,"ite.RoundBool"),A(apply,f,k)),U(definition_symbol(s,"ite.RoundBool"),A(apply,f,U(next,k))));
  return E(IMP(AND(U(nat,WC(R(X))),IN(k,WC(R(X)))),EQ(lhs,rhs)));
}
static Symbol polygon_endpoint_close(DefinitionState *s) {
  Operations o=operations(s);Symbol values=require_polygon_endpoint_values(s),nat=require_natural(s),apply=require_graph_apply(s),delta=require_ray_endpoint_change(s),edge=require_polygon_edge(s),xor=require_xor(s);
  const DefinitionExpr *e=A(edge,R(X),WC(R(X))),*f=A(values,R(X),R(Y));
  return E(IMP(U(nat,WC(R(X))),EQ(A(xor,A(delta,P0(e),R(Y)),A(delta,P1(e),R(Y))),A(xor,U(definition_symbol(s,"ite.RoundBool"),A(apply,f,ZERO)),U(definition_symbol(s,"ite.RoundBool"),A(apply,f,WC(R(X))))))));
}
static Symbol polygon_vertical_gap(DefinitionState *s,bool parity) {
  Operations o=operations(s);Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),le=require_real_le(s),lt=require_real_less(s),edge=require_polygon_edge(s),next=require_natural_successor(s),result=parity?require_polygon_parity(s):require_polygon_crossings(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*h=U(im,a),*k=U(im,b),*e=A(edge,L(R(X)),B),*u=U(im,P0(e)),*v=U(im,P1(e));
  const DefinitionExpr *gap=AND(NOT(AND(A(lt,L(h),u),A(le,u,L(k)))),NOT(AND(A(lt,L(h),v),A(le,v,L(k)))));
  return E(IMP(AND(EQ(U(re,a),U(re,b)),AND(A(le,h,k),AI(IN(B,L(U(next,WC(R(X))))),gap))),EQ(A(result,R(X),a),A(result,R(X),b))));
}
static Symbol polygon_crossings_vertical_gap(DefinitionState *s){return polygon_vertical_gap(s,false);}
static Symbol polygon_parity_vertical_gap(DefinitionState *s){return polygon_vertical_gap(s,true);}
/* Half-open endpoint indicators expose the cancellation at cyclic vertices. */
static Symbol ray_crossing_height_form(DefinitionState *s) {
  Operations o=operations(s);Symbol cross=require_ray_crossing(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),le=require_real_le(s),lt=require_real_less(s),xor=require_xor(s);
  return E(EQ(R(cross),AND(EQ(U(re,V0),U(re,V1)),AND(A(lt,U(re,R(Y)),U(re,V0)),A(xor,A(le,U(im,V0),U(im,R(Y))),A(le,U(im,V1),U(im,R(Y))))))));
}
static Symbol ray_crossing_height_invariant(DefinitionState *s) {
  Operations o=operations(s);Symbol cross=require_ray_crossing(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),le=require_real_le(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*h=U(im,a),*k=U(im,b);
  return E(IMP(AND(EQ(U(re,a),U(re,b)),AND(EQ(A(le,U(im,V0),h),A(le,U(im,V0),k)),EQ(A(le,U(im,V1),h),A(le,U(im,V1),k)))),EQ(A(cross,R(X),a),A(cross,R(X),b))));
}
static Symbol polygon_two_changes(DefinitionState *s,bool parity) {
  Operations o=operations(s);Symbol crossings=require_polygon_crossings(s),edge=require_polygon_edge(s),cross=require_ray_crossing(s),next=require_natural_successor(s),xor=require_xor(s),sym=require_symmetric_difference(s),op=require_polygon_parity(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *indices=P0(R(Y)),*points=P1(R(Y)),*i=P0(indices),*j=P1(indices),*a=P0(points),*b=P1(points),*domain=U(next,WC(R(X))),*e=A(edge,L(R(X)),B),*pair=A(upair,i,j);
  const DefinitionExpr *all=AI(IN(B,L(domain)),EQ(A(xor,A(cross,e,L(a)),A(cross,e,L(b))),IN(B,L(pair))));
  const DefinitionExpr *g=AND(AND(IN(i,domain),IN(j,domain)),AND(NOT(EQ(i,j)),all));
  const DefinitionExpr *result=parity?EQ(A(op,R(X),a),A(op,R(X),b)):EQ(A(sym,A(crossings,R(X),a),A(crossings,R(X),b)),pair);
  return E(IMP(g,result));
}
static Symbol polygon_crossings_two_changes(DefinitionState *s){return polygon_two_changes(s,false);}
static Symbol polygon_parity_two_changes(DefinitionState *s){return polygon_two_changes(s,true);}
static Symbol polygon_crossings_invariant(DefinitionState *s) {
  Operations o=operations(s);Symbol cross=require_ray_crossing(s),edge=require_polygon_edge(s),next=require_natural_successor(s),crossings=require_polygon_crossings(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*e=A(edge,L(R(X)),B);
  return E(IMP(AI(IN(B,L(U(next,WC(R(X))))),EQ(A(cross,e,L(a)),A(cross,e,L(b)))),EQ(A(crossings,R(X),a),A(crossings,R(X),b))));
}
static Symbol ray_crossing_origin_invariant(DefinitionState *s) {
  Operations o=operations(s);Symbol cross=require_ray_crossing(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),lt=require_real_less(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*edgeX=U(re,V0);
  return E(IMP(AND(EQ(U(im,a),U(im,b)),EQ(A(lt,U(re,a),edgeX),A(lt,U(re,b),edgeX))),EQ(A(cross,R(X),a),A(cross,R(X),b))));
}
static Symbol polygon_crossings_membership(DefinitionState *s) {
  Operations o=operations(s);Symbol crossings=require_polygon_crossings(s),edge=require_polygon_edge(s),cross=require_ray_crossing(s),next=require_natural_successor(s);
  return E(EQ(IN(P0(R(Y)),A(crossings,R(X),P1(R(Y)))),AND(IN(P0(R(Y)),U(next,WC(R(X)))),A(cross,A(edge,R(X),P0(R(Y))),P1(R(Y))))));
}
static Symbol polygon_crossings_finite(DefinitionState *s) {
  Symbol crossings=require_polygon_crossings(s),finite=require_finite(s);
  return E(U(finite,R(crossings)));
}
static Symbol polygon_parity_rounded(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_polygon_parity(s),round=definition_symbol(s,"ite.RoundBool");
  return E(EQ(U(round,R(parity)),R(parity)));
}
static Symbol ray_crossing_symmetric(DefinitionState *s) {
  Operations o=operations(s);Symbol cross=require_ray_crossing(s);
  return E(EQ(R(cross),A(cross,PAIR(V1,V0),R(Y))));
}
static Symbol grid_polygon_component_cover(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),comp=require_plane_complement(s),component=require_path_component(s),cells=require_grid_cells(s),point=require_grid_cell_point(s),finite=require_finite(s);
  const DefinitionExpr *outside=U(comp,U(trace,R(X))),*ambient=L(L(outside)),*mesh=P0(L(B)),*p=P1(L(B));
  const DefinitionExpr *same=EQ(A(component,B,ambient),A(component,p,ambient));
  const DefinitionExpr *cell=EA(IN(B,L(U(cells,mesh))),EQ(A(component,L(B),L(ambient)),A(component,U(point,B),L(ambient))));
  const DefinitionExpr *every=AI(IN(B,ambient),OR(same,cell));
  return E(IMP(A(polygon,R(X),R(Y)),EX(AND(U(finite,U(cells,P0(B))),AND(IN(P1(B),L(outside)),every)))));
}
static Symbol grid_polygon_finite_grid(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),range=require_function_image(s),grid=require_coordinate_grid(s),finite=require_finite(s),reals=require_real_set(s);
  const DefinitionExpr *made=U(grid,U(range,R(X)));
  const DefinitionExpr *finiteness=AND(U(finite,P0(made)),U(finite,P1(made))),*real=AND(SUBSET(P0(made),R(reals)),SUBSET(P1(made),R(reals)));
  return E(IMP(A(polygon,R(X),R(Y)),AND(finiteness,AND(real,A(polygon,R(X),made)))));
}
static Symbol grid_polygon_vertex_image(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),range=require_function_image(s),vertex=require_grid_vertex(s);
  return E(IMP(A(polygon,R(X),R(Y)),AI(IN(B,L(U(range,R(X)))),A(vertex,B,L(R(Y))))));
}
static Symbol grid_polygon_coordinate_contained(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),range=require_function_image(s),grid=require_coordinate_grid(s);
  const DefinitionExpr *made=U(grid,U(range,R(X)));
  return E(IMP(A(polygon,R(X),R(Y)),AND(SUBSET(P0(made),P0(R(Y))),SUBSET(P1(made),P1(R(Y))))));
}
static Symbol grid_cell_polygon_complement(DefinitionState *s) {
  Operations o=operations(s);Symbol cell=require_grid_cell(s),polygon=require_grid_polygon(s),rectangle=require_open_rectangle(s),trace=require_polygon_trace(s),complement=require_plane_complement(s);
  const DefinitionExpr *c=R(o.p0),*w=R(o.p1);
  return E(IMP(AND(A(cell,c,R(Y)),A(polygon,w,R(Y))),SUBSET(A(rectangle,P0(c),P1(c)),U(complement,U(trace,w)))));
}
static Symbol grid_cell_polygon_component(DefinitionState *s) {
  Operations o=operations(s);Symbol cell=require_grid_cell(s),polygon=require_grid_polygon(s),rectangle=require_open_rectangle(s),trace=require_polygon_trace(s),complement=require_plane_complement(s),component=require_path_component(s);
  const DefinitionExpr *c=R(o.p0),*w=R(o.p1),*grid=P0(R(Y)),*p=P1(R(Y)),*inside=A(rectangle,P0(c),P1(c));
  return E(IMP(AND(AND(A(cell,c,grid),A(polygon,w,grid)),IN(p,inside)),SUBSET(inside,A(component,p,U(complement,U(trace,w))))));
}
static Symbol grid_polygon_omitted_edge(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),edge=require_grid_edge(s),omit=require_polygon_omits_edge(s),trace=require_polygon_trace(s),interior=require_grid_edge_interior(s),comp=require_plane_complement(s);
  const DefinitionExpr *e=P0(R(Y)),*grid=P1(R(Y));
  return E(IMP(AND(A(polygon,R(X),grid),AND(A(edge,e,grid),A(omit,R(X),e))),SUBSET(R(trace),U(comp,U(interior,e)))));
}
static Symbol omitted_edge_polygon_complement(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),edge=require_grid_edge(s),omit=require_polygon_omits_edge(s),trace=require_polygon_trace(s),interior=require_grid_edge_interior(s),comp=require_plane_complement(s);
  const DefinitionExpr *e=P0(R(Y)),*grid=P1(R(Y));
  return E(IMP(AND(A(polygon,R(X),grid),AND(A(edge,e,grid),A(omit,R(X),e))),SUBSET(U(interior,e),U(comp,R(trace)))));
}
static Symbol grid_polygon_lines(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),lines=require_grid_lines(s);
  return E(IMP(R(polygon),SUBSET(R(trace),U(lines,R(Y)))));
}
static Symbol grid_cell_polygon_disjoint(DefinitionState *s) {
  Operations o=operations(s);Symbol cell=require_grid_cell(s),polygon=require_grid_polygon(s),rectangle=require_open_rectangle(s),trace=require_polygon_trace(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *c=R(o.p0),*w=R(o.p1);
  return E(IMP(AND(A(cell,c,R(Y)),A(polygon,w,R(Y))),A(disjoint,A(rectangle,P0(c),P1(c)),U(trace,w))));
}
static Symbol grid_polygon_intersection(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),walkTrace=require_walk_trace(s),trace=require_axis_trace(s),start=require_walk_start(s),end=require_walk_end(s),inter=require_intersection(s),upair=definition_symbol(s,"set.Upair");
  return E(IMP(A(polygon,R(X),R(Y)),SUBSET(A(inter,R(walkTrace),A(trace,R(end),R(start))),A(upair,R(end),R(start)))));
}
static Symbol grid_polygon_compact(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),compact=require_plane_compact(s);
  return E(IMP(A(polygon,R(X),R(Y)),U(compact,R(trace))));
}
static Symbol grid_polygon_complement_open(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),complement=require_plane_complement(s),open=require_plane_open(s);
  return E(IMP(A(polygon,R(X),R(Y)),U(open,U(complement,R(trace)))));
}
static Symbol grid_polygon_curve(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),closed=require_simple_closed_curve(s),image=require_curve_image(s);
  return E(IMP(A(polygon,R(X),R(Y)),EA(U(closed,B),EQ(U(image,B),L(R(trace))))));
}

/* Named statements in the public catalogue. */
JORDAN_LAW("polygon-edge-close","The last normalized index selects the closing edge",polygon_edge_close);
JORDAN_LAW("polygon-edge-step","Indices before the last select the ordinary successor edge",polygon_edge_step);
JORDAN_LAW("grid-polygon-indexed-edges","Every cyclic edge index of a grid polygon denotes a grid edge",grid_polygon_indexed_edges);
JORDAN_LAW("polygon-indexed-interior-disjoint","Other indexed edges avoid a polygon edge interior",polygon_indexed_interior_disjoint);
JORDAN_LAW("polygon-other-trace-inclusion","Every other indexed edge trace lies in the other-edge union",polygon_other_trace_inclusion);
JORDAN_LAW("polygon-parity-other-trace-crossing","A horizontal crossing avoiding the other-edge union toggles parity",polygon_parity_other_trace_crossing);
JORDAN_LAW("polygon-other-edges-finite","The family of other cyclic edge traces is finite",polygon_other_edges_finite);
JORDAN_LAW("polygon-edge-trace-compact","Each indexed cyclic edge trace is compact",polygon_edge_trace_compact);
JORDAN_LAW("polygon-indexed-containment","Containment of every cyclic edge implies whole polygon containment",polygon_indexed_containment);
JORDAN_LAW("polygon-vertical-complement-parity","Opposite-parity points in the polygon complement beside a vertical edge",polygon_vertical_complement_parity);
JORDAN_LAW("polygon-trace-split-cover","One indexed edge and all the other edges cover the polygon trace",polygon_trace_split_cover);
JORDAN_LAW("polygon-vertical-local-parity","An upward vertical polygon edge has nearby points of opposite parity",polygon_vertical_local_parity);
JORDAN_LAW("polygon-edge-isolating-ball","An interior point has a positive-radius ball avoiding the other edges",polygon_edge_isolating_ball);
JORDAN_LAW("polygon-edge-local-isolation","An interior point has a neighborhood avoiding all other indexed edges",polygon_edge_local_isolation);
JORDAN_LAW("polygon-indexed-intersection","Distinct indexed polygon edges meet only at endpoints",polygon_indexed_intersection);
JORDAN_LAW("polygon-edge-unoriented-injective","Unoriented cyclic edge equality identifies its index",polygon_edge_unoriented_injective);
JORDAN_LAW("polygon-edge-first","The first endpoint of an indexed edge is its indexed vertex",polygon_edge_first);
JORDAN_LAW("polygon-edge-injective","Equal oriented edges of a simple walk have equal indices",polygon_edge_injective);
JORDAN_LAW("polygon-parity-isolated-crossing","A lost crossing isolated from other edge traces toggles parity",polygon_parity_isolated_crossing);
JORDAN_LAW("polygon-parity-single-loss","Exactly one lost crossing toggles polygon parity",polygon_parity_single_loss);
JORDAN_LAW("polygon-crossings-single-loss","One lost index and agreement elsewhere give singleton removal",polygon_crossings_single_loss);
JORDAN_LAW("polygon-crossings-disjoint-move","Disjoint horizontal moves preserve the crossing index set",polygon_crossings_disjoint_move);
JORDAN_LAW("polygon-parity-disjoint-move","Disjoint horizontal moves preserve crossing parity",polygon_parity_disjoint_move);
JORDAN_LAW("polygon-edge-trace-contained","Every bounded indexed edge trace lies in the polygon trace",polygon_edge_trace_contained);
JORDAN_LAW("ray-crossing-disjoint-move","A disjoint horizontal move preserves ray crossing",ray_crossing_disjoint_move);
JORDAN_LAW("ray-crossing-lost-intersection","A lost crossing lies on both the edge and the horizontal move",ray_crossing_lost_intersection);
JORDAN_LAW("ray-crossing-trace","The ray intersection point belongs to the edge trace",ray_crossing_trace);
JORDAN_LAW("ray-crossing-lost","At equal height a crossing is lost exactly on reaching its vertical line",ray_crossing_lost);
JORDAN_LAW("ray-crossing-rightward","Moving a ray rightward at fixed height can only remove crossings",ray_crossing_rightward);
JORDAN_LAW("polygon-crossings-rightward","Crossing index sets decrease along a rightward horizontal move",polygon_crossings_rightward);
JORDAN_LAW("ray-crossing-horizontal-excluded","Horizontal edges never cross the half-open ray",ray_crossing_horizontal_excluded);
JORDAN_LAW("ray-crossing-right-excluded","An origin on or right of the edge line cannot cross",ray_crossing_right_excluded);
JORDAN_LAW("polygon-crossings-cycle","Changed crossing indices are precisely the cyclic vertex changes",polygon_crossings_cycle);
JORDAN_LAW("polygon-parity-upward-move","Disjoint upward motion preserves grid-polygon crossing parity",polygon_parity_upward_move);
JORDAN_LAW("polygon-parity-vertical-move","Disjoint vertical motion preserves grid-polygon crossing parity",polygon_parity_vertical_move);
JORDAN_LAW("polygon-parity-aligned-move","Disjoint aligned motion preserves grid-polygon parity",polygon_parity_aligned_move);
JORDAN_LAW("polygon-parity-walk","Parity is constant along a rectilinear walk in the polygon complement",polygon_parity_walk);
JORDAN_LAW("polygon-parity-rectilinear-joined","Rectilinearly joined complement points have equal parity",polygon_parity_rectilinear_joined);
JORDAN_LAW("polygon-parity-path-joined","Path joined complement points have equal parity",polygon_parity_path_joined);
JORDAN_LAW("polygon-parity-component","Parity is constant on polygon complementary path components",polygon_parity_component);
JORDAN_LAW("polygon-opposite-parity-separated","Opposite polygon parities preclude a path in the complement",polygon_opposite_parity_separated);
JORDAN_LAW("polygon-vertical-distinct-components","A selected upward polygon edge yields points in two distinct components",polygon_vertical_distinct_components);
JORDAN_LAW("polygon-vertical-complement-disconnected","A polygon complement is disconnected given a selected upward edge",polygon_vertical_complement_disconnected);
JORDAN_LAW("ray-endpoint-change-rounded","Vertex change contributions are rounded Booleans",ray_endpoint_change_rounded);
JORDAN_LAW("polygon-endpoint-value","The vertex contribution graph evaluates to the endpoint predicate",polygon_endpoint_value);
JORDAN_LAW("polygon-endpoint-step","Ordinary edges compare consecutive vertex contributions",polygon_endpoint_step);
JORDAN_LAW("polygon-endpoint-close","The closing edge compares last and first contributions",polygon_endpoint_close);
JORDAN_LAW("ray-crossing-endpoint-change","An aligned edge avoiding an upward move changes crossings by the XOR of endpoint contributions",ray_crossing_endpoint_change);
JORDAN_LAW("ray-crossing-vertical-change","Vertical crossing changes are the endpoint gap indicators modulo two",ray_crossing_vertical_change);
JORDAN_LAW("ray-crossing-vertical-gap","A vertical move passing neither endpoint height preserves crossings",ray_crossing_vertical_gap);
JORDAN_LAW("polygon-crossings-vertical-gap","A vertical move passing no cyclic endpoint height preserves crossing sets",polygon_crossings_vertical_gap);
JORDAN_LAW("polygon-parity-vertical-gap","A vertical move passing no cyclic endpoint height preserves parity",polygon_parity_vertical_gap);
JORDAN_LAW("ray-crossing-height-form","A ray crossing is the exclusive difference of endpoint height indicators",ray_crossing_height_form);
JORDAN_LAW("ray-crossing-height-invariant","Unchanged endpoint height indicators preserve vertical-ray crossings",ray_crossing_height_invariant);
JORDAN_LAW("polygon-crossings-two-changes","Two changed crossing indicators give a two-element symmetric difference",polygon_crossings_two_changes);
JORDAN_LAW("polygon-parity-two-changes","Changing exactly two distinct cyclic crossing indicators preserves parity",polygon_parity_two_changes);
JORDAN_LAW("polygon-crossings-invariant","Pointwise equality of cyclic crossings gives equal crossing sets",polygon_crossings_invariant);
JORDAN_LAW("ray-crossing-origin-invariant","Equal ray height and side test preserve crossing",ray_crossing_origin_invariant);
JORDAN_LAW("polygon-crossings-membership","Crossing index membership is the bounded ray predicate",polygon_crossings_membership);
JORDAN_LAW("polygon-crossings-finite","The ray crossing index set is finite, including the closing-edge index",polygon_crossings_finite);
JORDAN_LAW("polygon-parity-rounded","Polygon crossing parity is a rounded Boolean",polygon_parity_rounded);
JORDAN_LAW("ray-crossing-symmetric","Ray crossing does not depend on the orientation of an edge",ray_crossing_symmetric);
JORDAN_LAW("grid-polygon-component-cover","Every polygon complement has a finite cell catalog plus one exterior component covering all its components",grid_polygon_component_cover);
JORDAN_LAW("grid-polygon-frame","A chosen real enclosing rectangle frames a polygon on its finite coordinate grid",grid_polygon_frame);
JORDAN_LAW("grid-polygon-framed","A polygon has a finite real padded grid with a strict outer square frame",grid_polygon_framed);
JORDAN_LAW("grid-polygon-padding","An outer coordinate frame preserves a grid polygon contained in its rectangle",grid_polygon_padding);
JORDAN_LAW("grid-polygon-finite-grid","A polygon remains a polygon on its finite real vertex coordinate grid",grid_polygon_finite_grid);
JORDAN_LAW("grid-polygon-vertex-image","Every member of a grid polygon vertex image is on its grid",grid_polygon_vertex_image);
JORDAN_LAW("grid-polygon-coordinate-contained","A polygon vertex coordinate grid is contained in its original grid",grid_polygon_coordinate_contained);
JORDAN_LAW("grid-polygon-intersection","A grid polygon's open walk and closing edge intersect only at the endpoints",grid_polygon_intersection);
JORDAN_LAW("grid-polygon-curve","A grid polygon has an exact simple closed curve parametrization",grid_polygon_curve);
JORDAN_LAW("grid-polygon-compact","The trace of a grid polygon is compact",grid_polygon_compact);
JORDAN_LAW("grid-polygon-complement-open","The complement of a grid polygon trace is open",grid_polygon_complement_open);
JORDAN_LAW("grid-cell-polygon-complement","Grid cell interiors lie in the complement of a polygon on the grid",grid_cell_polygon_complement);
JORDAN_LAW("grid-cell-polygon-component","Each grid cell interior lies in one polygon complement component",grid_cell_polygon_component);
JORDAN_LAW("grid-polygon-omitted-edge","A grid polygon avoids the interior of an omitted edge",grid_polygon_omitted_edge);
JORDAN_LAW("omitted-edge-polygon-complement","An omitted grid-edge interior lies in the polygon complement",omitted_edge_polygon_complement);
JORDAN_LAW("grid-polygon-lines","Every grid polygon trace is contained in its grid lines",grid_polygon_lines);
JORDAN_LAW("grid-cell-polygon-disjoint","A consecutive grid cell interior avoids every polygon on that grid",grid_cell_polygon_disjoint);
