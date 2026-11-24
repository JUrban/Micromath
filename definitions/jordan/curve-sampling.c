#include "internal.h"
#include "subdivision.h"
#include "chain.h"
#include "two-connected.h"
#include "curve-sampling.h"
static Symbol curve_sample_count(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),inv=require_real_inv(s),lt=require_real_less(s),le=require_real_le(s),abs=require_real_abs(s),sub=require_real_sub(s),apply=require_graph_apply(s),distance=require_plane_distance(s),unit=require_real_unit_interval(s);
  const DefinitionExpr *a=P0(B),*b=P1(B);
  const DefinitionExpr *close=AI(AND(AND(IN(a,L(L(R(unit)))),IN(b,L(L(R(unit))))),A(le,U(abs,A(sub,a,b)),U(inv,L(B)))),A(lt,A(distance,A(apply,L(L(R(X))),a),A(apply,L(L(R(X))),b)),L(L(R(Y)))));
  return E(CHOOSE(AND(U(nat,B),AND(A(lt,ONE,B),close))));
}
GET(require_curve_sample_count,"curveSampleCountC",2,curve_sample_count)
static Symbol curve_sample_count_control(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),count=require_curve_sample_count(s),nat=require_natural(s),real=require_real(s),inv=require_real_inv(s),lt=require_real_less(s),le=require_real_le(s),abs=require_real_abs(s),sub=require_real_sub(s),apply=require_graph_apply(s),distance=require_plane_distance(s),unit=require_real_unit_interval(s);
  const DefinitionExpr *a=P0(B),*b=P1(B),*close=AI(AND(AND(IN(a,L(R(unit))),IN(b,L(R(unit)))),A(le,U(abs,A(sub,a,b)),U(inv,L(R(count))))),A(lt,A(distance,A(apply,L(R(X)),a),A(apply,L(R(X)),b)),L(R(Y))));
  return E(IMP(AND(U(continuous,R(X)),AND(U(real,R(Y)),A(lt,ZERO,R(Y)))),AND(U(nat,R(count)),AND(A(lt,ONE,R(count)),close))));
}
JORDAN_LAW("curve-sample-count-control","The selected finite sample count controls a continuous curve at every closed mesh interval",curve_sample_count_control);
/* X=curve, Y=(bounding rectangle,positive mesh). */
static Symbol curve_sample_blocks(DefinitionState *s) {
  Operations o=operations(s);Symbol count=require_curve_sample_count(s),point=require_subdivision_point(s),block=require_sample_grid_block(s),graph=require_function_graph(s),succ=require_successor(s),apply=require_graph_apply(s);
  const DefinitionExpr *n=A(count,R(X),P1(R(Y))),*sample=A(apply,L(R(X)),A(point,B,L(n)));
  return E(A(graph,U(succ,n),A(block,sample,L(R(Y)))));
}
GET(require_curve_sample_blocks,"curveSampleBlocksC",2,curve_sample_blocks)
static Symbol curve_grid_family(DefinitionState *s) {
  Operations o=operations(s);Symbol count=require_curve_sample_count(s),blocks=require_curve_sample_blocks(s),family=require_finite_family_union(s),succ=require_successor(s);
  return E(A(family,U(succ,A(count,R(X),P1(R(Y)))),R(blocks)));
}
GET(require_curve_grid_family,"curveGridFamilyC",2,curve_grid_family)
static Symbol continuous_sampled_grid_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),image=require_curve_image(s),closed=require_closed_rectangle(s),real=require_real(s),lt=require_real_less(s),family=require_curve_grid_family(s),frames=require_sample_grid_frames(s),grid=require_uniform_block_grid(s),conn=require_grid_two_connected(s);
  const DefinitionExpr *bounds=P0(R(Y)),*h=P1(R(Y)),*box=A(closed,P0(bounds),P1(bounds));
  return E(IMP(AND(U(continuous,R(X)),AND(AND(U(real,h),A(lt,ZERO,h)),SUBSET(U(image,R(X)),box))),A(conn,R(family),U(grid,A(frames,bounds,h)))));
}
JORDAN_LAW("continuous-sampled-grid-connected","The explicitly sampled block family of a continuous curve is two-connected on its common finite grid",continuous_sampled_grid_connected);
static Symbol continuous_sampled_grid_cover(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),image=require_curve_image(s),closed=require_closed_rectangle(s),real=require_real(s),lt=require_real_less(s),family=require_curve_grid_family(s),big=definition_symbol(s,"set.Bigunion"),comp=require_plane_complement(s),bounded=require_plane_bounded(s),component=require_path_component(s);
  const DefinitionExpr *bounds=P0(R(Y)),*h=P1(R(Y)),*box=A(closed,P0(bounds),P1(bounds)),*outside=U(comp,U(big,R(family)));
  return E(IMP(AND(U(continuous,R(X)),AND(AND(U(real,h),A(lt,ZERO,h)),SUBSET(U(image,R(X)),box))),AI(IN(B,L(U(image,R(X)))),NOT(AND(IN(B,L(outside)),NOT(U(bounded,A(component,B,L(outside)))))))));
}
JORDAN_LAW("continuous-sampled-grid-cover","The finite sampled grid family covers the whole continuous curve by excluding its image from the unbounded exterior",continuous_sampled_grid_cover);
static Symbol continuous_sampled_grid_support(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),image=require_curve_image(s),closed=require_closed_rectangle(s),real=require_real(s),lt=require_real_less(s),family=require_curve_grid_family(s),big=definition_symbol(s,"set.Bigunion"),distance=require_plane_distance(s),le=require_real_le(s),add=require_real_add(s);
  const DefinitionExpr *bounds=P0(R(Y)),*h=P1(R(Y)),*box=A(closed,P0(bounds),P1(bounds)),*support=U(big,R(family));
  return E(IMP(AND(U(continuous,R(X)),AND(AND(U(real,h),A(lt,ZERO,h)),SUBSET(U(image,R(X)),box))),AI(IN(B,L(support)),EA(IN(B,L(L(U(image,R(X))))),A(le,A(distance,L(B),B),L(L(A(add,h,h))))))));
}
JORDAN_LAW("continuous-sampled-grid-support","Every support point of the finite sampled family is within two meshes of an actual curve point",continuous_sampled_grid_support);
static Symbol interval_composed_image(DefinitionState *s) {
  Operations o=operations(s);Symbol le=require_real_le(s),compose=require_compose_curve(s),parameter=require_segment_parameter(s),image=require_curve_image(s),on=require_curve_image_on(s),interval=require_real_interval(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y));
  return E(IMP(A(le,a,b),EQ(U(image,A(compose,R(X),A(parameter,a,b))),A(on,R(X),A(interval,a,b)))));
}
JORDAN_LAW("interval-composed-image","An increasing affine reparametrization has exactly the corresponding interval image",interval_composed_image);
static Symbol continuous_sampled_grid_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),image=require_curve_image(s),closed=require_closed_rectangle(s),real=require_real(s),lt=require_real_less(s),family=require_curve_grid_family(s),block=require_sample_grid_block(s),apply=require_graph_apply(s);
  const DefinitionExpr *bounds=P0(R(Y)),*h=P1(R(Y)),*box=A(closed,P0(bounds),P1(bounds));
  return E(IMP(AND(U(continuous,R(X)),AND(AND(U(real,h),A(lt,ZERO,h)),SUBSET(U(image,R(X)),box))),AND(SUBSET(A(block,A(apply,R(X),ZERO),R(Y)),R(family)),SUBSET(A(block,A(apply,R(X),ONE),R(Y)),R(family)))));
}
JORDAN_LAW("continuous-sampled-grid-endpoints","The sampled family contains the complete blocks of both curve endpoints",continuous_sampled_grid_endpoints);
