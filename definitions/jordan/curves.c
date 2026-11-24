#include "internal.h"

static Symbol continuous_constant(DefinitionState *s) {
  Symbol continuous=require_real_complex_continuous(s),constant=require_constant_curve(s);
  return E(U(continuous,U(constant,R(X))));
}
static Symbol continuous_nonexpansive(DefinitionState *s) {
  Operations o=operations(s);Symbol nonexp=require_real_complex_nonexpansive(s),continuous=require_real_complex_continuous(s);
  return E(IMP(U(nonexp,R(X)),U(continuous,R(X))));
}
static Symbol continuous_real_axis(DefinitionState *s) {
  Symbol curve=require_real_axis_curve(s),continuous=require_real_complex_continuous(s);
  return E(U(continuous,R(curve)));
}
static Symbol continuous_horizontal(DefinitionState *s) {
  Symbol continuous=require_real_complex_continuous(s),curve=require_horizontal_curve(s);
  return E(U(continuous,U(curve,R(X))));
}
static Symbol continuous_vertical(DefinitionState *s) {
  Symbol continuous=require_real_complex_continuous(s),curve=require_vertical_curve(s);
  return E(U(continuous,U(curve,R(X))));
}
static Symbol continuous_interval_image(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),connected=require_plane_connected(s),image=require_curve_image_on(s),interval=require_real_interval(s);
  return E(IMP(U(continuous,R(X)),U(connected,A(image,R(X),A(interval,P0(R(Y)),P1(R(Y)))))));
}
static Symbol continuous_curve_image(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),connected=require_plane_connected(s),image=require_curve_image(s);
  return E(IMP(U(continuous,R(X)),U(connected,U(image,R(X)))));
}
static Symbol continuous_preimage_open(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),open=require_plane_open(s),relative=require_plane_open_in(s),pre=require_curve_preimage(s),reals=require_real_set(s);
  return E(IMP(AND(U(continuous,R(X)),U(open,R(Y))),A(relative,A(pre,R(X),R(Y)),R(reals))));
}
/* Local oscillation on the doubled ball, ready for a finite-cover proof. */
static Symbol continuous_local_oscillation(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),real=require_real(s);
  Symbol lt=require_real_less(s),add=require_real_add(s),d=require_plane_distance(s),apply=require_graph_apply(s);
  const DefinitionExpr *p=P0(R(Y)),*e=P1(R(Y)),*u=P0(B),*v=P1(B);
  const DefinitionExpr *radius=L(B),*center=L(L(p)),*f=L(L(R(X)));
  const DefinitionExpr *inside=AND(AND(U(real,u),U(real,v)),AND(A(lt,A(d,u,center),A(add,radius,radius)),A(lt,A(d,v,center),A(add,radius,radius))));
  const DefinitionExpr *oscillation=AI(inside,A(lt,A(d,A(apply,f,u),A(apply,f,v)),L(L(e))));
  return E(IMP(AND(U(continuous,R(X)),AND(U(real,p),AND(U(real,e),A(lt,ZERO,e)))),
    EA(AND(U(real,B),A(lt,ZERO,B)),oscillation)));
}
static Symbol clamp_valid(DefinitionState *s) {Symbol clamp=require_unit_clamp(s),real=require_real(s);return E(U(real,U(clamp,R(X))));}
static Symbol reverse_valid(DefinitionState *s) {Symbol reverse=require_unit_reverse(s),real=require_real(s);return E(U(real,U(reverse,R(X))));}
static Symbol clamp_nonexpansive(DefinitionState *s) {
  Symbol clamp=require_unit_clamp(s),sub=require_real_sub(s),abs=require_real_abs(s),le=require_real_le(s);
  return E(A(le,U(abs,A(sub,U(clamp,R(X)),U(clamp,R(Y)))),U(abs,A(sub,R(X),R(Y)))));
}
static Symbol reverse_distance(DefinitionState *s) {
  Operations o=operations(s);Symbol reverse=require_unit_reverse(s),sub=require_real_sub(s),abs=require_real_abs(s);
  return E(EQ(U(abs,A(sub,U(reverse,R(X)),U(reverse,R(Y)))),U(abs,A(sub,R(X),R(Y)))));
}
static Symbol clamp_curve_nonexpansive(DefinitionState *s) {Symbol curve=require_clamp_curve(s),nonexp=require_real_complex_nonexpansive(s);return E(U(nonexp,R(curve)));}
static Symbol reverse_parameter_nonexpansive(DefinitionState *s) {Symbol curve=require_reverse_parameter(s),nonexp=require_real_complex_nonexpansive(s);return E(U(nonexp,R(curve)));}
static Symbol clamp_curve_continuous(DefinitionState *s) {Symbol curve=require_clamp_curve(s),continuous=require_real_complex_continuous(s);return E(U(continuous,R(curve)));}
static Symbol reverse_parameter_continuous(DefinitionState *s) {Symbol curve=require_reverse_parameter(s),continuous=require_real_complex_continuous(s);return E(U(continuous,R(curve)));}
static Symbol real_graph_nonexpansive(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),reals=require_real_set(s),graph=require_function_graph(s),nonexp=require_real_complex_nonexpansive(s);
  Symbol let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s);
  Symbol abs=require_real_abs(s),sub=require_real_sub(s),le=require_real_le(s);
  const DefinitionExpr *a=P0(B),*b=P1(B),*rebound=A(comp,R(X),U(keep,R(tail)));
  const DefinitionExpr *typed=AI(U(real,B),U(real,R(X)));
  const DefinitionExpr *estimate=AI(AND(U(real,a),U(real,b)),A(le,U(abs,A(sub,A(let,a,rebound),A(let,b,rebound))),U(abs,A(sub,a,b))));
  return E(IMP(AND(typed,estimate),U(nonexp,A(graph,R(reals),R(X)))));
}
static Symbol clamp_range(DefinitionState *s) {
  Operations o=operations(s);Symbol clamp=require_unit_clamp(s),unit=require_real_unit_interval(s);return E(IN(U(clamp,R(X)),R(unit)));
}
static Symbol clamp_fixed(DefinitionState *s) {
  Operations o=operations(s);Symbol clamp=require_unit_clamp(s),unit=require_real_unit_interval(s);return E(IMP(IN(R(X),R(unit)),EQ(U(clamp,R(X)),R(X))));
}
static Symbol reverse_involution(DefinitionState *s) {
  Operations o=operations(s);Symbol reverse=require_unit_reverse(s),to=require_to_real(s);return E(EQ(U(reverse,U(reverse,R(X))),U(to,R(X))));
}
static Symbol continuous_interval_uniform(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),uniform=require_real_complex_uniform(s),interval=require_real_interval(s);
  return E(IMP(U(continuous,R(X)),A(uniform,R(X),A(interval,P0(R(Y)),P1(R(Y))))));
}
static Symbol continuous_curve_uniform(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),uniform=require_real_complex_uniform(s),unit=require_real_unit_interval(s);
  return E(IMP(U(continuous,R(X)),A(uniform,R(X),R(unit))));
}
static Symbol continuous_reparam_nonexpansive(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),continuous=require_real_complex_continuous(s),reparam=require_reparam_curve(s);
  Symbol let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s);
  Symbol abs=require_real_abs(s),sub=require_real_sub(s),le=require_real_le(s);
  const DefinitionExpr *a=P0(B),*b=P1(B),*rebound=A(comp,R(Y),U(keep,R(tail)));
  const DefinitionExpr *typed=AI(U(real,B),U(real,R(Y)));
  const DefinitionExpr *estimate=AI(AND(U(real,a),U(real,b)),A(le,U(abs,A(sub,A(let,a,rebound),A(let,b,rebound))),U(abs,A(sub,a,b))));
  return E(IMP(AND(U(continuous,R(X)),AND(typed,estimate)),U(continuous,A(reparam,R(X),R(Y)))));
}
static Symbol continuous_clamped(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),clamp=require_clamped_curve(s);
  return E(IMP(U(continuous,R(X)),U(continuous,U(clamp,R(X)))));
}
static Symbol continuous_reversed(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),reverse=require_reversed_curve(s);
  return E(IMP(U(continuous,R(X)),U(continuous,U(reverse,R(X)))));
}
/* Algebra of paths is independent of continuity of the supplied graph. */
static Symbol reparam_value(DefinitionState *s) {
  Operations o=operations(s);Symbol reparam=require_reparam_curve(s),apply=require_graph_apply(s),real=require_real(s),let=definition_symbol(s,"context.Let");
  const DefinitionExpr *f=P0(R(X)),*t=P1(R(X));
  return E(IMP(U(real,t),EQ(A(apply,A(reparam,f,R(Y)),t),A(apply,f,A(let,t,R(Y))))));
}
static Symbol reverse_range(DefinitionState *s) {
  Operations o=operations(s);Symbol reverse=require_unit_reverse(s),unit=require_real_unit_interval(s);
  return E(IMP(IN(R(X),R(unit)),IN(U(reverse,R(X)),R(unit))));
}
static Symbol clamped_value(DefinitionState *s) {
  Operations o=operations(s);Symbol curve=require_clamped_curve(s),apply=require_graph_apply(s),unit=require_real_unit_interval(s);
  return E(IMP(IN(R(Y),R(unit)),EQ(A(apply,U(curve,R(X)),R(Y)),A(apply,R(X),R(Y)))));
}
static Symbol reversed_value(DefinitionState *s) {
  Operations o=operations(s);Symbol curve=require_reversed_curve(s),reverse=require_unit_reverse(s),apply=require_graph_apply(s),real=require_real(s);
  return E(IMP(U(real,R(Y)),EQ(A(apply,U(curve,R(X)),R(Y)),A(apply,R(X),U(reverse,R(Y))))));
}
static Symbol reversed_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol curve=require_reversed_curve(s),apply=require_graph_apply(s);
  return E(AND(EQ(A(apply,U(curve,R(X)),ZERO),A(apply,R(X),ONE)),EQ(A(apply,U(curve,R(X)),ONE),A(apply,R(X),ZERO))));
}
static Symbol clamped_image(DefinitionState *s) {
  Operations o=operations(s);Symbol curve=require_clamped_curve(s),image=require_curve_image(s);
  return E(EQ(U(image,U(curve,R(X))),U(image,R(X))));
}
static Symbol reversed_image(DefinitionState *s) {
  Operations o=operations(s);Symbol curve=require_reversed_curve(s),image=require_curve_image(s);
  return E(EQ(U(image,U(curve,R(X))),U(image,R(X))));
}
static Symbol continuous_lipschitz(DefinitionState *s) {
  Operations o=operations(s);Symbol lip=require_real_complex_lipschitz(s),cont=require_real_complex_continuous(s);
  return E(IMP(A(lip,R(X),R(Y)),U(cont,R(X))));
}
static Symbol real_graph_value(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),reals=require_real_set(s),graph=require_function_graph(s),apply=require_graph_apply(s),let=definition_symbol(s,"context.Let");
  return E(IMP(U(real,R(X)),EQ(A(apply,A(graph,R(reals),R(Y)),R(X)),A(let,R(X),R(Y)))));
}
static Symbol real_graph_map(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),reals=require_real_set(s),graph=require_function_graph(s),map=require_real_complex_map(s);
  return E(IMP(AI(U(real,B),U(real,R(X))),U(map,A(graph,R(reals),R(X)))));
}
static Symbol affine_lipschitz(DefinitionState *s) {
  Operations o=operations(s);Symbol affine=require_affine_parameter(s),lip=require_real_complex_lipschitz(s),abs=require_real_abs(s),add=require_real_add(s);
  return E(A(lip,A(affine,R(X),R(Y)),A(add,U(abs,R(X)),ONE)));
}
static Symbol affine_continuous(DefinitionState *s) {
  Symbol affine=require_affine_parameter(s),cont=require_real_complex_continuous(s);
  return E(U(cont,A(affine,R(X),R(Y))));
}
static Symbol affine_value(DefinitionState *s) {
  Operations o=operations(s);Symbol affine=require_affine_parameter(s),apply=require_graph_apply(s),real=require_real(s),mul=require_real_mul(s),add=require_real_add(s);
  return E(IMP(U(real,R(Y)),EQ(A(apply,A(affine,V0,V1),R(Y)),A(add,A(mul,V0,R(Y)),V1))));
}
static Symbol reparam_map(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),map=require_real_complex_map(s),reparam=require_reparam_curve(s);
  return E(IMP(AND(U(map,R(X)),AI(U(real,B),U(real,R(Y)))),U(map,A(reparam,R(X),R(Y)))));
}
static Symbol compose_value(DefinitionState *s) {
  Operations o=operations(s);Symbol compose=require_compose_curve(s),apply=require_graph_apply(s),real=require_real(s);
  return E(IMP(U(real,R(Y)),EQ(A(apply,A(compose,V0,V1),R(Y)),A(apply,V0,A(apply,V1,R(Y))))));
}
static Symbol continuous_compose(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),rr=require_real_continuous(s),compose=require_compose_curve(s);
  return E(IMP(AND(U(continuous,R(X)),U(rr,R(Y))),U(continuous,A(compose,R(X),R(Y)))));
}
static Symbol affine_real_continuous(DefinitionState *s) {
  Symbol affine=require_affine_parameter(s),rr=require_real_continuous(s);return E(U(rr,A(affine,R(X),R(Y))));
}
static Symbol continuous_affine_reparam(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),affine=require_affine_parameter(s),compose=require_compose_curve(s);
  return E(IMP(U(continuous,R(X)),U(continuous,A(compose,R(X),A(affine,P0(R(Y)),P1(R(Y)))))));
}
static Symbol glue_value(DefinitionState *s) {
  Operations o=operations(s);Symbol glue=require_glue_curve(s),apply=require_graph_apply(s),real=require_real(s),le=require_real_le(s),to=require_to_real(s);
  const DefinitionExpr *cut=P0(R(Y)),*t=P1(R(Y));
  return E(IMP(U(real,t),EQ(A(apply,A(glue,R(X),cut),t),ITE(A(le,t,U(to,cut)),A(apply,V0,t),A(apply,V1,t)))));
}
static Symbol glue_map(DefinitionState *s) {
  Operations o=operations(s);Symbol glue=require_glue_curve(s),map=require_real_complex_map(s);
  return E(IMP(AND(U(map,V0),U(map,V1)),U(map,A(glue,R(X),R(Y)))));
}
static Symbol continuous_glue_cut(DefinitionState *s) {
  Operations o=operations(s);Symbol glue=require_glue_curve(s),at=require_real_complex_continuous_at(s),apply=require_graph_apply(s),to=require_to_real(s);
  const DefinitionExpr *c=U(to,R(Y));
  return E(IMP(AND(AND(A(at,V0,c),A(at,V1,c)),EQ(A(apply,V0,c),A(apply,V1,c))),A(at,A(glue,R(X),R(Y)),c)));
}
static Symbol continuous_glue(DefinitionState *s) {
  Operations o=operations(s);Symbol glue=require_glue_curve(s),continuous=require_real_complex_continuous(s),apply=require_graph_apply(s),to=require_to_real(s);
  const DefinitionExpr *c=U(to,R(Y));
  return E(IMP(AND(AND(U(continuous,V0),U(continuous,V1)),EQ(A(apply,V0,c),A(apply,V1,c))),U(continuous,A(glue,R(X),R(Y)))));
}
static Symbol continuous_concat(DefinitionState *s) {
  Operations o=operations(s);Symbol concat=require_concat_curve(s),continuous=require_real_complex_continuous(s),apply=require_graph_apply(s);
  return E(IMP(AND(AND(U(continuous,R(X)),U(continuous,R(Y))),EQ(A(apply,R(X),ONE),A(apply,R(Y),ZERO))),U(continuous,A(concat,R(X),R(Y)))));
}
static Symbol unit_midpoint(DefinitionState *s) {
  Operations o=operations(s);Symbol add=require_real_add(s),inv=require_real_inv(s),mul=require_real_mul(s),real=require_real(s),lt=require_real_less(s);
  const DefinitionExpr *two=A(add,ONE,ONE),*h=U(inv,two);
  return E(AND(U(real,h),AND(A(lt,ZERO,h),AND(A(lt,h,ONE),EQ(A(mul,two,h),ONE)))));
}
static Symbol concat_value(DefinitionState *s) {
  Operations o=operations(s);Symbol concat=require_concat_curve(s),apply=require_graph_apply(s),real=require_real(s),le=require_real_le(s),add=require_real_add(s),mul=require_real_mul(s),sub=require_real_sub(s),inv=require_real_inv(s);
  const DefinitionExpr *two=A(add,ONE,ONE),*h=U(inv,two),*twot=A(mul,two,R(Y));
  return E(IMP(U(real,R(Y)),EQ(A(apply,A(concat,V0,V1),R(Y)),ITE(A(le,R(Y),h),A(apply,V0,twot),A(apply,V1,A(sub,twot,ONE))))));
}
static Symbol concat_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol concat=require_concat_curve(s),apply=require_graph_apply(s);
  const DefinitionExpr *fg=A(concat,R(X),R(Y));
  return E(AND(EQ(A(apply,fg,ZERO),A(apply,R(X),ZERO)),EQ(A(apply,fg,ONE),A(apply,R(Y),ONE))));
}
static Symbol concat_parameter_recovery(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),add=require_real_add(s),mul=require_real_mul(s),sub=require_real_sub(s),inv=require_real_inv(s);
  const DefinitionExpr *two=A(add,ONE,ONE),*half=U(inv,two),*twot=A(mul,two,R(X));
  return E(IMP(U(real,R(X)),AND(EQ(A(mul,twot,half),R(X)),EQ(A(mul,A(add,A(sub,twot,ONE),ONE),half),R(X)))));
}
static Symbol concat_injective(DefinitionState *s) {
  Operations o=operations(s);Symbol injective=require_graph_injective_on(s),unit=require_real_unit_interval(s),concat=require_concat_curve(s),apply=require_graph_apply(s),image=require_curve_image(s),inter=require_intersection(s),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *join=A(apply,R(X),ONE),*same=EQ(join,A(apply,R(Y),ZERO));
  const DefinitionExpr *only=SUBSET(A(inter,U(image,R(X)),U(image,R(Y))),U(single,join));
  return E(IMP(AND(AND(A(injective,R(X),R(unit)),A(injective,R(Y),R(unit))),AND(same,only)),A(injective,A(concat,R(X),R(Y)),R(unit))));
}
static Symbol curve_join_parameters(DefinitionState *s) {
  Operations o=operations(s);Symbol injective=require_graph_injective_on(s),unit=require_real_unit_interval(s),apply=require_graph_apply(s),image=require_curve_image(s),inter=require_intersection(s),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *f=V0,*g=V1,*u=P0(R(Y)),*v=P1(R(Y)),*join=A(apply,f,ONE);
  const DefinitionExpr *geometry=AND(AND(A(injective,f,R(unit)),A(injective,g,R(unit))),AND(EQ(join,A(apply,g,ZERO)),SUBSET(A(inter,U(image,f),U(image,g)),U(single,join))));
  return E(IMP(AND(geometry,AND(AND(IN(u,R(unit)),IN(v,R(unit))),EQ(A(apply,f,u),A(apply,g,v)))),AND(EQ(u,ONE),EQ(v,ZERO))));
}
static Symbol arc_cycle(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),closed=require_simple_closed_curve(s),concat=require_concat_curve(s),apply=require_graph_apply(s),image=require_curve_image(s),inter=require_intersection(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *start=A(apply,R(X),ZERO),*end=A(apply,R(X),ONE);
  const DefinitionExpr *ends=AND(EQ(end,A(apply,R(Y),ZERO)),EQ(start,A(apply,R(Y),ONE)));
  const DefinitionExpr *only=SUBSET(A(inter,U(image,R(X)),U(image,R(Y))),A(upair,end,start));
  return E(IMP(AND(AND(U(arc,R(X)),U(arc,R(Y))),AND(ends,only)),U(closed,A(concat,R(X),R(Y)))));
}
static Symbol half_unit_bounds(DefinitionState *s) {
  Operations o=operations(s);Symbol half=require_real_half_unit_interval(s),unit=require_real_unit_interval(s);
  return E(IMP(IN(R(X),R(half)),AND(IN(R(X),R(unit)),NOT(EQ(R(X),ONE)))));
}
static Symbol concat_cycle_injective(DefinitionState *s) {
  Operations o=operations(s);Symbol injective=require_graph_injective_on(s),unit=require_real_unit_interval(s),half=require_real_half_unit_interval(s),concat=require_concat_curve(s),apply=require_graph_apply(s),image=require_curve_image(s),inter=require_intersection(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *start=A(apply,R(X),ZERO),*end=A(apply,R(X),ONE);
  const DefinitionExpr *ends=AND(EQ(end,A(apply,R(Y),ZERO)),EQ(start,A(apply,R(Y),ONE)));
  const DefinitionExpr *only=SUBSET(A(inter,U(image,R(X)),U(image,R(Y))),A(upair,end,start));
  return E(IMP(AND(AND(A(injective,R(X),R(unit)),A(injective,R(Y),R(unit))),AND(ends,only)),A(injective,A(concat,R(X),R(Y)),R(half))));
}
static Symbol curve_cycle_parameters(DefinitionState *s) {
  Operations o=operations(s);Symbol injective=require_graph_injective_on(s),unit=require_real_unit_interval(s),apply=require_graph_apply(s),image=require_curve_image(s),inter=require_intersection(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *f=V0,*g=V1,*u=P0(R(Y)),*v=P1(R(Y)),*start=A(apply,f,ZERO),*end=A(apply,f,ONE);
  const DefinitionExpr *ends=AND(EQ(end,A(apply,g,ZERO)),EQ(start,A(apply,g,ONE)));
  const DefinitionExpr *geometry=AND(AND(A(injective,f,R(unit)),A(injective,g,R(unit))),AND(ends,SUBSET(A(inter,U(image,f),U(image,g)),A(upair,end,start))));
  return E(IMP(AND(geometry,AND(AND(IN(u,R(unit)),IN(v,R(unit))),EQ(A(apply,f,u),A(apply,g,v)))),OR(AND(EQ(u,ONE),EQ(v,ZERO)),AND(EQ(u,ZERO),EQ(v,ONE)))));
}
static Symbol arc_reversed(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),reverse=require_reversed_curve(s);
  return E(IMP(U(arc,R(X)),U(arc,U(reverse,R(X)))));
}
static Symbol arc_concat(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),concat=require_concat_curve(s),apply=require_graph_apply(s),image=require_curve_image(s),inter=require_intersection(s),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *join=A(apply,R(X),ONE),*same=EQ(join,A(apply,R(Y),ZERO));
  return E(IMP(AND(AND(U(arc,R(X)),U(arc,R(Y))),AND(same,SUBSET(A(inter,U(image,R(X)),U(image,R(Y))),U(single,join)))),U(arc,A(concat,R(X),R(Y)))));
}
static Symbol concat_parameters(DefinitionState *s) {
  Operations o=operations(s);Symbol add=require_real_add(s),mul=require_real_mul(s),sub=require_real_sub(s),inv=require_real_inv(s),unit=require_real_unit_interval(s),le=require_real_le(s);
  const DefinitionExpr *two=A(add,ONE,ONE),*h=U(inv,two),*v=A(mul,two,R(X));
  return E(IMP(IN(R(X),R(unit)),AND(IMP(A(le,R(X),h),IN(v,R(unit))),IMP(A(le,h,R(X)),IN(A(sub,v,ONE),R(unit))))));
}
static Symbol concat_half_left(DefinitionState *s) {
  Operations o=operations(s);Symbol add=require_real_add(s),mul=require_real_mul(s),inv=require_real_inv(s),unit=require_real_unit_interval(s),le=require_real_le(s);
  const DefinitionExpr *two=A(add,ONE,ONE),*h=U(inv,two),*q=A(mul,R(X),h);
  return E(IMP(IN(R(X),R(unit)),AND(IN(q,R(unit)),AND(A(le,q,h),EQ(A(mul,two,q),R(X))))));
}
static Symbol concat_half_right(DefinitionState *s) {
  Operations o=operations(s);Symbol add=require_real_add(s),mul=require_real_mul(s),sub=require_real_sub(s),inv=require_real_inv(s),unit=require_real_unit_interval(s),lt=require_real_less(s);
  const DefinitionExpr *two=A(add,ONE,ONE),*h=U(inv,two),*q=A(mul,A(add,R(X),ONE),h);
  return E(IMP(IN(R(X),R(unit)),AND(IN(q,R(unit)),AND(OR(EQ(R(X),ZERO),A(lt,h,q)),EQ(A(sub,A(mul,two,q),ONE),R(X))))));
}
static Symbol concat_image(DefinitionState *s) {
  Operations o=operations(s);Symbol concat=require_concat_curve(s),apply=require_graph_apply(s),image=require_curve_image(s),join=definition_symbol(s,"set.Union2");
  return E(IMP(EQ(A(apply,R(X),ONE),A(apply,R(Y),ZERO)),EQ(U(image,A(concat,R(X),R(Y))),A(join,U(image,R(X)),U(image,R(Y))))));
}
static Symbol constant_value(DefinitionState *s) {
  Operations o=operations(s);Symbol curve=require_constant_curve(s),apply=require_graph_apply(s),real=require_real(s),to=require_to_cpx(s);
  return E(IMP(U(real,R(Y)),EQ(A(apply,U(curve,R(X)),R(Y)),U(to,R(X)))));
}
static Symbol curve_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol image=require_curve_image(s),apply=require_graph_apply(s);
  return E(AND(IN(A(apply,R(X),ZERO),U(image,R(X))),IN(A(apply,R(X),ONE),U(image,R(X)))));
}
static Symbol unit_product(DefinitionState *s) {
  Operations o=operations(s);Symbol unit=require_real_unit_interval(s),mul=require_real_mul(s);
  return E(IMP(AND(IN(R(X),R(unit)),IN(R(Y),R(unit))),IN(A(mul,R(X),R(Y)),R(unit))));
}
static Symbol continuous_prefix(DefinitionState *s) {
  Operations o=operations(s);Symbol prefix=require_prefix_curve(s),cont=require_real_complex_continuous(s);
  return E(IMP(U(cont,R(X)),U(cont,A(prefix,R(X),R(Y)))));
}
static Symbol prefix_value(DefinitionState *s) {
  Operations o=operations(s);Symbol prefix=require_prefix_curve(s),apply=require_graph_apply(s),real=require_real(s),mul=require_real_mul(s);
  return E(IMP(U(real,R(Y)),EQ(A(apply,A(prefix,V0,V1),R(Y)),A(apply,V0,A(mul,V1,R(Y))))));
}
static Symbol prefix_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol prefix=require_prefix_curve(s),apply=require_graph_apply(s),real=require_real(s);
  const DefinitionExpr *p=A(prefix,R(X),R(Y));
  return E(IMP(U(real,R(Y)),AND(EQ(A(apply,p,ZERO),A(apply,R(X),ZERO)),EQ(A(apply,p,ONE),A(apply,R(X),R(Y))))));
}
static Symbol prefix_image(DefinitionState *s) {
  Operations o=operations(s);Symbol prefix=require_prefix_curve(s),image=require_curve_image(s),unit=require_real_unit_interval(s);
  return E(IMP(IN(R(Y),R(unit)),SUBSET(U(image,A(prefix,R(X),R(Y))),U(image,R(X)))));
}
static Symbol real_continuous_value(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_continuous(s),real=require_real(s),apply=require_graph_apply(s);
  return E(IMP(AND(U(continuous,R(X)),U(real,R(Y))),U(real,A(apply,R(X),R(Y)))));
}
static Symbol continuous_curve_complement_open(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),open=require_plane_open(s),complement=require_plane_complement(s),image=require_curve_image(s);
  return E(IMP(U(continuous,R(X)),U(open,U(complement,U(image,R(X))))));
}
static Symbol arc_joined_symmetric(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_arc_joined(s);
  return E(IMP(A(joined,R(X),R(Y)),A(joined,PAIR(V1,V0),R(Y))));
}
static Symbol arc_joined_subset(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_arc_joined(s);
  return E(IMP(AND(A(joined,R(X),P0(R(Y))),SUBSET(P0(R(Y)),P1(R(Y)))),A(joined,R(X),P1(R(Y)))));
}

/* Named statements in the public catalogue. */
JORDAN_LAW("continuous-constant","Constant maps R to C are continuous",continuous_constant);
JORDAN_LAW("continuous-nonexpansive","Nonexpansive real-to-complex maps are continuous",continuous_nonexpansive);
JORDAN_LAW("continuous-real-axis","The real axis parametrization is continuous",continuous_real_axis);
JORDAN_LAW("continuous-horizontal","Horizontal coordinate curves are continuous",continuous_horizontal);
JORDAN_LAW("continuous-vertical","Vertical coordinate curves are continuous",continuous_vertical);
JORDAN_LAW("continuous-interval-image","The continuous image of a closed interval is connected",continuous_interval_image);
JORDAN_LAW("continuous-curve-image","The unit-interval image of a continuous curve is connected",continuous_curve_image);
JORDAN_LAW("continuous-preimage-open","A continuous curve pulls open sets back to relatively open real sets",continuous_preimage_open);
JORDAN_LAW("continuous-local-oscillation","Continuity supplies a doubled ball with uniformly small oscillation",continuous_local_oscillation);
JORDAN_LAW("continuous-interval-uniform","Continuous curves are uniformly continuous on closed real intervals",continuous_interval_uniform);
JORDAN_LAW("continuous-curve-uniform","Continuous curves are uniformly continuous on the unit interval",continuous_curve_uniform);
JORDAN_BINDER_LAW("real-graph-nonexpansive","A real-valued nonexpansive binder defines a nonexpansive curve",1,1,real_graph_nonexpansive);
JORDAN_LAW("clamp-range","Clamping lands in the unit interval",clamp_range);
JORDAN_LAW("clamp-fixed","Clamping fixes every point of the unit interval",clamp_fixed);
JORDAN_LAW("reverse-involution","Reversing twice normalizes the real parameter",reverse_involution);
JORDAN_LAW("clamp-valid","Clamping returns a real number",clamp_valid);
JORDAN_LAW("reverse-valid","Parameter reversal returns a real number",reverse_valid);
JORDAN_LAW("clamp-nonexpansive","Clamping does not increase real distance",clamp_nonexpansive);
JORDAN_LAW("reverse-distance","Parameter reversal preserves real distance",reverse_distance);
JORDAN_LAW("clamp-curve-nonexpansive","The clamp graph is nonexpansive",clamp_curve_nonexpansive);
JORDAN_LAW("reverse-parameter-nonexpansive","The reversal graph is nonexpansive",reverse_parameter_nonexpansive);
JORDAN_LAW("clamp-curve-continuous","The clamp graph is continuous",clamp_curve_continuous);
JORDAN_LAW("reverse-parameter-continuous","The reversal graph is continuous",reverse_parameter_continuous);
JORDAN_BINDER_LAW("continuous-reparam-nonexpansive","Nonexpansive real parameter bodies preserve continuity",2,2,continuous_reparam_nonexpansive);
JORDAN_LAW("continuous-clamped","Clamping the parameter preserves curve continuity",continuous_clamped);
JORDAN_LAW("continuous-reversed","Reversing the parameter preserves curve continuity",continuous_reversed);
JORDAN_BINDER_LAW("reparam-value","Evaluation of a reparametrized graph at a real input",2,2,reparam_value);
JORDAN_LAW("reverse-range","Reversal preserves the unit interval",reverse_range);
JORDAN_LAW("clamped-value","Clamping leaves curve values on the unit interval unchanged",clamped_value);
JORDAN_LAW("reversed-value","Reversal evaluates the original curve at one minus the parameter",reversed_value);
JORDAN_LAW("reversed-endpoints","Reversal swaps the curve endpoints",reversed_endpoints);
JORDAN_LAW("clamped-image","Clamping preserves the unit-interval curve image",clamped_image);
JORDAN_LAW("reversed-image","Reversal preserves the unit-interval curve image",reversed_image);
JORDAN_LAW("continuous-lipschitz","A positive Lipschitz bound implies continuity",continuous_lipschitz);
JORDAN_BINDER_LAW("real-graph-map","A real-valued binder defines a real-to-complex graph",1,1,real_graph_map);
JORDAN_LAW("affine-value","Evaluation of an affine real parameter graph",affine_value);
JORDAN_LAW("affine-lipschitz","Affine real parameter maps have a positive Lipschitz bound",affine_lipschitz);
JORDAN_LAW("affine-continuous","Affine real parameter maps are continuous",affine_continuous);
JORDAN_BINDER_LAW("real-graph-value","Evaluation of a real-domain graph at a real input",2,2,real_graph_value);
JORDAN_BINDER_LAW("reparam-map","Real-valued reparametrization preserves real-to-complex graph typing",2,2,reparam_map);
JORDAN_LAW("compose-value","Evaluation of a composed curve at a real parameter",compose_value);
JORDAN_LAW("continuous-compose","Composition with a real-valued continuous parameter map is continuous",continuous_compose);
JORDAN_LAW("affine-real-continuous","Affine parameters are real-valued and continuous",affine_real_continuous);
JORDAN_LAW("continuous-affine-reparam","Affine reparametrization preserves continuity",continuous_affine_reparam);
JORDAN_LAW("glue-value","Evaluation of two curves pasted at a real cut",glue_value);
JORDAN_LAW("glue-map","Pasting preserves real-to-complex graph typing",glue_map);
JORDAN_LAW("continuous-glue-cut","Pasting curves agreeing at the cut preserves continuity there",continuous_glue_cut);
JORDAN_LAW("continuous-glue","Pasting continuous curves agreeing at the cut preserves continuity",continuous_glue);
JORDAN_LAW("continuous-concat","Concatenating continuous curves with matching endpoints preserves continuity",continuous_concat);
JORDAN_LAW("unit-midpoint","The real midpoint is strictly inside the unit interval and doubles to one",unit_midpoint);
JORDAN_LAW("concat-value","Evaluation of a concatenated curve at a real parameter",concat_value);
JORDAN_LAW("concat-endpoints","Concatenation takes the first start and the second endpoint",concat_endpoints);
JORDAN_LAW("concat-parameter-recovery","The two affine halves recover their original real parameter",concat_parameter_recovery);
JORDAN_LAW("concat-injective","Curves meeting only at their join concatenate injectively",concat_injective);
JORDAN_LAW("curve-join-parameters","Equal values of joined injective curves come from their joined endpoints",curve_join_parameters);
JORDAN_LAW("curve-cycle-parameters","Equal values on two injective cycle halves occur only at opposite endpoints",curve_cycle_parameters);
JORDAN_LAW("half-unit-bounds","Half-open unit parameters belong to the closed interval and differ from one",half_unit_bounds);
JORDAN_LAW("concat-cycle-injective","Two injective cycle halves concatenate injectively on the half-open interval",concat_cycle_injective);
JORDAN_LAW("arc-cycle","Two arcs meeting only at their oppositely paired endpoints form a simple closed curve",arc_cycle);
JORDAN_LAW("arc-reversed","Reversing an arc preserves injectivity and continuity",arc_reversed);
JORDAN_LAW("arc-concat","Arcs meeting only at their joined endpoint concatenate to an arc",arc_concat);
JORDAN_LAW("concat-parameters","Concatenation parameters stay in the unit interval on their respective halves",concat_parameters);
JORDAN_LAW("concat-half-left","Every unit parameter has a preimage in the left half",concat_half_left);
JORDAN_LAW("concat-half-right","Every unit parameter has a preimage in the right half",concat_half_right);
JORDAN_LAW("concat-image","Concatenation with matching endpoints has the union of the two curve images",concat_image);
JORDAN_LAW("constant-value","Evaluation of a constant curve at a real parameter",constant_value);
JORDAN_LAW("curve-endpoints","Both endpoints belong to the unit-interval image of any graph",curve_endpoints);
JORDAN_LAW("unit-product","Products of unit-interval parameters remain in the unit interval",unit_product);
JORDAN_LAW("continuous-prefix","Prefix reparametrization preserves continuity",continuous_prefix);
JORDAN_LAW("prefix-value","Evaluation of a prefix curve at a real parameter",prefix_value);
JORDAN_LAW("prefix-endpoints","A prefix runs from the original start to the chosen parameter",prefix_endpoints);
JORDAN_LAW("prefix-image","A unit-interval prefix has image contained in the original image",prefix_image);
JORDAN_LAW("continuous-curve-complement-open","continuous curve complement open",continuous_curve_complement_open);
JORDAN_LAW("arc-joined-symmetric","Arc joining is symmetric",arc_joined_symmetric);
JORDAN_LAW("arc-joined-subset","Arc joining persists in a larger ambient set",arc_joined_subset);
JORDAN_LAW("real-continuous-value","Real-valued continuous graphs take real values",real_continuous_value);
static Symbol curve_image_extensionality(DefinitionState *s) {
  Operations o=operations(s);Symbol at=require_graph_apply(s),image=require_curve_image(s);
  return E(IMP(AI(IN(B,L(R(require_real_unit_interval(s)))),EQ(A(at,L(R(X)),B),A(at,L(R(Y)),B))),EQ(U(image,R(X)),U(image,R(Y)))));
}
JORDAN_LAW("curve-image-extensionality","Agreement on the unit interval implies equality of curve traces",curve_image_extensionality);
