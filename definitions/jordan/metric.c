#include "internal.h"

/* Small initial topology milestones. These are challenges, not admitted facts. */
static Symbol distance_symmetric(DefinitionState *s) {
  Operations o=operations(s);Symbol d=require_plane_distance(s);
  return E(EQ(A(d,R(X),R(Y)),A(d,R(Y),R(X))));
}
static Symbol distance_zero(DefinitionState *s) {
  Operations o=operations(s);Symbol d=require_plane_distance(s),to=require_to_cpx(s);
  return E(EQ(EQ(A(d,R(X),R(Y)),ZERO),EQ(U(to,R(X)),U(to,R(Y)))));
}
static Symbol distance_triangle(DefinitionState *s) {
  Operations o=operations(s);Symbol d=require_plane_distance(s),add=require_real_add(s),le=require_real_le(s);
  return E(A(le,A(d,V0,R(Y)),A(add,A(d,V0,V1),A(d,V1,R(Y)))));
}
static Symbol distance_nonnegative(DefinitionState *s) {
  Operations o=operations(s);Symbol d=require_plane_distance(s),le=require_real_le(s);
  return E(A(le,ZERO,A(d,R(X),R(Y))));
}
static Symbol ball_open(DefinitionState *s) {
  Symbol ball=require_plane_ball(s),open=require_plane_open(s);
  return E(U(open,A(ball,R(X),R(Y))));
}
static Symbol open_empty(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_plane_open(s);return E(U(open,ZERO));
}
static Symbol open_plane(DefinitionState *s) {
  Symbol open=require_plane_open(s),c=require_complex_set(s);return E(U(open,R(c)));
}
static Symbol open_union(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_plane_open(s),join=definition_symbol(s,"set.Union2");
  return E(IMP(AND(U(open,R(X)),U(open,R(Y))),U(open,A(join,R(X),R(Y)))));
}
static Symbol open_intersection(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_plane_open(s),inter=require_intersection(s);
  return E(IMP(AND(U(open,R(X)),U(open,R(Y))),U(open,A(inter,R(X),R(Y)))));
}
static Symbol open_bigunion(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_plane_open(s),join=definition_symbol(s,"set.Bigunion");
  return E(IMP(AI(IN(B,L(R(X))),U(open,B)),U(open,U(join,R(X)))));
}
static Symbol open_relative(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_plane_open(s),relative=require_plane_open_in(s);
  return E(IMP(AND(U(open,R(X)),SUBSET(R(X),R(Y))),A(relative,R(X),R(Y))));
}
static Symbol relative_open_ambient(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_plane_open(s),relative=require_plane_open_in(s);
  return E(IMP(AND(A(relative,R(X),R(Y)),U(open,R(Y))),U(open,R(X))));
}
static Symbol relative_open_self(DefinitionState *s) {
  Operations o=operations(s);Symbol relative=require_plane_open_in(s),c=require_complex_set(s);
  return E(IMP(SUBSET(R(X),R(c)),A(relative,R(X),R(X))));
}
static Symbol relative_open_empty(DefinitionState *s) {
  Operations o=operations(s);Symbol relative=require_plane_open_in(s);
  return E(A(relative,ZERO,R(X)));
}
static Symbol relative_open_restrict(DefinitionState *s) {
  Operations o=operations(s);Symbol relative=require_plane_open_in(s),inter=require_intersection(s);
  return E(IMP(AND(A(relative,V0,V1),SUBSET(R(Y),V1)),A(relative,A(inter,V0,R(Y)),R(Y))));
}
static Symbol relative_open_transitive(DefinitionState *s) {
  Operations o=operations(s);Symbol relative=require_plane_open_in(s);
  return E(IMP(AND(A(relative,V0,V1),A(relative,V1,R(Y))),A(relative,V0,R(Y))));
}
static Symbol relative_open_union(DefinitionState *s) {
  Operations o=operations(s);Symbol relative=require_plane_open_in(s),join=definition_symbol(s,"set.Union2");
  return E(IMP(AND(A(relative,V0,R(Y)),A(relative,V1,R(Y))),A(relative,A(join,V0,V1),R(Y))));
}
static Symbol distance_real_axis(DefinitionState *s) {
  Operations o=operations(s);Symbol d=require_plane_distance(s),to=require_to_real(s),abs=require_real_abs(s),sub=require_real_sub(s);
  return E(EQ(A(d,U(to,R(X)),U(to,R(Y))),U(abs,A(sub,R(X),R(Y)))));
}
static Symbol nonexpansive_real_axis(DefinitionState *s) {
  Symbol curve=require_real_axis_curve(s),nonexp=require_real_complex_nonexpansive(s);
  return E(U(nonexp,R(curve)));
}
static Symbol interval_membership(DefinitionState *s) {
  Operations o=operations(s);Symbol interval=require_real_interval(s),real=require_real(s),le=require_real_le(s);
  return E(EQ(IN(R(Y),A(interval,V0,V1)),AND(U(real,R(Y)),AND(A(le,V0,R(Y)),A(le,R(Y),V1)))));
}
static Symbol interval_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol interval=require_real_interval(s),to=require_to_real(s),le=require_real_le(s);
  return E(IMP(A(le,R(X),R(Y)),AND(IN(U(to,R(X)),A(interval,R(X),R(Y))),IN(U(to,R(Y)),A(interval,R(X),R(Y))))));
}
static Symbol interval_nonempty(DefinitionState *s) {
  Operations o=operations(s);Symbol interval=require_real_interval(s),le=require_real_le(s);
  return E(EQ(NOT(EQ(A(interval,R(X),R(Y)),ZERO)),A(le,R(X),R(Y))));
}
static Symbol interval_supremum(DefinitionState *s) {
  Operations o=operations(s);Symbol interval=require_real_interval(s),sup=require_real_sup(s);
  return E(IMP(AND(NOT(EQ(V0,ZERO)),SUBSET(V0,A(interval,V1,R(Y)))),IN(U(sup,V0),A(interval,V1,R(Y)))));
}
static Symbol relative_open_radius(DefinitionState *s) {
  Operations o=operations(s);Symbol relative=require_plane_open_in(s),real=require_real(s),lt=require_real_less(s),ball=require_plane_ball(s),inter=require_intersection(s);
  return E(IMP(AND(A(relative,V0,V1),IN(R(Y),V0)),EA(AND(U(real,B),A(lt,ZERO,B)),SUBSET(A(inter,A(ball,L(R(Y)),B),L(V1)),L(V0)))));
}
static Symbol interval_singleton(DefinitionState *s) {
  Operations o=operations(s);Symbol interval=require_real_interval(s),to=require_to_real(s),singleton=definition_symbol(s,"set.Singleton");
  return E(EQ(A(interval,R(X),R(X)),U(singleton,U(to,R(X)))));
}
static Symbol open_envelope(DefinitionState *s) {
  Symbol open=require_plane_open(s),envelope=require_plane_open_envelope(s);
  return E(U(open,A(envelope,R(X),R(Y))));
}
static Symbol relative_open_envelope(DefinitionState *s) {
  Operations o=operations(s);Symbol relative=require_plane_open_in(s),envelope=require_plane_open_envelope(s),inter=require_intersection(s);
  return E(IMP(A(relative,R(X),R(Y)),EQ(R(X),A(inter,A(envelope,R(X),R(Y)),R(Y)))));
}
static Symbol distance_positive(DefinitionState *s) {
  Operations o=operations(s);Symbol to=require_to_cpx(s),d=require_plane_distance(s),lt=require_real_less(s);
  return E(IMP(NOT(EQ(U(to,R(X)),U(to,R(Y)))),A(lt,ZERO,A(d,R(X),R(Y)))));
}
static Symbol balls_disjoint(DefinitionState *s) {
  Operations o=operations(s);Symbol d=require_plane_distance(s),ball=require_plane_ball(s),le=require_real_le(s),add=require_real_add(s),disjoint=definition_symbol(s,"set.Disjoint");
  return E(IMP(A(le,A(add,P0(R(Y)),P1(R(Y))),A(d,V0,V1)),A(disjoint,A(ball,V0,P0(R(Y))),A(ball,V1,P1(R(Y))))));
}
static Symbol point_separated_empty(DefinitionState *s) {
  Operations o=operations(s);Symbol sep=require_plane_point_separated(s),c=require_complex_set(s);
  return E(IMP(IN(R(X),R(c)),A(sep,R(X),ZERO)));
}
static Symbol point_separated_subset(DefinitionState *s) {
  Operations o=operations(s);Symbol sep=require_plane_point_separated(s);
  return E(IMP(AND(A(sep,R(X),P0(R(Y))),SUBSET(P1(R(Y)),P0(R(Y)))),A(sep,R(X),P1(R(Y)))));
}
static Symbol point_separated_union(DefinitionState *s) {
  Operations o=operations(s);Symbol sep=require_plane_point_separated(s),join=definition_symbol(s,"set.Union2");
  return E(IMP(AND(A(sep,R(X),P0(R(Y))),A(sep,R(X),P1(R(Y)))),A(sep,R(X),A(join,P0(R(Y)),P1(R(Y))))));
}
static Symbol point_separated_finite(DefinitionState *s) {
  Operations o=operations(s);Symbol sep=require_plane_point_separated(s),finite=require_finite(s),c=require_complex_set(s),bigunion=definition_symbol(s,"set.Bigunion");
  return E(IMP(AND(IN(R(X),R(c)),AND(U(finite,R(Y)),AI(IN(B,L(R(Y))),A(sep,L(R(X)),B)))),A(sep,R(X),U(bigunion,R(Y)))));
}
static Symbol nonexpansive_horizontal(DefinitionState *s) {
  Symbol nonexp=require_real_complex_nonexpansive(s),curve=require_horizontal_curve(s);
  return E(U(nonexp,U(curve,R(X))));
}
static Symbol nonexpansive_vertical(DefinitionState *s) {
  Symbol nonexp=require_real_complex_nonexpansive(s),curve=require_vertical_curve(s);
  return E(U(nonexp,U(curve,R(X))));
}
static Symbol relative_open_local(DefinitionState *s) {
  Operations o=operations(s);Symbol relative=require_plane_open_in(s),real=require_real(s),lt=require_real_less(s),ball=require_plane_ball(s),inter=require_intersection(s),c=require_complex_set(s);
  const DefinitionExpr *local=AI(IN(B,L(R(X))),EA(AND(U(real,B),A(lt,ZERO,B)),
    SUBSET(A(inter,A(ball,L(B),B),L(L(R(Y)))),L(L(R(X))))));
  return E(EQ(A(relative,R(X),R(Y)),AND(SUBSET(R(X),R(Y)),AND(SUBSET(R(X),R(c)),local))));
}
static Symbol absolute_strict_upper(DefinitionState *s) {
  Operations o=operations(s);Symbol abs=require_real_abs(s),lt=require_real_less(s),neg=require_real_neg(s);
  return E(EQ(A(lt,U(abs,R(X)),R(Y)),AND(A(lt,R(X),R(Y)),A(lt,U(neg,R(X)),R(Y)))));
}
static Symbol ball_real_axis(DefinitionState *s) {
  Operations o=operations(s);Symbol ball=require_plane_ball(s),to=require_to_real(s),abs=require_real_abs(s),sub=require_real_sub(s),lt=require_real_less(s);
  return E(EQ(IN(U(to,V0),A(ball,U(to,V1),R(Y))),A(lt,U(abs,A(sub,V0,V1)),R(Y))));
}
static Symbol real_left_ball(DefinitionState *s) {
  Operations o=operations(s);Symbol ball=require_plane_ball(s),to=require_to_real(s),sub=require_real_sub(s),lt=require_real_less(s),le=require_real_le(s);
  return E(IMP(AND(A(lt,ZERO,R(Y)),AND(A(lt,A(sub,V1,R(Y)),V0),A(le,V0,V1))),IN(U(to,V0),A(ball,U(to,V1),R(Y)))));
}
static Symbol real_right_ball(DefinitionState *s) {
  Operations o=operations(s);Symbol ball=require_plane_ball(s),to=require_to_real(s),add=require_real_add(s),lt=require_real_less(s),le=require_real_le(s);
  return E(IMP(AND(A(lt,ZERO,R(Y)),AND(A(le,V1,V0),A(lt,V0,A(add,V1,R(Y))))),IN(U(to,V0),A(ball,U(to,V1),R(Y)))));
}
static Symbol real_right_neighbor(DefinitionState *s) {
  Operations o=operations(s);Symbol ball=require_plane_ball(s),to=require_to_real(s),real=require_real(s),lt=require_real_less(s);
  return E(IMP(AND(A(lt,V0,V1),A(lt,ZERO,R(Y))),EA(U(real,B),AND(A(lt,L(V0),B),AND(A(lt,B,L(V1)),IN(B,A(ball,U(to,L(V0)),L(R(Y)))))))));
}
static Symbol uniform_nonexpansive(DefinitionState *s) {
  Operations o=operations(s);Symbol nonexp=require_real_complex_nonexpansive(s),reals=require_real_set(s),uniform=require_real_complex_uniform(s);
  return E(IMP(AND(U(nonexp,R(X)),SUBSET(R(Y),R(reals))),A(uniform,R(X),R(Y))));
}
static Symbol closed_point_ball(DefinitionState *s) {
  Operations o=operations(s);Symbol closed=require_plane_closed(s),comp=require_plane_complement(s),ball=require_plane_ball(s);
  Symbol real=require_real(s),lt=require_real_less(s),add=require_real_add(s);
  return E(IMP(AND(U(closed,R(Y)),IN(R(X),U(comp,R(Y)))),
    EA(AND(U(real,B),A(lt,ZERO,B)),SUBSET(A(ball,L(R(X)),A(add,B,B)),U(comp,L(R(Y)))))));
}
static Symbol ball_complement_gap(DefinitionState *s) {
  Operations o=operations(s);Symbol c=require_complex_set(s),comp=require_plane_complement(s),ball=require_plane_ball(s),d=require_plane_distance(s);
  Symbol add=require_real_add(s),le=require_real_le(s);
  const DefinitionExpr *p=P0(R(X)),*r=P1(R(X)),*a=P0(B),*b=P1(B);
  return E(IMP(AND(SUBSET(R(Y),R(c)),SUBSET(A(ball,p,A(add,r,r)),U(comp,R(Y)))),
    AI(AND(IN(a,A(ball,L(p),L(r))),IN(b,L(R(Y)))),A(le,L(r),A(d,a,b)))));
}
static Symbol maximum_nonexpansive(DefinitionState *s) {
  Operations o=operations(s);Symbol max=require_real_max(s),sub=require_real_sub(s),abs=require_real_abs(s),le=require_real_le(s);
  return E(A(le,U(abs,A(sub,A(max,V0,R(Y)),A(max,V1,R(Y)))),U(abs,A(sub,V0,V1))));
}
static Symbol minimum_nonexpansive(DefinitionState *s) {
  Operations o=operations(s);Symbol min=require_real_min(s),sub=require_real_sub(s),abs=require_real_abs(s),le=require_real_le(s);
  return E(A(le,U(abs,A(sub,A(min,V0,R(Y)),A(min,V1,R(Y)))),U(abs,A(sub,V0,V1))));
}
static Symbol positive_radius_split(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),lt=require_real_less(s),le=require_real_le(s),add=require_real_add(s);
  return E(IMP(A(lt,ZERO,R(X)),EA(AND(U(real,B),A(lt,ZERO,B)),A(le,A(add,B,B),L(R(X))))));
}
static Symbol positive_radius_scale(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),lt=require_real_less(s),le=require_real_le(s),mul=require_real_mul(s);
  return E(IMP(AND(A(lt,ZERO,R(X)),A(lt,ZERO,R(Y))),EA(AND(U(real,B),A(lt,ZERO,B)),A(le,A(mul,L(R(X)),B),L(R(Y))))));
}
static Symbol absolute_product_upper(DefinitionState *s) {
  Symbol abs=require_real_abs(s),mul=require_real_mul(s),le=require_real_le(s);
  return E(A(le,U(abs,A(mul,R(X),R(Y))),A(mul,U(abs,R(X)),U(abs,R(Y)))));
}
static Symbol point_separated_ball(DefinitionState *s) {
  Operations o=operations(s);Symbol sep=require_plane_point_separated(s),real=require_real(s),lt=require_real_less(s),ball=require_plane_ball(s),disjoint=definition_symbol(s,"set.Disjoint");
  return E(IMP(R(sep),EA(AND(U(real,B),A(lt,ZERO,B)),A(disjoint,L(R(Y)),A(ball,L(R(X)),B)))));
}
static Symbol real_threshold_change(DefinitionState *s) {
  Operations o=operations(s);Symbol le=require_real_le(s),lt=require_real_less(s),xor=require_xor(s);
  return E(IMP(A(le,V0,V1),EQ(A(xor,A(le,R(Y),V0),A(le,R(Y),V1)),AND(A(lt,V0,R(Y)),A(le,R(Y),V1)))));
}
static Symbol real_threshold_gap(DefinitionState *s) {
  Operations o=operations(s);Symbol le=require_real_le(s),lt=require_real_less(s);
  return E(IMP(AND(A(le,V0,V1),NOT(AND(A(lt,V0,R(Y)),A(le,R(Y),V1)))),EQ(A(le,R(Y),V0),A(le,R(Y),V1))));
}
static Symbol plane_subset_complement_cover(DefinitionState *s) {
  Operations o=operations(s);Symbol complexes=require_complex_set(s),comp=require_plane_complement(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *cover=A(join,R(Y),U(comp,R(X)));
  return E(IMP(SUBSET(R(X),R(Y)),SUBSET(R(complexes),cover)));
}
static Symbol maximum_strict_upper_challenge(DefinitionState *s) {
  Operations o=operations(s);Symbol max=require_real_max(s),lt=require_real_less(s);
  return E(EQ(A(lt,A(max,R(o.p0),R(o.p1)),R(Y)),AND(A(lt,R(o.p0),R(Y)),A(lt,R(o.p1),R(Y)))));
}
static Symbol interval_strict_bounds(DefinitionState *s) {
  Operations o=operations(s);Symbol interval=require_real_interval(s),min=require_real_min(s),max=require_real_max(s),lt=require_real_less(s);
  const DefinitionExpr *p=P0(R(Y)),*l=P0(P1(R(Y))),*u=P1(P1(R(Y)));
  const DefinitionExpr *inside=IN(p,A(interval,A(min,R(o.p0),R(o.p1)),A(max,R(o.p0),R(o.p1))));
  return E(IMP(AND(inside,AND(AND(A(lt,l,R(o.p0)),A(lt,l,R(o.p1))),AND(A(lt,R(o.p0),u),A(lt,R(o.p1),u)))),AND(A(lt,l,p),A(lt,p,u))));
}
static Symbol interval_weak_bounds(DefinitionState *s) {
  Operations o=operations(s);Symbol interval=require_real_interval(s),min=require_real_min(s),max=require_real_max(s),lt=require_real_le(s);
  const DefinitionExpr *p=P0(R(Y)),*l=P0(P1(R(Y))),*u=P1(P1(R(Y)));
  const DefinitionExpr *inside=IN(p,A(interval,A(min,R(o.p0),R(o.p1)),A(max,R(o.p0),R(o.p1))));
  return E(IMP(AND(inside,AND(AND(A(lt,l,R(o.p0)),A(lt,l,R(o.p1))),AND(A(lt,R(o.p0),u),A(lt,R(o.p1),u)))),AND(A(lt,l,p),A(lt,p,u))));
}
static Symbol interval_distance_bound(DefinitionState *s) {
  Operations o=operations(s);Symbol interval=require_real_interval(s),min=require_real_min(s),max=require_real_max(s),lt=require_real_less(s),abs=require_real_abs(s),sub=require_real_sub(s);
  const DefinitionExpr *p=P0(R(Y)),*c=P0(P1(R(Y))),*r=P1(P1(R(Y)));
  const DefinitionExpr *inside=IN(p,A(interval,A(min,R(o.p0),R(o.p1)),A(max,R(o.p0),R(o.p1))));
  return E(IMP(AND(inside,AND(A(lt,U(abs,A(sub,R(o.p0),c)),r),A(lt,U(abs,A(sub,R(o.p1),c)),r))),A(lt,U(abs,A(sub,p,c)),r)));
}
static Symbol ball_coordinates(DefinitionState *s) {
  Operations o=operations(s);Symbol pair=require_complex_pair(s),ball=require_plane_ball(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),lt=require_real_less(s),abs=require_real_abs(s),sub=require_real_sub(s);
  const DefinitionExpr *c=P0(R(Y)),*r=P1(R(Y));
  return E(EQ(IN(A(pair,R(o.p0),R(o.p1)),A(ball,c,r)),AND(A(lt,U(abs,A(sub,R(o.p0),U(re,c))),r),A(lt,U(abs,A(sub,R(o.p1),U(im,c))),r))));
}
static Symbol ball_point_coordinates(DefinitionState *s) {
  Operations o=operations(s);Symbol ball=require_plane_ball(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),lt=require_real_less(s),abs=require_real_abs(s),sub=require_real_sub(s);
  const DefinitionExpr *c=P0(R(Y)),*r=P1(R(Y));
  return E(IMP(IN(R(X),A(ball,c,r)),AND(A(lt,U(abs,A(sub,U(re,R(X)),U(re,c))),r),A(lt,U(abs,A(sub,U(im,R(X)),U(im,c))),r))));
}
static Symbol ball_corner(DefinitionState *s) {
  Operations o=operations(s);Symbol ball=require_plane_ball(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),pair=require_complex_pair(s);
  const DefinitionExpr *set=A(ball,P0(R(Y)),P1(R(Y))),*p=R(o.p0),*q=R(o.p1);
  return E(IMP(AND(IN(p,set),IN(q,set)),IN(A(pair,U(re,q),U(im,p)),set)));
}
static Symbol ball_corner_edges(DefinitionState *s) {
  Operations o=operations(s);Symbol ball=require_plane_ball(s),aligned=require_axis_aligned(s),trace=require_axis_trace(s),pair=require_complex_pair(s),re=require_complex_real_part(s),im=require_complex_imag_part(s);
  const DefinitionExpr *a=R(o.p0),*b=R(o.p1),*c=A(pair,U(re,b),U(im,a)),*ambient=A(ball,P0(R(Y)),P1(R(Y)));
  return E(IMP(AND(IN(a,ambient),IN(b,ambient)),AND(IN(c,ambient),AND(A(aligned,a,c),AND(A(aligned,c,b),AND(SUBSET(A(trace,a,c),ambient),SUBSET(A(trace,c,b),ambient)))))));
}
static Symbol complex_coordinate_equality(DefinitionState *s) {
  Operations o=operations(s);Symbol complexes=require_complex_set(s),re=require_complex_real_part(s),im=require_complex_imag_part(s);
  return E(IMP(AND(AND(IN(R(X),R(complexes)),IN(R(Y),R(complexes))),AND(EQ(R(re),U(re,R(Y))),EQ(R(im),U(im,R(Y))))),EQ(R(X),R(Y))));
}
static Symbol interval_between_members(DefinitionState *s) {
  Operations o=operations(s);Symbol interval=require_real_interval(s);
  const DefinitionExpr *a=R(o.p0),*b=R(o.p1),*outer=A(interval,P0(R(Y)),P1(R(Y)));
  return E(IMP(AND(IN(a,outer),IN(b,outer)),SUBSET(A(interval,a,b),outer)));
}
static Symbol closure_contains(DefinitionState *s) {
  Operations o=operations(s);Symbol closure=require_plane_closure(s),complexes=require_complex_set(s);
  return E(IMP(SUBSET(R(X),R(complexes)),SUBSET(R(X),U(closure,R(X)))));
}
static Symbol closure_monotone(DefinitionState *s) {
  Operations o=operations(s);Symbol closure=require_plane_closure(s);
  return E(IMP(SUBSET(R(X),R(Y)),SUBSET(U(closure,R(X)),U(closure,R(Y)))));
}
static Symbol interval_interior_approximation(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),lt=require_real_less(s),le=require_real_le(s),abs=require_real_abs(s),sub=require_real_sub(s);
  const DefinitionExpr *a=R(o.p0),*b=R(o.p1),*p=P0(R(Y)),*r=P1(R(Y));
  return E(IMP(AND(A(lt,a,b),AND(AND(A(le,a,p),A(le,p,b)),A(lt,ZERO,r))),EX(AND(U(real,B),AND(AND(A(lt,L(a),B),A(lt,B,L(b))),A(lt,U(abs,A(sub,B,L(p))),L(r)))))));
}
static Symbol edge_interior_membership(DefinitionState *s) {
  Operations o=operations(s);Symbol interior=require_grid_edge_interior(s),axis=require_axis_trace(s),upair=definition_symbol(s,"set.Upair");
  return E(EQ(IN(R(Y),R(interior)),AND(IN(R(Y),A(axis,R(o.p0),R(o.p1))),NOT(IN(R(Y),A(upair,R(o.p0),R(o.p1)))))));
}
static Symbol disjoint_complement_subset(DefinitionState *s) {
  Operations o=operations(s);Symbol comp=require_plane_complement(s),complexes=require_complex_set(s),disjoint=definition_symbol(s,"set.Disjoint");
  return E(IMP(AND(SUBSET(R(X),R(complexes)),A(disjoint,R(X),R(Y))),SUBSET(R(X),U(comp,R(Y)))));
}
static Symbol interval_split(DefinitionState *s) {
  Operations o=operations(s);Symbol interval=require_real_interval(s),le=require_real_le(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *a=R(o.p0),*b=R(o.p1),*c=R(Y);
  return E(IMP(AND(A(le,a,b),A(le,b,c)),EQ(A(interval,a,c),A(join,A(interval,a,b),A(interval,b,c)))));
}

/* Named statements in the public catalogue. */
JORDAN_LAW("distance-symmetric","Sup distance is symmetric",distance_symmetric);
JORDAN_LAW("distance-zero","Zero distance is equality of normalized complexes",distance_zero);
JORDAN_LAW("distance-triangle","Sup distance satisfies the triangle inequality",distance_triangle);
JORDAN_LAW("distance-nonnegative","Sup distance is nonnegative",distance_nonnegative);
JORDAN_LAW("ball-open","Every open ball is open (including empty balls)",ball_open);
JORDAN_LAW("open-empty","The empty set is open",open_empty);
JORDAN_LAW("open-plane","The whole plane is open",open_plane);
JORDAN_LAW("open-union","The union of two open sets is open",open_union);
JORDAN_LAW("open-intersection","The intersection of two open sets is open",open_intersection);
JORDAN_LAW("open-bigunion","Any set-indexed union of open sets is open",open_bigunion);
JORDAN_LAW("open-relative","An open subset is relatively open",open_relative);
JORDAN_LAW("relative-open-ambient","Relatively open in an open set implies open",relative_open_ambient);
JORDAN_LAW("relative-open-self","A subset of the plane is open in itself",relative_open_self);
JORDAN_LAW("relative-open-empty","The empty set is relatively open",relative_open_empty);
JORDAN_LAW("relative-open-restrict","Relative openness restricts to any smaller ambient subset",relative_open_restrict);
JORDAN_LAW("relative-open-transitive","Relative openness is transitive",relative_open_transitive);
JORDAN_LAW("relative-open-union","A binary union of relatively open sets is relatively open",relative_open_union);
JORDAN_LAW("distance-real-axis","Complex distance on the real axis is absolute difference",distance_real_axis);
JORDAN_LAW("nonexpansive-real-axis","The real axis parametrization is nonexpansive",nonexpansive_real_axis);
JORDAN_LAW("interval-membership","Membership in a closed real interval",interval_membership);
JORDAN_LAW("interval-endpoints","Ordered endpoints belong to their closed interval",interval_endpoints);
JORDAN_LAW("interval-nonempty","A closed interval is nonempty exactly when its endpoints are ordered",interval_nonempty);
JORDAN_LAW("interval-supremum","The supremum of a nonempty interval subset remains in the interval",interval_supremum);
JORDAN_LAW("interval-singleton","A degenerate closed interval is the singleton normalized endpoint",interval_singleton);
JORDAN_LAW("open-envelope","The canonical ambient representative is open",open_envelope);
JORDAN_LAW("relative-open-envelope","An open envelope has the original relative-open trace",relative_open_envelope);
JORDAN_LAW("distance-positive","Distinct normalized points have positive distance",distance_positive);
JORDAN_LAW("balls-disjoint","Balls whose radii sum to at most the center distance are disjoint",balls_disjoint);
JORDAN_LAW("point-separated-empty","Every complex point has a neighborhood avoiding the empty set",point_separated_empty);
JORDAN_LAW("point-separated-subset","An open neighborhood avoiding a set avoids all its subsets",point_separated_subset);
JORDAN_LAW("point-separated-union","Two sets avoidable near a point have an avoidable union",point_separated_union);
JORDAN_LAW("point-separated-finite","A finite family of sets avoidable near a point has an avoidable union",point_separated_finite);
JORDAN_LAW("nonexpansive-horizontal","Horizontal coordinate curves preserve distance",nonexpansive_horizontal);
JORDAN_LAW("nonexpansive-vertical","Vertical coordinate curves preserve distance",nonexpansive_vertical);
JORDAN_LAW("relative-open-local","Relative openness iff every point has a relative ball neighborhood",relative_open_local);
JORDAN_LAW("relative-open-radius","Relative openness supplies a positive relative ball neighborhood",relative_open_radius);
JORDAN_LAW("absolute-strict-upper","Strict absolute-value bounds are two strict coordinate bounds",absolute_strict_upper);
JORDAN_LAW("ball-real-axis","A real-axis ball is characterized by absolute difference",ball_real_axis);
JORDAN_LAW("real-left-ball","One-sided proximity below a real center implies ball membership",real_left_ball);
JORDAN_LAW("real-right-ball","One-sided proximity above a real center implies ball membership",real_right_ball);
JORDAN_LAW("real-right-neighbor","A larger nearby real exists before any strictly larger bound",real_right_neighbor);
JORDAN_LAW("positive-radius-split","A positive tolerance admits a positive radius whose double is no larger",positive_radius_split);
JORDAN_LAW("uniform-nonexpansive","Nonexpansive maps are uniformly continuous on every real subset",uniform_nonexpansive);
JORDAN_LAW("closed-point-ball","A point outside a closed set has an avoiding doubled ball",closed_point_ball);
JORDAN_LAW("ball-complement-gap","An avoiding doubled ball gives a metric gap from its smaller ball",ball_complement_gap);
JORDAN_LAW("maximum-nonexpansive","Taking a maximum with a fixed real does not increase distance",maximum_nonexpansive);
JORDAN_LAW("minimum-nonexpansive","Taking a minimum with a fixed real does not increase distance",minimum_nonexpansive);
JORDAN_LAW("positive-radius-scale","Positive tolerances admit a positive radius after scaling",positive_radius_scale);
JORDAN_LAW("absolute-product-upper","Absolute value of a product is bounded by the product of absolute values",absolute_product_upper);
JORDAN_LAW("plane-subset-complement-cover","A set containing another, together with the latter plane complement, covers the plane",plane_subset_complement_cover);
JORDAN_LAW("point-separated-ball","Point separation supplies a positive-radius avoiding ball",point_separated_ball);
JORDAN_LAW("real-threshold-change","A threshold changes across an increasing move exactly in its half-open gap",real_threshold_change);
JORDAN_LAW("real-threshold-gap","A threshold outside a half-open height gap has unchanged indicator",real_threshold_gap);
JORDAN_LAW("complex-coordinate-equality","Complex points with equal coordinates are equal",complex_coordinate_equality);
JORDAN_LAW("interval-between-members","An interval between two members stays in the containing interval",interval_between_members);
JORDAN_LAW("closure-contains","Every plane set lies in its metric closure",closure_contains);
JORDAN_LAW("closure-monotone","Metric closure is monotone",closure_monotone);
JORDAN_LAW("interval-interior-approximation","Every closed-interval point can be approximated by an interior real point",interval_interior_approximation);
JORDAN_LAW("edge-interior-membership","Edge interior membership removes both endpoints from the axis trace",edge_interior_membership);
JORDAN_LAW("disjoint-complement-subset","A plane set disjoint from another set lies in its plane complement",disjoint_complement_subset);
JORDAN_LAW("interval-split","Splitting a real interval at an intermediate point preserves its union",interval_split);
JORDAN_LAW("ball-corner-edges","Coordinate corner and its two segments lie in a ball",ball_corner_edges);
JORDAN_LAW("ball-point-coordinates","ball point coordinates",ball_point_coordinates);
JORDAN_LAW("ball-corner","ball corner",ball_corner);
JORDAN_LAW("maximum-strict-upper","maximum strict upper",maximum_strict_upper_challenge);
JORDAN_LAW("interval-strict-bounds","interval strict bounds",interval_strict_bounds);
JORDAN_LAW("interval-distance-bound","interval distance bound",interval_distance_bound);
JORDAN_LAW("ball-coordinates","ball coordinates",ball_coordinates);

static Symbol interval_contained(DefinitionState *s) {
  Operations o=operations(s);Symbol interval=require_real_interval(s),le=require_real_le(s);
  return E(IMP(AND(A(le,V0,P0(R(Y))),A(le,P1(R(Y)),V1)),SUBSET(A(interval,P0(R(Y)),P1(R(Y))),A(interval,V0,V1))));
}
static Symbol separated_intervals_disjoint(DefinitionState *s) {
  Operations o=operations(s);Symbol interval=require_real_interval(s),lt=require_real_less(s),disjoint=definition_symbol(s,"set.Disjoint");
  return E(IMP(A(lt,V1,P0(R(Y))),A(disjoint,A(interval,V0,V1),A(interval,P0(R(Y)),P1(R(Y))))));
}

JORDAN_LAW("interval-contained","Nested endpoint bounds give containment of closed real intervals",interval_contained);
JORDAN_LAW("separated-intervals-disjoint","A strict gap separates two closed real intervals",separated_intervals_disjoint);

JORDAN_LAW("interval-weak-bounds","Weak bounds on both endpoints bound their entire interval",interval_weak_bounds);
static Symbol interval_diameter(DefinitionState *s) {
  Operations o=operations(s);Symbol interval=require_real_interval(s),abs=require_real_abs(s),sub=require_real_sub(s),le=require_real_le(s);
  const DefinitionExpr *p=P0(R(Y)),*q=P1(R(Y)),*range=A(interval,V0,V1);
  return E(IMP(AND(IN(p,range),IN(q,range)),A(le,U(abs,A(sub,p,q)),A(sub,V1,V0))));
}
JORDAN_LAW("interval-diameter","Two points in a closed interval differ by at most its length",interval_diameter);
