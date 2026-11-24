#include "internal.h"
#include "metric-family.h"

static Symbol metric_separation_radius(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),lt=require_real_less(s),le=require_real_le(s),distance=require_plane_distance(s);
  const DefinitionExpr *u=P0(B),*v=P1(B);
  const DefinitionExpr *bound=AI(AND(IN(u,L(L(R(X)))),IN(v,L(L(R(Y))))),A(le,L(B),A(distance,u,v)));
  return E(CHOOSE(AND(AND(U(real,B),A(lt,ZERO,B)),bound)));
}
GET(require_metric_separation_radius,"metricSeparationRadiusC",2,metric_separation_radius)
static Symbol metric_separation_radius_bound(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),lt=require_real_less(s),le=require_real_le(s),distance=require_plane_distance(s),sep=require_plane_metric_separated(s),radius=require_metric_separation_radius(s);
  const DefinitionExpr *r=R(radius),*u=P0(B),*v=P1(B);
  const DefinitionExpr *bound=AI(AND(IN(u,L(R(X))),IN(v,L(R(Y)))),A(le,L(r),A(distance,u,v)));
  return E(IMP(R(sep),AND(AND(U(real,r),A(lt,ZERO,r)),bound)));
}
JORDAN_LAW("metric-separation-radius","Metric separation supplies a selected positive radius with its universal distance bound",metric_separation_radius_bound);
/* X is a finite family of ordered pairs of sets; no enumeration or common
 * domain is required. Quantify the family record and point pair together. */
static Symbol finite_metric_separation(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),sep=require_plane_metric_separated(s),real=require_real(s),lt=require_real_less(s),le=require_real_le(s),distance=require_plane_distance(s);
  const DefinitionExpr *each=AI(IN(B,L(R(X))),A(sep,P0(B),P1(B)));
  const DefinitionExpr *pair=P0(B),*u=P0(P1(B)),*v=P1(P1(B));
  const DefinitionExpr *bound=AI(AND(IN(pair,L(L(R(X)))),AND(IN(u,P0(pair)),IN(v,P1(pair)))),A(le,L(B),A(distance,u,v)));
  return E(IMP(AND(U(finite,R(X)),each),EA(AND(U(real,B),A(lt,ZERO,B)),bound)));
}
JORDAN_LAW("finite-metric-separation","A finite family of separated set pairs admits one positive separation radius, including the empty family",finite_metric_separation);
static Symbol closed_square(DefinitionState *s) {
  Operations o=operations(s);Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),add=require_real_add(s),sub=require_real_sub(s),closed=require_closed_rectangle(s);
  const DefinitionExpr *r=U(re,R(X)),*i=U(im,R(X));
  return E(A(closed,PAIR(A(sub,r,R(Y)),A(add,r,R(Y))),PAIR(A(sub,i,R(Y)),A(add,i,R(Y)))));
}
GET(require_closed_square,"closedSquareC",2,closed_square)
static Symbol ball_square_sandwich(DefinitionState *s) {
  Operations o=operations(s);Symbol ball=require_plane_ball(s),square=require_closed_square(s),add=require_real_add(s),lt=require_real_less(s);
  return E(IMP(A(lt,ZERO,R(Y)),AND(SUBSET(R(ball),R(square)),SUBSET(R(square),A(ball,R(X),A(add,R(Y),R(Y)))))));
}
JORDAN_LAW("ball-square-sandwich","A positive-radius ball lies in its closed coordinate square, which lies in the doubled ball",ball_square_sandwich);
static Symbol ball_enclosed_exterior(DefinitionState *s) {
  Operations o=operations(s);Symbol ball=require_plane_ball(s),add=require_real_add(s),lt=require_real_less(s),comp=require_plane_complement(s),bounded=require_plane_bounded(s),component=require_path_component(s);
  const DefinitionExpr *r=P0(R(Y)),*p=P1(R(Y)),*outside=U(comp,V0);
  return E(IMP(AND(A(lt,ZERO,r),AND(SUBSET(V0,A(ball,V1,r)),AND(IN(p,R(require_complex_set(s))),NOT(IN(p,A(ball,V1,A(add,r,r))))))),AND(IN(p,outside),NOT(U(bounded,A(component,p,outside))))));
}
JORDAN_LAW("ball-enclosed-exterior","A point outside a doubled ball is in the unbounded exterior of every obstacle inside the original positive ball",ball_enclosed_exterior);
static Symbol metric_near(DefinitionState *s) {
  Operations o=operations(s);Symbol d=require_plane_distance(s),le=require_real_le(s);
  return E(AI(IN(B,L(R(X))),EA(IN(B,L(L(P0(R(Y))))),A(le,A(d,L(B),B),L(L(P1(R(Y))))))));
}
GET(require_metric_near,"metricNearC",2,metric_near)
static Symbol metric_near_ball(DefinitionState *s) {
  Operations o=operations(s);Symbol near=require_metric_near(s),ball=require_plane_ball(s),add=require_real_add(s);
  const DefinitionExpr *r=P0(R(Y)),*c=P0(P1(R(Y))),*eps=P1(P1(R(Y)));
  return E(IMP(AND(SUBSET(V0,R(require_complex_set(s))),AND(A(near,V0,PAIR(V1,r)),SUBSET(V1,A(ball,c,eps)))),SUBSET(V0,A(ball,c,A(add,eps,r)))));
}
JORDAN_LAW("metric-near-ball","A set within radius r of a set in an epsilon ball lies in the epsilon-plus-r ball",metric_near_ball);
static Symbol metric_near_disjoint(DefinitionState *s) {
  Operations o=operations(s);Symbol near=require_metric_near(s),d=require_plane_distance(s),le=require_real_le(s),lt=require_real_less(s),add=require_real_add(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *sources=P0(R(Y)),*r=P0(P1(R(Y))),*eta=P1(P1(R(Y))),*a=P0(B),*b=P1(B);
  const DefinitionExpr *separated=AI(AND(IN(a,L(P0(sources))),IN(b,L(P1(sources)))),A(le,L(eta),A(d,a,b)));
  return E(IMP(AND(A(near,V0,PAIR(P0(sources),r)),AND(A(near,V1,PAIR(P1(sources),r)),AND(A(lt,A(add,r,r),eta),separated))),A(disjoint,V0,V1)));
}
JORDAN_LAW("metric-near-disjoint","Neighborhoods of separated sets are disjoint when their two radii sum below the separation",metric_near_disjoint);
