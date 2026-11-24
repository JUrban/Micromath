#include "internal.h"

static Symbol compact_empty(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s);return E(U(compact,ZERO));
}
static Symbol compact_singleton(DefinitionState *s) {
  Symbol compact=require_plane_compact(s),to=require_to_cpx(s),singleton=definition_symbol(s,"set.Singleton");
  return E(U(compact,U(singleton,U(to,R(X)))));
}
static Symbol finite_subcover_restrict(DefinitionState *s) {
  Operations o=operations(s);Symbol subcover=require_plane_finite_subcover(s);
  return E(IMP(AND(A(subcover,V0,R(Y)),SUBSET(V1,V0)),A(subcover,V1,R(Y))));
}
static Symbol finite_subcover_union(DefinitionState *s) {
  Operations o=operations(s);Symbol subcover=require_plane_finite_subcover(s),join=definition_symbol(s,"set.Union2");
  return E(IMP(AND(A(subcover,V0,R(Y)),A(subcover,V1,R(Y))),A(subcover,A(join,V0,V1),R(Y))));
}
static Symbol compact_union(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s),join=definition_symbol(s,"set.Union2");
  return E(IMP(AND(U(compact,R(X)),U(compact,R(Y))),U(compact,A(join,R(X),R(Y)))));
}
static Symbol finite_subcover_member(DefinitionState *s) {
  Operations o=operations(s);Symbol subcover=require_plane_finite_subcover(s);
  return E(IMP(IN(R(X),R(Y)),A(subcover,R(X),R(Y))));
}
static Symbol finite_subcover_adjoin(DefinitionState *s) {
  Operations o=operations(s);Symbol subcover=require_plane_finite_subcover(s),join=definition_symbol(s,"set.Union2");
  return E(IMP(AND(A(subcover,V0,R(Y)),IN(V1,R(Y))),A(subcover,A(join,V0,V1),R(Y))));
}
static Symbol interval_compact(DefinitionState *s) {
  Symbol compact=require_plane_compact(s),interval=require_real_interval(s);
  return E(U(compact,A(interval,R(X),R(Y))));
}
/* An indexed cover keeps the original indices after selecting a finite
 * subcover; the binder Y is rebased across the existential set variable. */
static Symbol finite_subcover_indexed(DefinitionState *s) {
  Operations o=operations(s);Symbol subcover=require_plane_finite_subcover(s),finite=require_finite(s);
  Symbol image=definition_symbol(s,"set.Image"),bigunion=definition_symbol(s,"set.Bigunion");
  Symbol comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s);
  const DefinitionExpr *body=A(comp,R(Y),U(keep,R(tail)));
  return E(IMP(A(subcover,V0,A(image,V1,R(Y))),
    EA(U(finite,B),AND(SUBSET(B,L(V1)),SUBSET(L(V0),U(bigunion,A(image,B,body)))))));
}
static Symbol compact_relative_cover(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s),relative=require_plane_open_in(s),subcover=require_plane_finite_subcover(s);
  Symbol bigunion=definition_symbol(s,"set.Bigunion");
  return E(IMP(AND(U(compact,R(X)),AND(SUBSET(R(X),U(bigunion,R(Y))),AI(IN(B,L(R(Y))),A(relative,B,L(R(X)))))),A(subcover,R(X),R(Y))));
}
static Symbol plane_hausdorff(DefinitionState *s) {
  Operations o=operations(s);Symbol c=require_complex_set(s),open=require_plane_open(s),disjoint=definition_symbol(s,"set.Disjoint");
  return E(IMP(AND(AND(IN(R(X),R(c)),IN(R(Y),R(c))),NOT(EQ(R(X),R(Y)))),
    EX(AND(AND(U(open,P0(B)),U(open,P1(B))),AND(AND(IN(L(R(X)),P0(B)),IN(L(R(Y)),P1(B))),A(disjoint,P0(B),P1(B)))))));
}
static Symbol compact_point_separation(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s),sep=require_plane_point_separated(s),c=require_complex_set(s);
  return E(IMP(AND(U(compact,R(Y)),AND(IN(R(X),R(c)),NOT(IN(R(X),R(Y))))),A(sep,R(X),R(Y))));
}
static Symbol compact_closed(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s),closed=require_plane_closed(s);
  return E(IMP(U(compact,R(X)),U(closed,R(X))));
}
static Symbol continuous_image_compact(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s),continuous=require_real_complex_continuous(s),image=require_curve_image_on(s),reals=require_real_set(s);
  return E(IMP(AND(U(continuous,R(X)),AND(SUBSET(R(Y),R(reals)),U(compact,R(Y)))),U(compact,A(image,R(X),R(Y)))));
}
static Symbol compact_ball_cover_radius(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s),ball=require_plane_ball(s),finite=require_finite(s);
  Symbol real=require_real(s),lt=require_real_less(s),le=require_real_le(s),image=definition_symbol(s,"set.Image"),big=definition_symbol(s,"set.Bigunion");
  const DefinitionExpr *balls=A(ball,P0(B),P1(B));
  const DefinitionExpr *cover=SUBSET(R(X),U(big,A(image,R(Y),balls)));
  const DefinitionExpr *positive=AI(IN(B,L(R(Y))),AND(U(real,P1(B)),A(lt,ZERO,P1(B))));
  const DefinitionExpr *delta=P0(B),*indices=P1(B);
  const DefinitionExpr *selected=AND(U(finite,indices),AND(SUBSET(indices,L(R(Y))),SUBSET(L(R(X)),U(big,A(image,indices,balls)))));
  const DefinitionExpr *lower=AI(IN(B,L(indices)),A(le,L(delta),P1(B)));
  return E(IMP(AND(U(compact,R(X)),AND(cover,positive)),EX(AND(AND(U(real,delta),A(lt,ZERO,delta)),AND(selected,lower)))));
}
static Symbol compact_closed_separation(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s),closed=require_plane_closed(s),separated=require_plane_metric_separated(s),disjoint=definition_symbol(s,"set.Disjoint");
  return E(IMP(AND(U(compact,R(X)),AND(U(closed,R(Y)),A(disjoint,R(X),R(Y)))),A(separated,R(X),R(Y))));
}
static Symbol compact_metric_separation(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s),separated=require_plane_metric_separated(s),disjoint=definition_symbol(s,"set.Disjoint");
  return E(IMP(AND(U(compact,R(X)),AND(U(compact,R(Y)),A(disjoint,R(X),R(Y)))),A(separated,R(X),R(Y))));
}
static Symbol compact_remove_open(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s),open=require_plane_open(s),select=require_select(s);
  return E(IMP(AND(U(compact,R(X)),U(open,R(Y))),U(compact,SELECT(R(X),NOT(IN(B,L(R(Y))))))));
}
static Symbol compact_relative_complement(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s),relative=require_plane_open_in(s),select=require_select(s);
  return E(IMP(AND(U(compact,R(X)),A(relative,R(Y),R(X))),U(compact,SELECT(R(X),NOT(IN(B,L(R(Y))))))));
}
static Symbol compact_curve_inverse(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),compact=require_plane_compact(s),reals=require_real_set(s);
  Symbol injective=require_graph_injective_on(s),inverse=require_inverse_continuous_curve(s);
  return E(IMP(AND(U(continuous,R(X)),AND(SUBSET(R(Y),R(reals)),AND(U(compact,R(Y)),A(injective,R(X),R(Y))))),A(inverse,R(X),R(Y))));
}
static Symbol compact_uniform(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),compact=require_plane_compact(s);
  Symbol reals=require_real_set(s),uniform=require_real_complex_uniform(s);
  return E(IMP(AND(U(continuous,R(X)),AND(SUBSET(R(Y),R(reals)),U(compact,R(Y)))),A(uniform,R(X),R(Y))));
}
static Symbol finite_positive_lower_bound(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),real=require_real(s),lt=require_real_less(s),le=require_real_le(s);
  const DefinitionExpr *positive=AI(IN(B,L(R(X))),AND(U(real,B),A(lt,ZERO,B)));
  const DefinitionExpr *bound=EA(AND(U(real,B),A(lt,ZERO,B)),AI(IN(B,L(L(R(X)))),A(le,L(B),B)));
  return E(IMP(AND(U(finite,R(X)),positive),bound));
}
static Symbol continuous_curve_compact(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),compact=require_plane_compact(s),image=require_curve_image(s);
  return E(IMP(U(continuous,R(X)),U(compact,U(image,R(X)))));
}
static Symbol real_least_singleton(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),least=require_real_least(s),single=definition_symbol(s,"set.Singleton");
  return E(IMP(U(real,R(X)),A(least,R(X),U(single,R(X)))));
}
static Symbol real_least_unique(DefinitionState *s) {
  Operations o=operations(s);Symbol least=require_real_least(s);
  return E(IMP(AND(A(least,R(o.p0),R(Y)),A(least,R(o.p1),R(Y))),EQ(R(o.p0),R(o.p1))));
}
static Symbol real_least_insert(DefinitionState *s) {
  Operations o=operations(s);Symbol least=require_real_least(s),real=require_real(s),min=require_real_min(s),join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
  return E(IMP(AND(A(least,R(o.p0),R(Y)),U(real,R(o.p1))),A(least,A(min,R(o.p0),R(o.p1)),A(join,R(Y),U(single,R(o.p1))))));
}
static Symbol finite_real_minimum_exists(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),least=require_real_least(s),reals=require_real_set(s);
  return E(IMP(AND(U(finite,R(X)),AND(SUBSET(R(X),R(reals)),NOT(EQ(R(X),ZERO)))),EX(A(least,B,L(R(X))))));
}
static Symbol real_minimum_choice(DefinitionState *s) {
  Operations o=operations(s);Symbol least=require_real_least(s),minimum=require_real_set_minimum(s);
  return E(IMP(EX(A(least,B,L(R(X)))),A(least,U(minimum,R(X)),R(X))));
}
static Symbol finite_real_minimum(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),least=require_real_least(s),minimum=require_real_set_minimum(s),reals=require_real_set(s);
  return E(IMP(AND(U(finite,R(X)),AND(SUBSET(R(X),R(reals)),NOT(EQ(R(X),ZERO)))),A(least,U(minimum,R(X)),R(X))));
}

static Symbol finite_upper_coordinates(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),upper=require_upper_coordinates(s);
  return E(IMP(U(finite,R(Y)),U(finite,A(upper,R(X),R(Y)))));
}

/* Named statements in the public catalogue. */
JORDAN_LAW("compact-empty","The empty set is compact",compact_empty);
JORDAN_LAW("compact-singleton","A singleton complex set is compact",compact_singleton);
JORDAN_LAW("finite-subcover-restrict","A finite subcover also covers any smaller subset",finite_subcover_restrict);
JORDAN_LAW("finite-subcover-union","Two finite subcovers combine to cover the union",finite_subcover_union);
JORDAN_LAW("compact-union","A binary union of compact sets is compact",compact_union);
JORDAN_LAW("finite-subcover-member","One cover member supplies a finite subcover of itself",finite_subcover_member);
JORDAN_LAW("finite-subcover-adjoin","Adjoin one cover member to an existing finite subcover",finite_subcover_adjoin);
JORDAN_LAW("interval-compact","Closed real intervals are compact",interval_compact);
JORDAN_BINDER_LAW("finite-subcover-indexed","A finite subcover of an image family has finite original indices",2,2,finite_subcover_indexed);
JORDAN_LAW("compact-relative-cover","A relative-open cover of a compact set has a finite subcover",compact_relative_cover);
JORDAN_LAW("plane-hausdorff","Distinct complex points have disjoint open neighborhoods",plane_hausdorff);
JORDAN_LAW("compact-point-separation","A point outside a compact set has a neighborhood avoiding it",compact_point_separation);
JORDAN_LAW("compact-closed","Compact plane subsets are closed",compact_closed);
JORDAN_LAW("continuous-image-compact","Continuous curves preserve compactness of real subsets",continuous_image_compact);
JORDAN_LAW("finite-positive-lower-bound","A finite set of positive reals has a common positive real lower bound",finite_positive_lower_bound);
JORDAN_LAW("compact-ball-cover-radius","A positive-radius ball cover of a compact set has a finite subcover with a common positive radius bound",compact_ball_cover_radius);
JORDAN_LAW("compact-closed-separation","Disjoint compact and closed plane sets have positive metric separation",compact_closed_separation);
JORDAN_LAW("compact-metric-separation","Disjoint compact plane sets have positive metric separation",compact_metric_separation);
JORDAN_LAW("compact-remove-open","Removing an ambient open set from a compact set preserves compactness",compact_remove_open);
JORDAN_LAW("compact-relative-complement","The complement of a relatively open subset in a compact set is compact",compact_relative_complement);
JORDAN_LAW("compact-curve-inverse","A continuous curve injective on a compact real subset has continuous inverse on its image",compact_curve_inverse);
JORDAN_LAW("compact-uniform","Continuous curves are uniformly continuous on compact real subsets",compact_uniform);
JORDAN_LAW("continuous-curve-compact","continuous curve compact",continuous_curve_compact);
JORDAN_LAW("finite-upper-coordinates","Upper-coordinate tails of finite sets are finite",finite_upper_coordinates);
JORDAN_LAW("real-least-singleton","A real point is the least element of its singleton",real_least_singleton);
JORDAN_LAW("real-least-unique","Least real elements are unique",real_least_unique);
JORDAN_LAW("real-least-insert","Adjoining a real replaces the least element by their minimum",real_least_insert);
JORDAN_LAW("finite-real-minimum-exists","A nonempty finite real set has a least element",finite_real_minimum_exists);
JORDAN_LAW("real-minimum-choice","The chosen least real element satisfies its predicate when one exists",real_minimum_choice);
JORDAN_LAW("finite-real-minimum","The chosen minimum of a nonempty finite real set is attained",finite_real_minimum);

static Symbol compact_finite_union(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s),finite=require_finite(s),big=definition_symbol(s,"set.Bigunion");
  return E(IMP(AND(U(finite,R(X)),AI(IN(B,L(R(X))),U(compact,B))),U(compact,U(big,R(X)))));
}
JORDAN_LAW("compact-finite-union","A finite union of compact plane sets is compact",compact_finite_union);
