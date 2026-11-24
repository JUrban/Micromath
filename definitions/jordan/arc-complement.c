#include "internal.h"
#include "arc-complement.h"

static Symbol arc_compact(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),compact=require_plane_compact(s),image=require_curve_image(s);
  return E(IMP(U(arc,R(X)),U(compact,U(image,R(X)))));
}
static Symbol arc_uniform(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),uniform=require_real_complex_uniform(s),unit=require_real_unit_interval(s);
  return E(IMP(U(arc,R(X)),A(uniform,R(X),R(unit))));
}
static Symbol arc_inverse_continuous(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),inverse=require_inverse_continuous_curve(s),unit=require_real_unit_interval(s);
  return E(IMP(U(arc,R(X)),A(inverse,R(X),R(unit))));
}
/* The obstacle can be {p,q}; keeping it set-valued also supports later finite
 * graph approximation. No separation claim is made for noncompact obstacles. */
static Symbol arc_compact_avoidance(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),compact=require_plane_compact(s),image=require_curve_image(s),comp=require_plane_complement(s),sep=require_plane_metric_separated(s);
  const DefinitionExpr *trace=U(image,R(X));
  return E(IMP(AND(U(arc,R(X)),AND(U(compact,R(Y)),SUBSET(R(Y),U(comp,trace)))),A(sep,trace,R(Y))));
}
/* X=(f,S), Y=(A,B). This is a set-theoretic property of injective graph
 * evaluation; continuity is deliberately absent. */
static Symbol injective_curve_disjoint_images(DefinitionState *s) {
  Operations o=operations(s);Symbol injective=require_graph_injective_on(s),image=require_curve_image_on(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y));
  const DefinitionExpr *given=AND(A(injective,V0,V1),AND(AND(SUBSET(a,V1),SUBSET(b,V1)),A(disjoint,a,b)));
  return E(IMP(given,A(disjoint,A(image,V0,a),A(image,V0,b))));
}
static Symbol arc_compact_subsets_separated(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),compact=require_plane_compact(s),image=require_curve_image_on(s),sep=require_plane_metric_separated(s),unit=require_real_unit_interval(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y));
  const DefinitionExpr *given=AND(U(arc,R(X)),AND(AND(U(compact,a),U(compact,b)),AND(AND(SUBSET(a,R(unit)),SUBSET(b,R(unit))),A(disjoint,a,b))));
  return E(IMP(given,A(sep,A(image,R(X),a),A(image,R(X),b))));
}
/* Final targets have the original arc hypothesis only. In particular, an
 * enclosure or a finite-chain non-trapping claim is not an extra premise. */
static Symbol arc_complement_path_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),image=require_curve_image(s),comp=require_plane_complement(s),joined=require_path_joined(s);
  const DefinitionExpr *outside=U(comp,U(image,R(X)));
  return E(IMP(AND(U(arc,R(X)),AND(IN(P0(R(Y)),outside),IN(P1(R(Y)),outside))),A(joined,R(Y),outside)));
}
static Symbol arc_complement_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),image=require_curve_image(s),comp=require_plane_complement(s),connected=require_plane_connected(s);
  return E(IMP(U(arc,R(X)),U(connected,U(comp,U(image,R(X))))));
}
JORDAN_LAW("arc-compact","A simple compact arc has compact image",arc_compact);
JORDAN_LAW("arc-uniform","An arc parametrization is uniformly continuous on the unit interval",arc_uniform);
JORDAN_LAW("arc-inverse-continuous","An arc has continuous inverse on its image",arc_inverse_continuous);
JORDAN_LAW("arc-compact-avoidance","A compact obstacle outside an arc has a positive common distance from it",arc_compact_avoidance);
JORDAN_LAW("injective-curve-disjoint-images","An injective graph maps disjoint subsets of its injection domain to disjoint images",injective_curve_disjoint_images);
JORDAN_LAW("arc-compact-subsets-separated","Disjoint compact parameter subsets of an arc have positively separated images",arc_compact_subsets_separated);
JORDAN_LAW("arc-complement-path-joined","Every pair of points outside a simple arc can be joined while avoiding it",arc_complement_path_joined);
JORDAN_LAW("arc-complement-connected","A simple arc does not disconnect the plane",arc_complement_connected);

/* This witness predicate records the whole consumer contract. It is only a
 * definition, and existence is a separate (currently unavailable) theorem. */
static Symbol grid_encloses_away(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),comp=require_plane_complement(s),two=require_two_plane_components(s),bounded=require_plane_bounded(s);
  const DefinitionExpr *w=P0(R(Y)),*grid=P0(P1(R(Y))),*regions=P1(P1(R(Y))),*inside=P0(regions),*outside=P1(regions),*points=V1;
  return E(AND(A(polygon,w,grid),AND(A(two,U(comp,U(trace,w)),regions),AND(AND(U(bounded,inside),NOT(U(bounded,outside))),AND(SUBSET(V0,inside),AND(IN(P0(points),outside),IN(P1(points),outside)))))));
}
GET(require_grid_encloses_away,"gridEnclosesAwayC",2,grid_encloses_away)
static Symbol arc_grid_enclosure(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),image=require_curve_image(s),comp=require_plane_complement(s),encloses=require_grid_encloses_away(s);
  const DefinitionExpr *trace=U(image,R(X)),*outside=U(comp,trace),*given=AND(U(arc,R(X)),AND(IN(P0(R(Y)),outside),IN(P1(R(Y)),outside)));
  return E(IMP(given,EX(A(encloses,PAIR(L(trace),L(R(Y))),B))));
}
static Symbol grid_enclosure_avoiding_path(DefinitionState *s) {
  Operations o=operations(s);Symbol encloses=require_grid_encloses_away(s),joined=require_path_joined(s),comp=require_plane_complement(s);
  return E(IMP(R(encloses),A(joined,V1,U(comp,V0))));
}
JORDAN_LAW("arc-grid-enclosure","An arc can be enclosed by a grid polygon with two specified outside points in its exterior",arc_grid_enclosure);
JORDAN_LAW("grid-enclosure-avoiding-path","The exterior of a supplied grid enclosure joins the specified points without meeting the enclosed set",grid_enclosure_avoiding_path);

/* Conditional integration test: the existence of enclosures stays in the
 * antecedent. Unlike arc-complement-connected this is not nonseparation. */
static Symbol enclosures_complement_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol comp=require_plane_complement(s),connected=require_plane_connected(s),en=require_grid_encloses_away(s);
  const DefinitionExpr *outside=U(comp,R(X));
  const DefinitionExpr *witness=EX(A(en,PAIR(L(L(R(X))),L(B)),B));
  const DefinitionExpr *every=AI(AND(IN(P0(B),L(outside)),IN(P1(B),L(outside))),witness);
  return E(IMP(every,U(connected,outside)));
}
JORDAN_LAW("enclosures-complement-connected","If every pair of complement points admits a grid enclosure avoiding it, the complement is connected",enclosures_complement_connected);

static Symbol arc_separated_subintervals(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),unit=require_real_unit_interval(s),lt=require_real_less(s),interval=require_real_interval(s),on=require_curve_image_on(s),sep=require_plane_metric_separated(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y));
  const DefinitionExpr *given=AND(U(arc,R(X)),AND(AND(IN(a,R(unit)),IN(b,R(unit))),A(lt,a,b)));
  return E(IMP(given,A(sep,A(on,R(X),A(interval,ZERO,a)),A(on,R(X),A(interval,b,ONE)))));
}
static Symbol arc_two_point_clearance(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),image=require_curve_image(s),comp=require_plane_complement(s),sep=require_plane_metric_separated(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *trace=U(image,R(X)),*outside=U(comp,trace),*a=P0(R(Y)),*b=P1(R(Y));
  return E(IMP(AND(U(arc,R(X)),AND(IN(a,outside),IN(b,outside))),A(sep,trace,A(upair,a,b))));
}
JORDAN_LAW("arc-separated-subintervals","A positive parameter gap separates the images of the initial and terminal closed subarcs",arc_separated_subintervals);
JORDAN_LAW("arc-two-point-clearance","Two points outside a simple arc share a positive clearance from its entire image",arc_two_point_clearance);

/* Access a prescribed point of an arc, including either endpoint. The access
 * arc meets the original image at exactly that point, not merely at some
 * unspecified first contact. X=f; Y=(parameter, outside point). */
static Symbol arc_point_accessible(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),image=require_curve_image(s),apply=require_graph_apply(s),unit=require_real_unit_interval(s),comp=require_plane_complement(s),meet=require_intersection(s),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *t=P0(R(Y)),*p=P1(R(Y)),*a=A(apply,R(X),t),*trace=U(image,R(X));
  const DefinitionExpr *given=AND(U(arc,R(X)),AND(IN(t,R(unit)),IN(p,U(comp,trace))));
  const DefinitionExpr *ends=AND(EQ(A(apply,B,ZERO),L(p)),EQ(A(apply,B,ONE),L(a)));
  return E(IMP(given,EX(AND(U(arc,B),AND(ends,EQ(A(meet,U(image,B),L(trace)),U(single,L(a))))))));
}
JORDAN_LAW("arc-point-accessible","Any prescribed point of a simple arc can be reached from its complement by an arc meeting it only there",arc_point_accessible);

/* Only the exterior's actual properties are consumed. No simple boundary or
 * preservation of every complementary face is required. */
static Symbol open_avoiding_set(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_plane_open(s),connected=require_plane_connected(s),comp=require_plane_complement(s);
  const DefinitionExpr *points=V1;
  return E(AND(U(open,R(Y)),AND(U(connected,R(Y)),AND(SUBSET(R(Y),U(comp,V0)),AND(IN(P0(points),R(Y)),IN(P1(points),R(Y)))))));
}
GET(require_open_avoiding_set,"openAvoidingSetC",2,open_avoiding_set)
static Symbol open_avoiding_set_path(DefinitionState *s) {
  Operations o=operations(s);Symbol avoids=require_open_avoiding_set(s),joined=require_path_joined(s),comp=require_plane_complement(s);
  return E(IMP(R(avoids),A(joined,V1,U(comp,V0))));
}
static Symbol arc_exterior_witness(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),image=require_curve_image(s),comp=require_plane_complement(s),avoids=require_open_avoiding_set(s);
  const DefinitionExpr *trace=U(image,R(X)),*outside=U(comp,trace),*given=AND(U(arc,R(X)),AND(IN(P0(R(Y)),outside),IN(P1(R(Y)),outside)));
  return E(IMP(given,EX(A(avoids,PAIR(L(trace),L(R(Y))),B))));
}
JORDAN_LAW("open-avoiding-set-path","A connected open set avoiding an obstacle joins its two specified points without meeting the obstacle",open_avoiding_set_path);
JORDAN_LAW("arc-exterior-witness","Two points outside a simple arc lie in a connected open set avoiding the arc",arc_exterior_witness);

/* Reference jordan_curve_access, in parametrized form. X=(closed curve f,
 * chosen subarc a), Y=(interior parameter t, outside point p).
 * The access arc may run along a after first contact. Its outside parameters
 * form an initial segment; this is the cut_arc prefix condition, without a
 * separate choice of an unparametrized cut arc. */
static Symbol jordan_curve_access(DefinitionState *s) {
  Operations o=operations(s);
  Symbol closed=require_simple_closed_curve(s),arc=require_plane_arc(s),image=require_curve_image(s),apply=require_graph_apply(s),unit=require_real_unit_interval(s),comp=require_plane_complement(s),joined=require_arc_joined(s),meet=require_intersection(s),le=require_real_le(s);
  const DefinitionExpr *c=U(image,V0),*a=U(image,V1),*t=P0(R(Y)),*p=P1(R(Y)),*x=A(apply,V1,t),*outside=U(comp,c);
  const DefinitionExpr *interior=AND(IN(t,R(unit)),AND(NOT(EQ(t,ZERO)),NOT(EQ(t,ONE))));
  const DefinitionExpr *separated=EX(AND(IN(B,L(outside)),AND(NOT(EQ(B,L(p))),NOT(A(joined,PAIR(L(p),B),L(outside))))));
  const DefinitionExpr *given=AND(U(closed,V0),AND(U(arc,V1),AND(SUBSET(a,c),AND(interior,AND(IN(p,outside),separated)))));
  /* Under h, quantify the pair (s,t) of parameters just once. */
  const DefinitionExpr *u=P0(B),*v=P1(B),*h=L(B),*boundary=L(L(c));
  const DefinitionExpr *prefix=AI(AND(AND(IN(u,R(unit)),IN(v,R(unit))),AND(A(le,u,v),NOT(IN(A(apply,h,v),boundary)))),NOT(IN(A(apply,h,u),boundary)));
  const DefinitionExpr *ends=AND(EQ(A(apply,B,ZERO),L(p)),EQ(A(apply,B,ONE),L(x)));
  const DefinitionExpr *access=AND(U(arc,B),AND(ends,AND(SUBSET(A(meet,U(image,B),L(c)),L(a)),prefix)));
  return E(IMP(given,EX(access)));
}
JORDAN_LAW("jordan-curve-access","Access a chosen boundary subarc, remaining on the boundary after first contact",jordan_curve_access);

/* X is an arc; Y=(outside-point pair, positive scale). A common clearance
 * works at every arc point, so the later mesh can reserve any fixed margin. */
static Symbol arc_scaled_clearance(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),image=require_curve_image(s),comp=require_plane_complement(s),real=require_real(s),lt=require_real_less(s),le=require_real_le(s),mul=require_real_mul(s),distance=require_plane_distance(s);
  const DefinitionExpr *points=P0(R(Y)),*scale=P1(R(Y)),*trace=U(image,R(X)),*outside=U(comp,trace);
  const DefinitionExpr *given=AND(U(arc,R(X)),AND(AND(IN(P0(points),outside),IN(P1(points),outside)),A(lt,ZERO,scale)));
  const DefinitionExpr *a=P0(B),*b=P1(B),*pairset=A(definition_symbol(s,"set.Upair"),P0(points),P1(points));
  const DefinitionExpr *bound=AI(AND(IN(a,L(L(trace))),IN(b,L(L(pairset)))),A(le,A(mul,L(L(scale)),L(B)),A(distance,a,b)));
  return E(IMP(given,EA(AND(U(real,B),A(lt,ZERO,B)),bound)));
}
JORDAN_LAW("arc-scaled-clearance","Two outside points admit a positive arc-wide clearance with any positive scale margin",arc_scaled_clearance);
