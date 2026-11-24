#include "internal.h"

static Symbol rectangle_exterior_halfplanes(DefinitionState *s) {
  Operations o=operations(s);Symbol exterior=require_rectangle_exterior(s),right=require_right_halfplane(s),left=require_left_halfplane(s),upper=require_upper_halfplane(s),lower=require_lower_halfplane(s),join=definition_symbol(s,"set.Union2");
  return E(EQ(R(exterior),A(join,A(join,U(right,V1),U(upper,P1(R(Y)))),A(join,U(left,V0),U(lower,P0(R(Y)))))));
}
static Symbol origin_ball_closed_square(DefinitionState *s) {
  Operations o=operations(s);Symbol ball=require_plane_ball(s),rectangle=require_closed_rectangle(s),neg=require_real_neg(s);
  const DefinitionExpr *span=PAIR(U(neg,R(X)),R(X));
  return E(SUBSET(A(ball,ZERO,R(X)),A(rectangle,span,span)));
}
static Symbol origin_ball_open_square(DefinitionState *s) {
  Operations o=operations(s);Symbol ball=require_plane_ball(s),rectangle=require_open_rectangle(s),neg=require_real_neg(s);
  const DefinitionExpr *span=PAIR(U(neg,R(X)),R(X));
  return E(SUBSET(A(ball,ZERO,R(X)),A(rectangle,span,span)));
}
static Symbol open_square_enclosure_body(DefinitionState *s,const DefinitionExpr *set) {
  Operations o=operations(s);Symbol real=require_real(s),lt=require_real_less(s),rectangle=require_open_rectangle(s),neg=require_real_neg(s);
  const DefinitionExpr *span=PAIR(U(neg,B),B);
  return E(EX(AND(AND(U(real,B),A(lt,ZERO,B)),SUBSET(L(set),A(rectangle,span,span)))));
}
static Symbol closed_rectangle_open_square_enclosure(DefinitionState *s) {
  Symbol rectangle=require_closed_rectangle(s);
  return open_square_enclosure_body(s,A(rectangle,R(X),R(Y)));
}
/* An exterior component accounts for all points outside the larger enclosure. */
static Symbol component_enclosure_cover(DefinitionState *s) {
  Operations o=operations(s);Symbol comp=require_plane_complement(s),component=require_path_component(s),plane=require_complex_set(s);
  const DefinitionExpr *ambient=P0(R(Y)),*p=P1(R(Y)),*fixed=A(component,p,ambient);
  const DefinitionExpr *given=AND(SUBSET(ambient,R(plane)),AND(SUBSET(V0,V1),SUBSET(U(comp,V0),fixed)));
  return E(IMP(given,AI(IN(B,L(ambient)),OR(IN(B,L(V1)),EQ(A(component,B,L(ambient)),L(fixed))))));
}
static Symbol bounded_open_square_enclosure(DefinitionState *s) {
  Operations o=operations(s);Symbol bounded=require_plane_bounded(s),body=open_square_enclosure_body(s,R(X));
  return E(IMP(U(bounded,R(X)),R(body)));
}
static Symbol grid_polygon_enclosure(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s),body=open_square_enclosure_body(s,U(trace,R(X)));
  return E(IMP(A(polygon,R(X),R(Y)),R(body)));
}
static Symbol bounded_square_enclosure(DefinitionState *s) {
  Operations o=operations(s);Symbol bounded=require_plane_bounded(s),real=require_real(s),lt=require_real_less(s),rectangle=require_closed_rectangle(s),neg=require_real_neg(s);
  const DefinitionExpr *span=PAIR(U(neg,B),B);
  return E(IMP(U(bounded,R(X)),EX(AND(AND(U(real,B),A(lt,ZERO,B)),SUBSET(L(R(X)),A(rectangle,span,span))))));
}
static Symbol rectangle_unbounded_component(DefinitionState *s) {
  Operations o=operations(s);Symbol rectangle=require_closed_rectangle(s),comp=require_plane_complement(s),open=require_plane_open(s),component=require_path_component(s),bounded=require_plane_bounded(s);
  const DefinitionExpr *outside=U(comp,R(Y)),*chosen=A(component,B,L(outside)),*other=A(component,B,L(L(outside)));
  const DefinitionExpr *unique=AI(NOT(U(bounded,other)),EQ(L(chosen),other));
  return E(IMP(AND(U(open,outside),SUBSET(R(Y),A(rectangle,V0,V1))),EX(AND(IN(B,L(outside)),AND(NOT(U(bounded,chosen)),unique)))));
}
static Symbol closed_rectangle_bounded(DefinitionState *s) {
  Symbol rectangle=require_closed_rectangle(s),bounded=require_plane_bounded(s);
  return E(U(bounded,A(rectangle,R(X),R(Y))));
}
static Symbol rectangle_exterior_unbounded(DefinitionState *s) {
  Operations o=operations(s);Symbol exterior=require_rectangle_exterior(s),bounded=require_plane_bounded(s);
  return E(NOT(U(bounded,A(exterior,R(X),R(Y)))));
}
static Symbol rectangle_exterior_component(DefinitionState *s) {
  Operations o=operations(s);Symbol rectangle=require_closed_rectangle(s),exterior=require_rectangle_exterior(s),comp=require_plane_complement(s),open=require_plane_open(s),component=require_path_component(s);
  const DefinitionExpr *outside=U(comp,R(Y)),*region=A(exterior,V0,V1);
  return E(IMP(AND(U(open,outside),SUBSET(R(Y),A(rectangle,V0,V1))),EX(AND(IN(B,L(outside)),SUBSET(L(region),A(component,B,L(outside)))))));
}
static Symbol rectangle_other_components_inside(DefinitionState *s) {
  Operations o=operations(s);Symbol rectangle=require_closed_rectangle(s),exterior=require_rectangle_exterior(s),comp=require_plane_complement(s),component=require_path_component(s);
  const DefinitionExpr *outside=U(comp,P0(R(Y))),*p=P0(P1(R(Y))),*q=P1(P1(R(Y))),*first=A(component,p,outside),*second=A(component,q,outside);
  return E(IMP(AND(SUBSET(A(exterior,V0,V1),first),NOT(EQ(first,second))),SUBSET(second,A(rectangle,V0,V1))));
}
static Symbol rectangle_exterior_nonempty(DefinitionState *s) {
  Operations o=operations(s);Symbol exterior=require_rectangle_exterior(s);
  return E(NOT(EQ(A(exterior,R(X),R(Y)),ZERO)));
}
static Symbol rectangle_exterior_connected(DefinitionState *s) {
  Symbol exterior=require_rectangle_exterior(s),connected=require_plane_connected(s);
  return E(U(connected,A(exterior,R(X),R(Y))));
}
static Symbol open_rectangle_membership(DefinitionState *s) {
  Operations o=operations(s);Symbol rectangle=require_open_rectangle(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),lt=require_real_less(s),complexes=require_complex_set(s);
  const DefinitionExpr *a=R(o.p0),*b=R(o.p1),*r=U(re,R(Y)),*i=U(im,R(Y));
  return E(EQ(IN(R(Y),A(rectangle,a,b)),AND(IN(R(Y),R(complexes)),AND(AND(A(lt,P0(a),r),A(lt,r,P1(a))),AND(A(lt,P0(b),i),A(lt,i,P1(b)))))));
}
static Symbol rectangle_coordinates(DefinitionState *s) {
  Operations o=operations(s);Symbol rectangle=require_open_rectangle(s),pair=require_complex_pair(s),lt=require_real_less(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*r=R(o.p0),*i=R(o.p1);
  return E(EQ(IN(A(pair,r,i),A(rectangle,a,b)),AND(AND(A(lt,P0(a),r),A(lt,r,P1(a))),AND(A(lt,P0(b),i),A(lt,i,P1(b))))));
}
static Symbol rectangle_corner(DefinitionState *s) {
  Operations o=operations(s);Symbol rectangle=require_open_rectangle(s),re=require_complex_real_part(s),im=require_complex_imag_part(s),pair=require_complex_pair(s);
  const DefinitionExpr *set=A(rectangle,P0(R(Y)),P1(R(Y))),*p=R(o.p0),*q=R(o.p1);
  return E(IMP(AND(IN(p,set),IN(q,set)),IN(A(pair,U(re,q),U(im,p)),set)));
}
static Symbol rectangle_path_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol rectangle=require_open_rectangle(s),joined=require_path_joined(s);
  const DefinitionExpr *set=A(rectangle,P0(R(Y)),P1(R(Y)));
  return E(IMP(AND(IN(R(o.p0),set),IN(R(o.p1),set)),A(joined,R(X),set)));
}
static Symbol rectangle_path_connected(DefinitionState *s) {
  Symbol rectangle=require_open_rectangle(s),connected=require_path_connected(s);
  return E(U(connected,A(rectangle,R(X),R(Y))));
}
static Symbol rectangle_connected(DefinitionState *s) {
  Symbol rectangle=require_open_rectangle(s),connected=require_plane_connected(s);
  return E(U(connected,A(rectangle,R(X),R(Y))));
}
static Symbol rectangle_nonempty(DefinitionState *s) {
  Operations o=operations(s);Symbol rectangle=require_open_rectangle(s),lt=require_real_less(s);
  return E(IMP(AND(A(lt,R(o.p0),R(o.p1)),A(lt,P0(R(Y)),P1(R(Y)))),NOT(EQ(R(rectangle),ZERO))));
}
static Symbol rectangle_closure_point(DefinitionState *s) {
  Operations o=operations(s);Symbol rectangle=require_open_rectangle(s),closure=require_plane_closure(s),lt=require_real_less(s),le=require_real_le(s),complexes=require_complex_set(s),re=require_complex_real_part(s),im=require_complex_imag_part(s);
  const DefinitionExpr *a=R(o.p0),*b=R(o.p1),*p=R(Y),*r=U(re,p),*i=U(im,p);
  return E(IMP(AND(AND(A(lt,P0(a),P1(a)),A(lt,P0(b),P1(b))),AND(IN(p,R(complexes)),AND(AND(A(le,P0(a),r),A(le,r,P1(a))),AND(A(le,P0(b),i),A(le,i,P1(b)))))),IN(p,U(closure,A(rectangle,a,b)))));
}
static Symbol rectangle_open_in_closed(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_open_rectangle(s),closed=require_closed_rectangle(s);
  return E(SUBSET(A(open,R(X),R(Y)),A(closed,R(X),R(Y))));
}
static Symbol rectangle_closed_closure(DefinitionState *s) {
  Operations o=operations(s);Symbol closed=require_closed_rectangle(s),open=require_open_rectangle(s),closure=require_plane_closure(s),lt=require_real_less(s);
  return E(IMP(AND(A(lt,R(o.p0),R(o.p1)),A(lt,P0(R(Y)),P1(R(Y)))),SUBSET(R(closed),U(closure,R(open)))));
}
static Symbol closed_rectangle_coordinates(DefinitionState *s) {
  Operations o=operations(s);Symbol rectangle=require_closed_rectangle(s),pair=require_complex_pair(s),le=require_real_le(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*r=R(o.p0),*i=R(o.p1);
  return E(EQ(IN(A(pair,r,i),A(rectangle,a,b)),AND(AND(A(le,P0(a),r),A(le,r,P1(a))),AND(A(le,P0(b),i),A(le,i,P1(b))))));
}
static Symbol open_rectangle_open(DefinitionState *s) {
  Symbol rectangle=require_open_rectangle(s),open=require_plane_open(s);
  return E(U(open,A(rectangle,R(X),R(Y))));
}

/* Named statements in the public catalogue. */
JORDAN_LAW("rectangle-exterior-halfplanes","A closed rectangle complement is the union of its four exterior half-planes",rectangle_exterior_halfplanes);
JORDAN_LAW("rectangle-exterior-nonempty","The exterior of a closed rectangle contains a point",rectangle_exterior_nonempty);
JORDAN_LAW("rectangle-exterior-component","The exterior of an enclosing rectangle lies in one component of an open complement",rectangle_exterior_component);
JORDAN_LAW("rectangle-other-components-inside","Every component distinct from the exterior component lies in the closed rectangle",rectangle_other_components_inside);
JORDAN_LAW("rectangle-unbounded-component","An open complement of a set enclosed by a rectangle has exactly one unbounded path component",rectangle_unbounded_component);
JORDAN_LAW("origin-ball-open-square","An origin-centered ball lies in its open coordinate square",origin_ball_open_square);
JORDAN_LAW("closed-rectangle-open-square-enclosure","Every closed rectangle lies strictly inside a positive real square",closed_rectangle_open_square_enclosure);
JORDAN_LAW("component-enclosure-cover","Every component has a point in an enclosure or equals the exterior component",component_enclosure_cover);
JORDAN_LAW("bounded-open-square-enclosure","A bounded plane set lies strictly inside a positive real square",bounded_open_square_enclosure);
JORDAN_LAW("grid-polygon-enclosure","A grid polygon trace lies strictly inside a positive real square",grid_polygon_enclosure);
JORDAN_LAW("origin-ball-closed-square","An origin-centered ball lies in its closed coordinate square",origin_ball_closed_square);
JORDAN_LAW("bounded-square-enclosure","Every bounded plane set lies in a square with positive real radius",bounded_square_enclosure);
JORDAN_LAW("closed-rectangle-bounded","Every closed coordinate rectangle is bounded",closed_rectangle_bounded);
JORDAN_LAW("rectangle-exterior-unbounded","Every closed rectangle has unbounded exterior",rectangle_exterior_unbounded);
JORDAN_LAW("rectangle-exterior-connected","The exterior of a closed rectangle is connected",rectangle_exterior_connected);
JORDAN_LAW("rectangle-coordinates","Complex-pair membership in a rectangle is four strict coordinate bounds",rectangle_coordinates);
JORDAN_LAW("rectangle-corner","Rectangle points admit the mixed-coordinate corner",rectangle_corner);
JORDAN_LAW("rectangle-path-joined","Any two rectangle points can be joined inside",rectangle_path_joined);
JORDAN_LAW("rectangle-path-connected","Every open rectangle is path connected",rectangle_path_connected);
JORDAN_LAW("rectangle-connected","Every open rectangle is connected",rectangle_connected);
JORDAN_LAW("rectangle-nonempty","Strict coordinate bounds give a nonempty rectangle",rectangle_nonempty);
JORDAN_LAW("rectangle-closure-point","The closed rectangle lies in the closure of a nondegenerate open rectangle",rectangle_closure_point);
JORDAN_LAW("rectangle-open-in-closed","An open rectangle is contained in its closed rectangle",rectangle_open_in_closed);
JORDAN_LAW("rectangle-closed-closure","A nondegenerate closed rectangle lies in the closure of its interior",rectangle_closed_closure);
JORDAN_LAW("closed-rectangle-coordinates","Closed rectangle pair membership is four weak coordinate bounds",closed_rectangle_coordinates);
JORDAN_LAW("open-rectangle-open","Every open coordinate rectangle is open, including empty rectangles",open_rectangle_open);
JORDAN_LAW("open-rectangle-membership","Open rectangle membership is given by four strict coordinate bounds",open_rectangle_membership);

static Symbol closed_rectangle_closed(DefinitionState *s) {
  return E(U(require_plane_closed(s),A(require_closed_rectangle(s),R(X),R(Y))));
}
JORDAN_LAW("closed-rectangle-closed","Every closed coordinate rectangle is closed in the plane",closed_rectangle_closed);
static Symbol rectangle_enclosed_exterior(DefinitionState *s) {
  Operations o=operations(s);Symbol rect=require_closed_rectangle(s),exterior=require_rectangle_exterior(s),comp=require_plane_complement(s),bounded=require_plane_bounded(s),component=require_path_component(s);
  const DefinitionExpr *obstacle=P0(R(Y)),*p=P1(R(Y)),*outside=U(comp,obstacle);
  return E(IMP(AND(SUBSET(obstacle,A(rect,V0,V1)),IN(p,A(exterior,V0,V1))),AND(IN(p,outside),NOT(U(bounded,A(component,p,outside))))));
}
JORDAN_LAW("rectangle-enclosed-exterior","The exterior of an enclosing rectangle lies in the unbounded exterior of any enclosed obstacle",rectangle_enclosed_exterior);
