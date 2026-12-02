#include "internal.h"
#include "oriented-lines.h"
#include "annulus.h"
#include "fan.h"

static Symbol plane_side_value(DefinitionState *s) {
  Operations o = operations(s);
  Symbol re = require_complex_real_part(s), im = require_complex_imag_part(s),
         sub = require_real_sub(s), mul = require_real_mul(s);
  const DefinitionExpr *a = V0, *b = V1, *p = R(Y),
                       *dx = A(sub, U(re, b), U(re, a)),
                       *dy = A(sub, U(im, b), U(im, a)),
                       *px = A(sub, U(re, p), U(re, a)),
                       *py = A(sub, U(im, p), U(im, a));
  return E(A(sub, A(mul, dx, py), A(mul, dy, px)));
}
GET(require_plane_side_value, "planeSideValue", 2, plane_side_value)

static Symbol plane_side_reversal(DefinitionState *s) {
  Operations o = operations(s);
  Symbol side = require_plane_side_value(s), neg = require_real_neg(s);
  return E(EQ(A(side, PAIR(V1, V0), R(Y)), U(neg, R(side))));
}
JORDAN_LAW("plane-side-reversal",
           "Reversing the endpoints of a directed line negates its side value",
           plane_side_reversal);

static Symbol plane_line_offset(DefinitionState *s) {
  Operations o = operations(s);
  Symbol re = require_complex_real_part(s), im = require_complex_imag_part(s),
         to = require_to_real(s), sub = require_real_sub(s),
         add = require_real_add(s), mul = require_real_mul(s);
  const DefinitionExpr *t = U(to, P0(R(Y))), *w = U(to, P1(R(Y))),
                       *ax = U(re, V0), *ay = U(im, V0),
                       *dx = A(sub, U(re, V1), ax), *dy = A(sub, U(im, V1), ay);
  return E(A(require_complex_pair(s),
             A(sub, A(add, ax, A(mul, t, dx)), A(mul, w, dy)),
             A(add, A(add, ay, A(mul, t, dy)), A(mul, w, dx))));
}
GET(require_plane_line_offset, "planeLineOffsetC", 2, plane_line_offset)

static Symbol plane_unit_ray(DefinitionState *s) {
  Operations o = operations(s);
  Symbol c = require_complex_set(s), d = require_plane_distance(s),
         h = require_plane_similarity(s), unscale = require_plane_unscale(s);
  const DefinitionExpr *data = PAIR(R(X), A(d, R(Y), R(X))),
                       *unit = A(unscale, data, R(Y));
  return E(IMP(AND(AND(IN(R(X), R(c)), IN(R(Y), R(c))), NOT(EQ(R(X), R(Y)))),
               AND(IN(unit, R(c)),
                   AND(EQ(A(d, unit, ZERO), ONE), EQ(A(h, data, unit), R(Y))))));
}
JORDAN_LAW("plane-unit-ray",
           "Unscaling a point by its positive distance from the center gives its unit ray direction",
           plane_unit_ray);

static Symbol plane_segment_curve(DefinitionState *s) {
  Operations o = operations(s);
  Symbol d = require_plane_distance(s), unscale = require_plane_unscale(s),
         segment = require_segment_parameter(s), constant = require_constant_curve(s),
         scaled = require_scaled_curve(s);
  const DefinitionExpr *r = A(d, R(Y), R(X)),
                       *v = A(unscale, PAIR(R(X), r), R(Y));
  return E(A(scaled, PAIR(R(X), A(segment, ZERO, r)), U(constant, v)));
}
GET(require_plane_segment_curve, "planeSegmentCurveC", 2, plane_segment_curve)

static Symbol plane_segment_curve_law(DefinitionState *s) {
  Operations o = operations(s);
  Symbol c = require_complex_set(s), cont = require_real_complex_continuous(s),
         at = require_graph_apply(s), f = require_plane_segment_curve(s);
  return E(IMP(AND(AND(IN(R(X), R(c)), IN(R(Y), R(c))), NOT(EQ(R(X), R(Y)))),
               AND(U(cont, R(f)),
                   AND(EQ(A(at, R(f), ZERO), R(X)), EQ(A(at, R(f), ONE), R(Y))))));
}
JORDAN_LAW("plane-segment-curve",
           "The straight traversal of two distinct complex points is continuous with those endpoints",
           plane_segment_curve_law);

static Symbol plane_segment_value(DefinitionState *s) {
  Operations o = operations(s);
  Symbol c = require_complex_set(s), real = require_real(s),
         at = require_graph_apply(s), f = require_plane_segment_curve(s),
         offset = require_plane_line_offset(s);
  return E(IMP(AND(AND(IN(V0, R(c)), IN(V1, R(c))), AND(NOT(EQ(V0, V1)), U(real, R(Y)))),
               EQ(A(at, A(f, V0, V1), R(Y)), A(offset, R(X), PAIR(R(Y), ZERO)))));
}
JORDAN_LAW("plane-segment-value",
           "The value of a straight traversal is the affine point at its longitudinal parameter",
           plane_segment_value);

static Symbol plane_side_interpolation(DefinitionState *s) {
  Operations o = operations(s);
  Symbol side = require_plane_side_value(s), offset = require_plane_line_offset(s),
         to = require_to_real(s), sub = require_real_sub(s),
         mul = require_real_mul(s), add = require_real_add(s);
  const DefinitionExpr *ends = P0(R(Y)), *t = P1(R(Y)), *tn = U(to, t),
                       *first = A(side, R(X), P0(ends)), *last = A(side, R(X), P1(ends)),
                       *point = A(offset, ends, PAIR(t, ZERO));
  return E(EQ(A(side, R(X), point),
              A(add, A(mul, A(sub, ONE, tn), first), A(mul, tn, last))));
}
JORDAN_LAW("plane-side-interpolation",
           "The oriented side value at an affine point interpolates the endpoint side values",
           plane_side_interpolation);

static Symbol plane_left_side(DefinitionState *s) {
  Operations o = operations(s);
  Symbol c = require_complex_set(s), side = require_plane_side_value(s),
         less = require_real_less(s), select = require_select(s);
  return E(SELECT(R(c), A(less, ZERO, A(side, L(R(X)), B))));
}
GET(require_plane_left_side, "planeLeftSideC", 1, plane_left_side)

static Symbol plane_segment_left(DefinitionState *s) {
  Operations o = operations(s);
  Symbol left = require_plane_left_side(s), seg = require_plane_segment_curve(s),
         path = require_path_in(s);
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y)), *side = U(left, R(X));
  return E(IMP(AND(AND(IN(a, side), IN(b, side)), NOT(EQ(a, b))),
               A(path, A(seg, a, b), side)));
}
JORDAN_LAW("plane-segment-left",
           "A straight segment between distinct points on the left stays strictly on the left",
           plane_segment_left);

static Symbol plane_affine_displacement_bound(DefinitionState *s) {
  Operations o = operations(s);
  Symbol d = require_plane_distance(s), le = require_real_le(s),
         affine = require_plane_line_offset(s), unit = require_real_unit_interval(s);
  const DefinitionExpr *t = P0(R(Y)), *r = P1(R(Y)), *param = PAIR(t, ZERO),
                       *first = A(d, P0(V0), P0(V1)), *last = A(d, P1(V0), P1(V1)),
                       *u = A(affine, V0, param), *v = A(affine, V1, param);
  return E(IMP(AND(IN(t, R(unit)), AND(A(le, first, r), A(le, last, r))),
               A(le, A(d, u, v), r)));
}
JORDAN_LAW("plane-affine-displacement-bound",
           "Corresponding points of straight segments are no farther apart than a common bound at the endpoints",
           plane_affine_displacement_bound);

static Symbol plane_side_endpoints(DefinitionState *s) {
  Operations o = operations(s);
  Symbol side = require_plane_side_value(s);
  return E(AND(EQ(A(side, R(X), V0), ZERO), EQ(A(side, R(X), V1), ZERO)));
}
JORDAN_LAW("plane-side-endpoints", "Both endpoints of a directed line have side value zero", plane_side_endpoints);

