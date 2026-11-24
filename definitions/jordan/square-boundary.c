#include "square-boundary.h"
#include "definitions/numerals.h"
#include "definitions/rationals.h"
#include "internal.h"
#include "metric-family.h"
#include "trimming.h"
static Symbol rectangle_boundary_loop(DefinitionState *s) {
  Operations o = operations(s);
  Symbol h = require_horizontal_segment(s), v = require_vertical_segment(s),
         rev = require_reversed_curve(s), join = require_concat_curve(s),
         clamp = require_clamped_curve(s);
  const DefinitionExpr *bottom = A(h, R(X), P0(R(Y))),
                       *right = A(v, R(Y), R(o.p1)),
                       *top = U(rev, A(h, R(X), P1(R(Y)))),
                       *left = U(rev, A(v, R(Y), R(o.p0)));
  return E(U(clamp, A(join, A(join, bottom, right), A(join, top, left))));
}
GET(require_rectangle_boundary_loop, "rectangleBoundaryLoopC", 2,
    rectangle_boundary_loop)
static Symbol square_boundary_loop(DefinitionState *s) {
  Operations o = operations(s);
  Symbol re = require_complex_real_part(s), im = require_complex_imag_part(s),
         sub = require_real_sub(s), add = require_real_add(s);
  return E(A(require_rectangle_boundary_loop(s),
             PAIR(A(sub, U(re, R(X)), R(Y)), A(add, U(re, R(X)), R(Y))),
             PAIR(A(sub, U(im, R(X)), R(Y)), A(add, U(im, R(X)), R(Y)))));
}
GET(require_square_boundary_loop, "squareBoundaryLoopC", 2,
    square_boundary_loop)
static Symbol square_boundary(DefinitionState *s) {
  Operations o = operations(s);
  Symbol select = require_select(s);
  return E(SELECT(R(require_closed_square(s)),
                  NOT(IN(B, L(R(require_open_square(s)))))));
}
GET(require_square_boundary, "squareBoundaryC", 2, square_boundary)
static Symbol square_boundary_parameter(DefinitionState *s) {
  Operations o = operations(s);
  Symbol half = require_real_half_unit_interval(s), at = require_graph_apply(s),
         loop = require_square_boundary_loop(s),
         choice = definition_symbol(s, "quant.Choice");
  /* X=(center,radius), Y=boundary point. */
  return E(
      U(choice, AND(IN(B, R(half)),
                    EQ(A(at, A(loop, L(R(o.p0)), L(R(o.p1))), B), L(R(Y))))));
}
GET(require_square_boundary_parameter, "squareBoundaryParameterC", 2,
    square_boundary_parameter)
static Symbol rectangle_assumptions(DefinitionState *s) {
  Operations o = operations(s);
  Symbol real = require_real(s), lt = require_real_less(s);
  return E(AND(AND(U(real, R(o.p0)), U(real, R(o.p1))),
               AND(AND(U(real, P0(R(Y))), U(real, P1(R(Y)))),
                   AND(A(lt, R(o.p0), R(o.p1)), A(lt, P0(R(Y)), P1(R(Y)))))));
}
static Symbol rectangle_boundary_simple(DefinitionState *s) {
  Operations o = operations(s);
  Symbol guard = rectangle_assumptions(s);
  return E(IMP(R(guard), U(require_simple_closed_curve(s),
                           R(require_rectangle_boundary_loop(s)))));
}
JORDAN_LAW("rectangle-boundary-simple",
           "The four equal-time affine sides of a nondegenerate rectangle, "
           "clamped outside the unit interval, form a simple closed curve",
           rectangle_boundary_simple);
static Symbol simple_closed_clamped(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_closed_curve(s),
         clamp = require_clamped_curve(s);
  return E(IMP(U(simple, R(X)), U(simple, U(clamp, R(X)))));
}
JORDAN_LAW("simple-closed-clamped",
           "Endpoint clamping preserves a simple closed curve",
           simple_closed_clamped);
static Symbol rectangle_boundary_image(DefinitionState *s) {
  Operations o = operations(s);
  Symbol select = require_select(s), image = require_curve_image(s);
  Symbol guard = rectangle_assumptions(s);
  const DefinitionExpr *boundary =
      SELECT(A(require_closed_rectangle(s), R(X), R(Y)),
             NOT(IN(B, L(A(require_open_rectangle(s), R(X), R(Y))))));
  return E(IMP(R(guard),
               EQ(U(image, R(require_rectangle_boundary_loop(s))), boundary)));
}
JORDAN_LAW("rectangle-boundary-image",
           "The four-side loop covers exactly the closed rectangle minus its "
           "open interior",
           rectangle_boundary_image);
static Symbol square_boundary_loop_law(DefinitionState *s) {
  Operations o = operations(s);
  Symbol real = require_real(s), lt = require_real_less(s),
         loop = require_square_boundary_loop(s), image = require_curve_image(s);
  return E(IMP(AND(IN(R(X), R(require_complex_set(s))),
                   AND(U(real, R(Y)), A(lt, ZERO, R(Y)))),
               AND(U(require_simple_closed_curve(s), R(loop)),
                   EQ(U(image, R(loop)), R(require_square_boundary(s))))));
}
JORDAN_LAW("square-boundary-loop",
           "Positive square boundary traversal is simple, closed, and covers "
           "precisely its boundary",
           square_boundary_loop_law);
static Symbol closed_curve_half_parameter(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_closed_curve(s),
         image = require_curve_image(s),
         half = require_real_half_unit_interval(s), at = require_graph_apply(s);
  return E(IMP(AND(U(simple, R(X)), IN(R(Y), U(image, R(X)))),
               EA(IN(B, R(half)), EQ(A(at, L(R(X)), B), L(R(Y))))));
}
JORDAN_LAW(
    "closed-curve-half-parameter",
    "Every point of a simple closed curve has a parameter before the seam",
    closed_curve_half_parameter);
static Symbol square_boundary_coordinates(DefinitionState *s) {
  Operations o = operations(s);
  Symbol real = require_real(s), lt = require_real_less(s),
         loop = require_square_boundary_loop(s),
         parameter = require_square_boundary_parameter(s),
         half = require_real_half_unit_interval(s), at = require_graph_apply(s),
         boundary = require_square_boundary(s);
  const DefinitionExpr *p = R(o.p0), *r = R(o.p1), *f = A(loop, p, r),
                       *t = R(parameter);
  const DefinitionExpr *unique =
      AI(IN(B, R(half)), IMP(EQ(A(at, L(f), B), L(R(Y))), EQ(B, L(t))));
  return E(IMP(AND(AND(IN(p, R(require_complex_set(s))),
                       AND(U(real, r), A(lt, ZERO, r))),
                   IN(R(Y), A(boundary, p, r))),
               AND(IN(t, R(half)), AND(EQ(A(at, f, t), R(Y)), unique))));
}
JORDAN_LAW("square-boundary-coordinates",
           "Every square boundary point has a unique half-open parameter, "
           "including all four corners",
           square_boundary_coordinates);
static Symbol square_boundary_radius(DefinitionState *s) {
  Operations o = operations(s);
  Symbol real = require_real(s), lt = require_real_less(s),
         boundary = require_square_boundary(s),
         distance = require_plane_distance(s);
  const DefinitionExpr *p = R(o.p0), *r = R(o.p1);
  return E(IMP(AND(AND(IN(p, R(require_complex_set(s))),
                       AND(U(real, r), A(lt, ZERO, r))),
                   IN(R(Y), A(boundary, p, r))),
               EQ(A(distance, R(Y), p), r)));
}
JORDAN_LAW("square-boundary-radius",
           "Every point of a positive square boundary has sup-metric distance "
           "exactly its radius from the center",
           square_boundary_radius);
static Symbol square_boundary_value_radius(DefinitionState *s) {
  Operations o = operations(s);
  Symbol real = require_real(s), lt = require_real_less(s),
         loop = require_square_boundary_loop(s), at = require_graph_apply(s),
         distance = require_plane_distance(s);
  const DefinitionExpr *p = R(o.p0), *r = R(o.p1);
  return E(IMP(AND(AND(IN(p, R(require_complex_set(s))),
                       AND(U(real, r), A(lt, ZERO, r))),
                   IN(R(Y), R(require_real_unit_interval(s)))),
               EQ(A(distance, A(at, A(loop, p, r), R(Y)), p), r)));
}
JORDAN_LAW("square-boundary-value-radius",
           "The square traversal has constant sup-metric radius on the entire "
           "unit interval",
           square_boundary_value_radius);

static Symbol square_boundary_ports(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), loop = require_square_boundary_loop(s),
         pair = require_complex_pair(s), div = require_rational_div(s),
         neg = require_integer_neg(s);
  Symbol eight = definition_numeral_u64(s, 8),
         three = definition_numeral_u64(s, 3),
         five = definition_numeral_u64(s, 5);
  const DefinitionExpr *f = A(loop, ZERO, ONE), *minus = U(neg, ONE);
  return E(
      AND(EQ(A(at, f, A(div, ONE, R(eight))), A(pair, ZERO, minus)),
          AND(EQ(A(at, f, A(div, R(three), R(eight))), A(pair, ONE, ZERO)),
              EQ(A(at, f, A(div, R(five), R(eight))), A(pair, ZERO, ONE)))));
}
JORDAN_LAW("square-boundary-ports",
           "The eighth, three-eighths and five-eighths parameters are the "
           "bottom, right and top axial ports of the unit square",
           square_boundary_ports);
static Symbol square_port_parameters(DefinitionState *s) {
  Operations o=operations(s);Symbol div=require_rational_div(s),eight=definition_numeral_u64(s,8),three=definition_numeral_u64(s,3),five=definition_numeral_u64(s,5);
  return E(PAIR(A(div,ONE,R(eight)),PAIR(A(div,R(three),R(eight)),A(div,R(five),R(eight)))));
}
GET(require_square_port_parameters,"squarePortParameters",0,square_port_parameters)
static Symbol square_port_frame(DefinitionState *s) {
  Operations o=operations(s);Symbol ps=require_square_port_parameters(s),half=require_real_half_unit_interval(s),lt=require_real_less(s),pair=require_complex_pair(s),at=require_graph_apply(s);
  const DefinitionExpr *u=P0(R(ps)),*v=P0(P1(R(ps))),*w=P1(P1(R(ps))),*b=A(require_square_boundary_loop(s),ZERO,ONE);
  return E(AND(AND(IN(u,R(half)),AND(IN(v,R(half)),IN(w,R(half)))),AND(AND(A(lt,u,v),A(lt,v,w)),AND(EQ(A(at,b,u),A(pair,ZERO,U(require_real_neg(s),ONE))),AND(EQ(A(at,b,v),A(pair,ONE,ZERO)),EQ(A(at,b,w),A(pair,ZERO,ONE)))))));
}
JORDAN_LAW("square-port-frame","Three ordered half-open axial ports, with real-normalized unit directions",square_port_frame);
