#include "internal.h"
#include "fan.h"
#include "annulus.h"
#include "square-boundary.h"
#include "metric-family.h"
#include "trimming.h"
/* The inverse affine coordinate map; its law requires a positive scale. */
static Symbol plane_unscale(DefinitionState *s) {
  Operations o = operations(s);
  Symbol re = require_complex_real_part(s), im = require_complex_imag_part(s),
         mul = require_real_mul(s), sub = require_real_sub(s),
         inv = require_real_inv(s);
  return E(A(require_complex_pair(s),
             A(mul, A(sub, U(re, R(Y)), U(re, R(o.p0))), U(inv, R(o.p1))),
             A(mul, A(sub, U(im, R(Y)), U(im, R(o.p0))), U(inv, R(o.p1)))));
}
GET(require_plane_unscale, "planeUnscaleC", 2, plane_unscale)
static Symbol similarity_surjective(DefinitionState *s) {
  Operations o = operations(s);
  return E(
      IMP(A(require_real_less(s), ZERO, R(o.p1)),
          EQ(A(require_plane_similarity(s), R(X), R(require_plane_unscale(s))),
             U(require_to_cpx(s), R(Y)))));
}
JORDAN_LAW("plane-similarity-surjective",
           "A positive homothety has an explicit inverse coordinate map",
           similarity_surjective);
static Symbol closed_square_metric(DefinitionState *s) {
  Operations o = operations(s);
  return E(EQ(IN(R(Y), A(require_closed_square(s), R(o.p0), R(o.p1))),
              AND(IN(R(Y), R(require_complex_set(s))),
                  A(require_real_le(s),
                    A(require_plane_distance(s), R(Y), R(o.p0)), R(o.p1)))));
}
JORDAN_LAW("closed-square-metric",
           "Closed coordinate squares are exactly the closed sup-metric balls",
           closed_square_metric);
static Symbol open_square_metric(DefinitionState *s) {
  Operations o = operations(s);
  return E(EQ(IN(R(Y), A(require_open_square(s), R(o.p0), R(o.p1))),
              AND(IN(R(Y), R(require_complex_set(s))),
                  A(require_real_less(s),
                    A(require_plane_distance(s), R(Y), R(o.p0)), R(o.p1)))));
}
JORDAN_LAW("open-square-metric",
           "Open coordinate squares are exactly the open sup-metric balls",
           open_square_metric);
static Symbol scaled_square_parameter(DefinitionState *s) {
  Operations o = operations(s);
  return E(A(require_square_boundary_parameter(s), PAIR(ZERO, ONE),
             R(require_plane_unscale(s))));
}
GET(require_scaled_square_parameter, "scaledSquareParameterC", 2,
    scaled_square_parameter)
static Symbol scaled_square_coordinates(DefinitionState *s) {
  Operations o = operations(s);
  Symbol t = require_scaled_square_parameter(s), at = require_graph_apply(s);
  const DefinitionExpr *valid = AND(
      IN(R(o.p0), R(require_complex_set(s))),
      AND(U(require_real(s), R(o.p1)), A(require_real_less(s), ZERO, R(o.p1))));
  return E(
      IMP(AND(valid, IN(R(Y), A(require_square_boundary(s), R(o.p0), R(o.p1)))),
          AND(IN(R(t), R(require_real_half_unit_interval(s))),
              EQ(A(require_plane_similarity(s), R(X),
                   A(at, A(require_square_boundary_loop(s), ZERO, ONE), R(t))),
                 R(Y)))));
}
JORDAN_LAW("scaled-square-coordinates",
           "Every boundary contact has a half-open parameter on the translated "
           "and scaled unit-square loop",
           scaled_square_coordinates);
static Symbol annulus_trace_radial(DefinitionState *s) {
  Operations o = operations(s);
  Symbol curve = require_annulus_connector(s),
         radius = require_plane_distance(s), mul = require_real_mul(s),
         add = require_real_add(s), inv = require_real_inv(s),
         le = require_real_le(s), at = require_graph_apply(s);
  const DefinitionExpr *g = R(o.p0), *e = R(o.p1), *p = P0(g), *r = P1(g),
                       *h = A(mul, r, U(inv, A(add, ONE, ONE))),
                       *f = A(curve, g, e), *d = A(radius, R(Y), p);
  return E(IMP(AND(A(require_annulus_connector_valid(s), g, e),
                   IN(R(Y), U(require_curve_image(s), f))),
               AND(AND(IN(R(Y), R(require_complex_set(s))),
                       AND(A(le, h, d), A(le, d, r))),
                   AND(IMP(EQ(d, h), EQ(R(Y), A(at, f, ZERO))),
                       IMP(EQ(d, r), EQ(R(Y), A(at, f, ONE)))))));
}
JORDAN_LAW("annulus-trace-radial",
           "Every connector trace point is in the closed annulus, with unique "
           "contact on each boundary",
           annulus_trace_radial);
/* A radial prefix. At the three designated parameters it is an axial segment.
 */
static Symbol square_spoke(DefinitionState *s) {
  Operations o = operations(s);
  Symbol mul = require_real_mul(s), inv = require_real_inv(s),
         add = require_real_add(s), seg = require_segment_parameter(s),
         at = require_graph_apply(s);
  const DefinitionExpr *h = A(mul, R(o.p1), U(inv, A(add, ONE, ONE))),
                       *b = A(at, A(require_square_boundary_loop(s), ZERO, ONE),
                              R(Y));
  return E(U(require_clamped_curve(s),
             A(require_scaled_curve(s), PAIR(R(o.p0), A(seg, ZERO, h)),
               U(require_constant_curve(s), b))));
}
GET(require_square_spoke, "squareSpokeC", 2, square_spoke)
static Symbol spoke_radius(DefinitionState *s) {
  Operations o = operations(s);
  Symbol mul = require_real_mul(s), inv = require_real_inv(s),
         add = require_real_add(s), seg = require_segment_parameter(s),
         at = require_graph_apply(s);
  const DefinitionExpr *h = A(mul, R(X), U(inv, A(add, ONE, ONE)));
  return E(A(at, A(seg, ZERO, h), R(Y)));
}
GET(require_spoke_radius, "spokeRadiusR", 2, spoke_radius)
static Symbol spoke_value(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s);
  const DefinitionExpr *g = R(o.p0), *u = R(o.p1);
  return E(IMP(IN(R(Y), R(require_real_unit_interval(s))),
               EQ(A(at, A(require_square_spoke(s), g, u), R(Y)),
                  A(require_plane_similarity(s),
                    PAIR(P0(g), A(require_spoke_radius(s), P1(g), R(Y))),
                    A(at, A(require_square_boundary_loop(s), ZERO, ONE), u)))));
}
JORDAN_LAW("square-spoke-value",
           "Radial prefix evaluation on the unit interval", spoke_value);
static Symbol spoke_valid(DefinitionState *s) {
  Operations o = operations(s);
  return E(A(require_annulus_connector_valid(s), R(X), PAIR(R(Y), R(Y))));
}
GET(require_square_spoke_valid, "squareSpokeValidC", 2, spoke_valid)
static Symbol spoke_endpoints(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), mul = require_real_mul(s),
         inv = require_real_inv(s), add = require_real_add(s);
  return E(IMP(
      R(require_square_spoke_valid(s)),
      AND(EQ(A(at, R(require_square_spoke(s)), ZERO), R(o.p0)),
          EQ(A(at, R(require_square_spoke(s)), ONE),
             A(require_plane_similarity(s),
               PAIR(R(o.p0), A(mul, R(o.p1), U(inv, A(add, ONE, ONE)))),
               A(at, A(require_square_boundary_loop(s), ZERO, ONE), R(Y)))))));
}
JORDAN_LAW("square-spoke-endpoints",
           "The radial prefix joins the center to its inner port",
           spoke_endpoints);
static Symbol spoke_distance(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s);
  const DefinitionExpr *g = R(o.p0), *u = R(o.p1);
  return E(IMP(AND(A(require_square_spoke_valid(s), g, u),
                   IN(R(Y), R(require_real_unit_interval(s)))),
               EQ(A(require_plane_distance(s),
                    A(at, A(require_square_spoke(s), g, u), R(Y)), P0(g)),
                  A(require_spoke_radius(s), P1(g), R(Y)))));
}
JORDAN_LAW("square-spoke-radius",
           "The prefix radius increases affinely from zero to the inner radius",
           spoke_distance);
static Symbol spoke_trace_ray(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), mul = require_real_mul(s),
         inv = require_real_inv(s), add = require_real_add(s),
         le = require_real_le(s);
  const DefinitionExpr *g = R(o.p0), *u = R(o.p1), *p = P0(g),
                       *d = A(require_plane_distance(s), R(Y), p),
                       *h = A(mul, P1(g), U(inv, A(add, ONE, ONE)));
  return E(IMP(
      AND(A(require_square_spoke_valid(s), g, u),
          IN(R(Y),
             U(require_curve_image(s), A(require_square_spoke(s), g, u)))),
      AND(IN(R(Y), R(require_complex_set(s))),
          AND(AND(A(le, ZERO, d), A(le, d, h)),
              EQ(R(Y), A(require_plane_similarity(s), PAIR(p, d),
                         A(at, A(require_square_boundary_loop(s), ZERO, ONE),
                           u)))))));
}
JORDAN_LAW("square-spoke-trace-ray",
           "Prefix trace points have radius at most r/2 and lie on their "
           "specified ray",
           spoke_trace_ray);
static Symbol spokes_meet(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_square_spoke_valid(s), curve = require_square_spoke(s),
         image = require_curve_image(s);
  const DefinitionExpr *g = R(o.p0), *u = P0(R(o.p1)), *v = P1(R(o.p1));
  return E(IMP(AND(AND(A(valid, g, u), AND(A(valid, g, v), NOT(EQ(u, v)))),
                   AND(IN(R(Y), U(image, A(curve, g, u))),
                       IN(R(Y), U(image, A(curve, g, v))))),
               EQ(R(Y), P0(g))));
}
JORDAN_LAW("square-spokes-meet",
           "Radial prefixes on distinct half-open directions meet only at "
           "their center",
           spokes_meet);
static Symbol spoke_connector_contact(DefinitionState *s) {
  Operations o = operations(s);
  Symbol image = require_curve_image(s), at = require_graph_apply(s);
  const DefinitionExpr *g = R(o.p0), *u = P0(R(o.p1)), *e = P1(R(o.p1)),
                       *c = A(require_annulus_connector(s), g, e);
  return E(IMP(AND(AND(A(require_square_spoke_valid(s), g, u),
                       A(require_annulus_connector_valid(s), g, e)),
                   AND(IN(R(Y), U(image, A(require_square_spoke(s), g, u))),
                       IN(R(Y), U(image, c)))),
               AND(EQ(u, P0(e)), EQ(R(Y), A(at, c, ZERO)))));
}
JORDAN_LAW(
    "spoke-connector-contact",
    "A radial prefix can meet a connector only at their common inner port",
    spoke_connector_contact);
static Symbol square_spoke_axes(DefinitionState *s) {
  Operations o = operations(s);
  Symbol ps = require_square_port_parameters(s), at = require_graph_apply(s),
         image = require_curve_image(s), spoke = require_square_spoke(s),
         axis = require_axis_trace(s);
  const DefinitionExpr *u[] = {P0(R(ps)), P0(P1(R(ps))), P1(P1(R(ps)))};
  Symbol facts[3];
  for (unsigned i = 0; i < 3; ++i) {
    const DefinitionExpr *c = A(spoke, R(X), u[i]), *q = A(at, c, ONE);
    facts[i] = E(AND(A(require_axis_aligned(s), R(o.p0), q),
                     EQ(U(image, c), A(axis, R(o.p0), q))));
  }
  const DefinitionExpr *valid = AND(
      IN(R(o.p0), R(require_complex_set(s))),
      AND(U(require_real(s), R(o.p1)), A(require_real_less(s), ZERO, R(o.p1))));
  return E(IMP(valid, AND(R(facts[0]), AND(R(facts[1]), R(facts[2])))));
}
JORDAN_LAW("square-spoke-axes",
           "The three designated prefixes are exactly straight axial segments",
           square_spoke_axes);
/* G=(center,radius); E=(inner angle,outer angle). */
static Symbol square_fan_trace(DefinitionState *s) {
  Operations o = operations(s);
  return E(
      A(definition_symbol(s, "set.Union2"),
        U(require_curve_image(s), A(require_square_spoke(s), R(X), P0(R(Y)))),
        U(require_curve_image(s), R(require_annulus_connector(s)))));
}
GET(require_square_fan_trace, "squareFanTraceC", 2, square_fan_trace)
static Symbol square_fan_arm(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), image = require_curve_image(s);
  const DefinitionExpr *p = R(o.p0), *r = R(o.p1),
                       *prefix = A(require_square_spoke(s), R(X), P0(R(Y))),
                       *q = A(at, prefix, ONE),
                       *c = R(require_annulus_connector(s)),
                       *end = A(at, c, ONE),
                       *trace = R(require_square_fan_trace(s));
  const DefinitionExpr *local = AI(
      IN(B, L(trace)), AND(IN(B, A(require_closed_square(s), L(p), L(r))),
                           IMP(IN(B, A(require_square_boundary(s), L(p), L(r))),
                               EQ(B, L(end)))));
  return E(AND(R(require_annulus_connector_valid(s)),
               AND(AND(A(require_axis_aligned(s), p, q),
                       EQ(U(image, prefix), A(require_axis_trace(s), p, q))),
                   AND(U(require_plane_arc(s), c),
                       AND(EQ(A(at, c, ZERO), q), AND(local, IN(p, trace)))))));
}
GET(require_square_fan_arm, "squareFanArmC", 2, square_fan_arm)
static Symbol square_fan_separated(DefinitionState *s) {
  Operations o = operations(s);
  const DefinitionExpr *a = A(require_square_fan_trace(s), R(X), P0(R(Y))),
                       *b = A(require_square_fan_trace(s), R(X), P1(R(Y)));
  return E(AI(AND(IN(B, L(a)), IN(B, L(b))), EQ(B, L(R(o.p0)))));
}
GET(require_square_fan_separated, "squareFanSeparatedC", 2,
    square_fan_separated)
static Symbol square_fan(DefinitionState *s) {
  Operations o = operations(s);
  const DefinitionExpr *a = P0(R(Y)), *b = P0(P1(R(Y))), *c = P1(P1(R(Y)));
  Symbol arm = require_square_fan_arm(s), sep = require_square_fan_separated(s);
  return E(AND(AND(A(arm, R(X), a), AND(A(arm, R(X), b), A(arm, R(X), c))),
               AND(A(sep, R(X), PAIR(a, b)),
                   AND(A(sep, R(X), PAIR(a, c)), A(sep, R(X), PAIR(b, c))))));
}
GET(require_square_fan, "squareFanC", 2, square_fan)
static Symbol ordered_square_fan(DefinitionState *s) {
  Operations o = operations(s);
  Symbol ps = require_square_port_parameters(s),
         half = require_real_half_unit_interval(s), lt = require_real_less(s);
  const DefinitionExpr *a = P0(R(Y)), *b = P0(P1(R(Y))), *c = P1(P1(R(Y))),
                       *params = PAIR(PAIR(P0(R(ps)), a),
                                      PAIR(PAIR(P0(P1(R(ps))), b),
                                           PAIR(P1(P1(R(ps))), c))),
                       *valid = AND(IN(R(o.p0), R(require_complex_set(s))),
                                    AND(U(require_real(s), R(o.p1)),
                                        A(lt, ZERO, R(o.p1))));
  return E(IMP(
      AND(valid, AND(AND(IN(a, R(half)), AND(IN(b, R(half)), IN(c, R(half)))),
                     AND(A(lt, a, b), A(lt, b, c)))),
      A(require_square_fan(s), R(X), params)));
}
JORDAN_LAW("ordered-square-fan",
           "Three ordered contacts admit a disjoint fan with the designated "
           "axial prefixes",
           ordered_square_fan);
static Symbol square_three_arm_fan(DefinitionState *s) {
  Operations o = operations(s);
  Symbol lt = require_real_less(s), at = require_graph_apply(s),
         c = require_annulus_connector(s);
  const DefinitionExpr *a = P0(R(Y)), *b = P0(P1(R(Y))), *d = P1(P1(R(Y))),
                       *boundary =
                           A(require_square_boundary(s), R(o.p0), R(o.p1)),
                       *valid = AND(IN(R(o.p0), R(require_complex_set(s))),
                                    AND(U(require_real(s), R(o.p1)),
                                        A(lt, ZERO, R(o.p1))));
  const DefinitionExpr *ends =
      AND(EQ(A(at, A(c, L(R(X)), P0(B)), ONE), L(a)),
          AND(EQ(A(at, A(c, L(R(X)), P0(P1(B))), ONE), L(b)),
              EQ(A(at, A(c, L(R(X)), P1(P1(B))), ONE), L(d))));
  return E(
      IMP(AND(valid,
              AND(AND(IN(a, boundary), AND(IN(b, boundary), IN(d, boundary))),
                  AND(NOT(EQ(a, b)), AND(NOT(EQ(a, d)), NOT(EQ(b, d)))))),
          EA(A(require_square_fan(s), L(R(X)), B), ends)));
}
JORDAN_LAW("square-three-arm-fan",
           "Every three distinct labelled square-boundary contacts admit a fan "
           "with axial initial segments and no other intersections",
           square_three_arm_fan);

/* Consumer facts for attaching an arm to a trimmed middle. */
static Symbol fan_arm_geometry(DefinitionState *s) {
  Operations o=operations(s);Symbol image=require_curve_image(s),at=require_graph_apply(s);const DefinitionExpr *p=R(o.p0),*prefix=A(require_square_spoke(s),R(X),P0(R(Y))),*q=A(at,prefix,ONE),*c=R(require_annulus_connector(s)),*ps=U(image,prefix),*cs=U(image,c);
  return E(IMP(R(require_square_fan_arm(s)),AND(SUBSET(ps,A(require_open_square(s),p,R(o.p1))),AND(SUBSET(cs,A(require_closed_square(s),p,R(o.p1))),AND(NOT(IN(p,cs)),AND(AND(U(require_plane_compact(s),cs),U(require_plane_connected(s),cs)),AND(AND(IN(q,ps),IN(q,cs)),SUBSET(A(require_intersection(s),ps,cs),U(definition_symbol(s,"set.Singleton"),q)))))))));
}
JORDAN_LAW("square-fan-arm-geometry","An axial fan prefix lies in the open collar; its compact connected connector avoids the center and meets the prefix only at the port",fan_arm_geometry);
