#include "annulus.h"
#include "internal.h"
#include "square-boundary.h"
/* X=(center,scale), Y=point. Coordinate arithmetic is exactly the real
 * homothety p+r*z, with the library's normalizations outside its types. */
static Symbol plane_similarity(DefinitionState *s) {
  Operations o = operations(s);
  Symbol re = require_complex_real_part(s), im = require_complex_imag_part(s),
         add = require_real_add(s), mul = require_real_mul(s),
         pair = require_complex_pair(s);
  return E(A(pair, A(add, U(re, R(o.p0)), A(mul, R(o.p1), U(re, R(Y)))),
             A(add, U(im, R(o.p0)), A(mul, R(o.p1), U(im, R(Y))))));
}
GET(require_plane_similarity, "planeSimilarityC", 2, plane_similarity)
static Symbol maximum_scale(DefinitionState *s) {
  Operations o = operations(s);
  Symbol le = require_real_le(s), mul = require_real_mul(s),
         max = require_real_max(s);
  return E(IMP(A(le, ZERO, R(Y)),
               EQ(A(max, A(mul, R(o.p0), R(Y)), A(mul, R(o.p1), R(Y))),
                  A(mul, A(max, R(o.p0), R(o.p1)), R(Y)))));
}
JORDAN_LAW("maximum-nonnegative-scale", "Nonnegative scaling preserves maximum",
           maximum_scale);
static Symbol absolute_scale(DefinitionState *s) {
  Operations o = operations(s);
  Symbol le = require_real_le(s), mul = require_real_mul(s),
         abs = require_real_abs(s);
  return E(IMP(A(le, ZERO, R(Y)),
               EQ(U(abs, A(mul, R(X), R(Y))), A(mul, U(abs, R(X)), R(Y)))));
}
JORDAN_LAW("absolute-nonnegative-scale",
           "Absolute value is homogeneous for nonnegative scalars",
           absolute_scale);
static Symbol similarity_distance(DefinitionState *s) {
  Operations o = operations(s);
  Symbol le = require_real_le(s), mul = require_real_mul(s),
         d = require_plane_distance(s), h = require_plane_similarity(s);
  return E(IMP(A(le, ZERO, R(o.p1)),
               EQ(A(d, A(h, R(X), P0(R(Y))), A(h, R(X), P1(R(Y)))),
                  A(mul, R(o.p1), A(d, P0(R(Y)), P1(R(Y)))))));
}
JORDAN_LAW("plane-similarity-distance",
           "Sup distance is homogeneous under a nonnegative real homothety",
           similarity_distance);
static Symbol similarity_radius(DefinitionState *s) {
  Operations o = operations(s);
  Symbol le = require_real_le(s), mul = require_real_mul(s),
         d = require_plane_distance(s), h = require_plane_similarity(s);
  return E(IMP(A(le, ZERO, R(o.p1)), EQ(A(d, A(h, R(X), R(Y)), R(o.p0)),
                                        A(mul, R(o.p1), A(d, R(Y), ZERO)))));
}
JORDAN_LAW("plane-similarity-radius",
           "Distance of a scaled point from its translated center",
           similarity_radius);
static Symbol annulus_radius(DefinitionState *s) {
  Operations o = operations(s);
  Symbol mul = require_real_mul(s), inv = require_real_inv(s),
         add = require_real_add(s), segment = require_segment_parameter(s),
         at = require_graph_apply(s);
  const DefinitionExpr *half = U(inv, A(add, ONE, ONE));
  return E(A(at, A(segment, A(mul, R(X), half), R(X)), R(Y)));
}
GET(require_annulus_radius, "annulusRadiusR", 2, annulus_radius)
static Symbol connector(DefinitionState *s) {
  Operations o = operations(s);
  Symbol seg = require_segment_parameter(s),
         loop = require_square_boundary_loop(s),
         scale = require_scaled_curve(s), compose = require_compose_curve(s),
         clamp = require_clamped_curve(s), mul = require_real_mul(s),
         add = require_real_add(s), inv = require_real_inv(s);
  const DefinitionExpr *half = U(inv, A(add, ONE, ONE));
  const DefinitionExpr *radius = A(seg, A(mul, R(o.p1), half), R(o.p1));
  const DefinitionExpr *angle = A(seg, P0(R(Y)), P1(R(Y)));
  return E(U(clamp, A(scale, PAIR(R(o.p0), radius),
                      A(compose, A(loop, ZERO, ONE), angle))));
}
GET(require_annulus_connector, "annulusConnectorC", 2, connector)
static Symbol connector_valid(DefinitionState *s) {
  Operations o = operations(s);
  Symbol real = require_real(s), lt = require_real_less(s),
         half = require_real_half_unit_interval(s);
  return E(AND(AND(IN(R(o.p0), R(require_complex_set(s))),
                   AND(U(real, R(o.p1)), A(lt, ZERO, R(o.p1)))),
               AND(IN(P0(R(Y)), R(half)), IN(P1(R(Y)), R(half)))));
}
GET(require_annulus_connector_valid, "annulusConnectorValidC", 2,
    connector_valid)
static Symbol connector_disjoint(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_annulus_connector_valid(s),
         curve = require_annulus_connector(s), image = require_curve_image(s),
         lt = require_real_less(s),
         disjoint = definition_symbol(s, "set.Disjoint");
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y));
  return E(IMP(
      AND(AND(A(valid, R(X), a), A(valid, R(X), b)),
          AND(A(lt, P0(a), P0(b)), A(lt, P1(a), P1(b)))),
      A(disjoint, U(image, A(curve, R(X), a)), U(image, A(curve, R(X), b)))));
}
JORDAN_LAW(
    "square-annulus-connectors",
    "Two equally ordered square-annulus connectors have disjoint full traces",
    connector_disjoint);
static Symbol segment_half_range(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), seg = require_segment_parameter(s),
         half = require_real_half_unit_interval(s),
         unit = require_real_unit_interval(s);
  return E(IMP(
      AND(AND(IN(R(o.p0), R(half)), IN(R(o.p1), R(half))), IN(R(Y), R(unit))),
      IN(A(at, A(seg, R(o.p0), R(o.p1)), R(Y)), R(half))));
}
JORDAN_LAW(
    "segment-half-range",
    "Interpolation between two half-open unit parameters stays before the seam",
    segment_half_range);
static Symbol connector_radius(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_annulus_connector_valid(s),
         curve = require_annulus_connector(s), at = require_graph_apply(s),
         distance = require_plane_distance(s),
         radius = require_annulus_radius(s),
         unit = require_real_unit_interval(s);
  return E(
      IMP(AND(A(valid, R(o.p0), R(o.p1)), IN(R(Y), R(unit))),
          EQ(A(distance, A(at, A(curve, R(o.p0), R(o.p1)), R(Y)), P0(R(o.p0))),
             A(radius, P1(R(o.p0)), R(Y)))));
}
JORDAN_LAW("annulus-connector-radius",
           "An annulus connector has the prescribed increasing radius at every "
           "unit parameter",
           connector_radius);
static Symbol connector_endpoints(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_annulus_connector_valid(s),
         curve = require_annulus_connector(s), at = require_graph_apply(s),
         mul = require_real_mul(s), inv = require_real_inv(s),
         add = require_real_add(s), h = require_plane_similarity(s),
         b = require_square_boundary_loop(s);
  const DefinitionExpr *f = R(curve), *base = A(b, ZERO, ONE);
  return E(
      IMP(R(valid),
          AND(EQ(A(at, f, ZERO),
                 A(h, PAIR(R(o.p0), A(mul, R(o.p1), U(inv, A(add, ONE, ONE)))),
                   A(at, base, P0(R(Y))))),
              EQ(A(at, f, ONE), A(h, R(X), A(at, base, P1(R(Y))))))));
}
JORDAN_LAW(
    "annulus-connector-endpoints",
    "Connector endpoints are the selected inner and outer boundary points",
    connector_endpoints);
static Symbol connector_injective(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_annulus_connector_valid(s),
         curve = require_annulus_connector(s),
         inject = require_graph_injective_on(s),
         unit = require_real_unit_interval(s);
  return E(IMP(R(valid), A(inject, R(curve), R(unit))));
}
JORDAN_LAW("annulus-connector-injective",
           "Strict radial growth makes a connector injective on the whole unit "
           "interval",
           connector_injective);
static Symbol connector_arc(DefinitionState *s) {
  Operations o = operations(s);
  return E(IMP(R(require_annulus_connector_valid(s)),
               U(require_plane_arc(s), R(require_annulus_connector(s)))));
}
JORDAN_LAW("annulus-connector-arc",
           "The clamped connector is a continuous simple arc", connector_arc);
static Symbol segment_ordered(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), seg = require_segment_parameter(s),
         lt = require_real_less(s), unit = require_real_unit_interval(s);
  const DefinitionExpr *a = R(o.p0), *b = R(o.p1);
  return E(
      IMP(AND(AND(A(lt, P0(a), P0(b)), A(lt, P1(a), P1(b))), IN(R(Y), R(unit))),
          A(lt, A(at, A(seg, P0(a), P1(a)), R(Y)),
            A(at, A(seg, P0(b), P1(b)), R(Y)))));
}
JORDAN_LAW("segment-parameter-ordered",
           "Strictly ordered endpoint pairs have strictly ordered interpolated "
           "values at every unit parameter",
           segment_ordered);
static Symbol similarity_injective(DefinitionState *s) {
  Operations o = operations(s);
  Symbol lt = require_real_less(s), h = require_plane_similarity(s),
         to = require_to_cpx(s);
  return E(IMP(
      AND(A(lt, ZERO, R(o.p1)), EQ(A(h, R(X), P0(R(Y))), A(h, R(X), P1(R(Y))))),
      EQ(U(to, P0(R(Y))), U(to, P1(R(Y))))));
}
JORDAN_LAW("plane-similarity-injective",
           "Positive real homotheties separate normalized complex points",
           similarity_injective);
static Symbol similarity_mixed_bound(DefinitionState *s) {
  Operations o = operations(s);
  Symbol h = require_plane_similarity(s), d = require_plane_distance(s),
         le = require_real_le(s), add = require_real_add(s),
         mul = require_real_mul(s), sub = require_real_sub(s),
         abs = require_real_abs(s);
  const DefinitionExpr *p = P0(R(o.p0)), *a = P1(R(o.p0)), *b = R(o.p1),
                       *z = P0(R(Y)), *w = P1(R(Y));
  return E(A(le, A(d, A(h, R(o.p0), z), A(h, PAIR(p, b), w)),
             A(add, A(mul, U(abs, A(sub, a, b)), A(d, z, ZERO)),
               A(mul, U(abs, b), A(d, z, w)))));
}
JORDAN_LAW("plane-similarity-mixed-bound",
           "Changing a real scale and a complex argument has the standard "
           "product-continuity bound",
           similarity_mixed_bound);
static Symbol scaled_curve(DefinitionState *s) {
  Operations o = operations(s);
  Symbol h = require_plane_similarity(s), at = require_graph_apply(s),
         graph = require_function_graph(s), reals = require_real_set(s);
  return E(A(graph, R(reals),
             A(h, PAIR(L(R(o.p0)), A(at, L(R(o.p1)), B)), A(at, L(R(Y)), B))));
}
GET(require_scaled_curve, "scaledCurveC", 2, scaled_curve)
static Symbol scaled_curve_value(DefinitionState *s) {
  Operations o = operations(s);
  Symbol h = require_plane_similarity(s), curve = require_scaled_curve(s),
         at = require_graph_apply(s), real = require_real(s);
  const DefinitionExpr *data = R(o.p0), *f = P1(data), *p = P0(data),
                       *q = R(o.p1);
  return E(
      IMP(U(real, R(Y)), EQ(A(at, A(curve, data, q), R(Y)),
                            A(h, PAIR(p, A(at, f, R(Y))), A(at, q, R(Y))))));
}
JORDAN_LAW("scaled-curve-value",
           "Evaluation of pointwise real scaling and translation of a curve",
           scaled_curve_value);
static Symbol scaled_curve_map(DefinitionState *s) {
  Symbol map = require_real_complex_map(s), curve = require_scaled_curve(s);
  return E(U(map, R(curve)));
}
JORDAN_LAW(
    "scaled-curve-map",
    "Pointwise similarity defines a real-to-complex map even on untyped inputs",
    scaled_curve_map);
static Symbol continuous_scaled_unit_curve(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cont = require_real_complex_continuous(s),
         rr = require_real_continuous(s), curve = require_scaled_curve(s),
         real = require_real(s), at = require_graph_apply(s),
         d = require_plane_distance(s), le = require_real_le(s);
  return E(IMP(AND(AND(U(rr, R(o.p1)), U(cont, R(Y))),
                   AI(U(real, B), A(le, A(d, A(at, L(R(Y)), B), ZERO), ONE))),
               U(cont, R(curve))));
}
JORDAN_LAW("continuous-scaled-unit-curve",
           "A continuous real scale times a continuous unit-bounded complex "
           "curve is continuous",
           continuous_scaled_unit_curve);
static Symbol unit_square_global_radius(DefinitionState *s) {
  Operations o = operations(s);
  Symbol real = require_real(s), d = require_plane_distance(s),
         at = require_graph_apply(s), loop = require_square_boundary_loop(s);
  return E(
      IMP(U(real, R(X)), EQ(A(d, A(at, A(loop, ZERO, ONE), R(X)), ZERO), ONE)));
}
JORDAN_LAW(
    "unit-square-global-radius",
    "Endpoint extension keeps every real parameter on the unit square boundary",
    unit_square_global_radius);

static Symbol connector_interior(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_annulus_connector_valid(s),
         curve = require_annulus_connector(s), at = require_graph_apply(s),
         d = require_plane_distance(s), lt = require_real_less(s),
         mul = require_real_mul(s), inv = require_real_inv(s),
         add = require_real_add(s);
  const DefinitionExpr *g = R(o.p0), *ends = R(o.p1), *t = R(Y),
                       *radius = A(d, A(at, A(curve, g, ends), t), P0(g));
  return E(
      IMP(AND(A(valid, g, ends), AND(IN(t, R(require_real_unit_interval(s))),
                                     AND(A(lt, ZERO, t), A(lt, t, ONE)))),
          AND(A(lt, A(mul, P1(g), U(inv, A(add, ONE, ONE))), radius),
              A(lt, radius, P1(g)))));
}
JORDAN_LAW(
    "annulus-connector-interior",
    "Interior connector points lie strictly between the two square boundaries",
    connector_interior);
static Symbol radius_formula(DefinitionState *s) {
  Operations o = operations(s);
  Symbol mul = require_real_mul(s), add = require_real_add(s),
         inv = require_real_inv(s), real = require_real(s);
  return E(IMP(
      AND(U(real, R(X)), U(real, R(Y))),
      EQ(R(require_annulus_radius(s)),
         A(mul, A(mul, R(X), A(add, ONE, R(Y))), U(inv, A(add, ONE, ONE))))));
}
JORDAN_LAW("annulus-radius-formula", "The affine annulus radius is r(1+t)/2",
           radius_formula);
