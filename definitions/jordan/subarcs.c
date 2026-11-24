#include "subarcs.h"
#include "internal.h"

/* Orient an increasing affine restriction by reversing when necessary. */
static Symbol parameter_span(DefinitionState *s) {
  Operations o = operations(s);
  Symbol lt = require_real_less(s), interval = require_real_interval(s);
  return E(
      ITE(A(lt, R(X), R(Y)), A(interval, R(X), R(Y)), A(interval, R(Y), R(X))));
}
GET(require_parameter_span, "parameterSpan", 2, parameter_span)
static Symbol subarc(DefinitionState *s) {
  Operations o = operations(s);
  Symbol lt = require_real_less(s), compose = require_compose_curve(s),
         segment = require_segment_parameter(s),
         reverse = require_reversed_curve(s);
  return E(ITE(A(lt, P0(R(Y)), P1(R(Y))),
               A(compose, R(X), A(segment, P0(R(Y)), P1(R(Y)))),
               U(reverse, A(compose, R(X), A(segment, P1(R(Y)), P0(R(Y)))))));
}
GET(require_subarc, "subarcC", 2, subarc)
static Symbol interval_arc(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cont = require_real_complex_continuous(s),
         inj = require_graph_injective_on(s),
         interval = require_real_interval(s), lt = require_real_less(s),
         arc = require_plane_arc(s), compose = require_compose_curve(s),
         segment = require_segment_parameter(s);
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y));
  return E(
      IMP(AND(U(cont, R(X)), AND(A(inj, R(X), A(interval, a, b)), A(lt, a, b))),
          U(arc, A(compose, R(X), A(segment, a, b)))));
}
JORDAN_LAW("interval-arc",
           "A continuous graph injective on an increasing interval has an "
           "affine arc parametrization",
           interval_arc);
static Symbol subarc_endpoints(DefinitionState *s) {
  Operations o = operations(s);
  Symbol sub = require_subarc(s), apply = require_graph_apply(s),
         real = require_real(s);
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y)),
                       *curve = A(sub, R(X), R(Y));
  return E(IMP(AND(U(real, a), U(real, b)),
               AND(EQ(A(apply, curve, ZERO), A(apply, R(X), a)),
                   EQ(A(apply, curve, ONE), A(apply, R(X), b)))));
}
JORDAN_LAW("subarc-endpoints",
           "A subarc has the requested endpoints in either orientation",
           subarc_endpoints);
static Symbol subarc_image(DefinitionState *s) {
  Operations o = operations(s);
  Symbol sub = require_subarc(s), span = require_parameter_span(s),
         image = require_curve_image(s), on = require_curve_image_on(s);
  return E(EQ(U(image, A(sub, R(X), R(Y))),
              A(on, R(X), A(span, P0(R(Y)), P1(R(Y))))));
}
JORDAN_LAW(
    "subarc-image",
    "The exact subarc image is the image of its unoriented parameter span",
    subarc_image);
static Symbol arc_subarc(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), sub = require_subarc(s),
         unit = require_real_unit_interval(s), lt = require_real_less(s);
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y));
  return E(IMP(AND(U(arc, R(X)), AND(AND(IN(a, R(unit)), IN(b, R(unit))),
                                     OR(A(lt, a, b), A(lt, b, a)))),
               U(arc, A(sub, R(X), R(Y)))));
}
JORDAN_LAW("arc-subarc",
           "Restricting an arc between distinct unit parameters produces an "
           "arc in either orientation",
           arc_subarc);
/* A reusable image restriction law; no continuity is required. */
static Symbol curve_image_delete_pair(DefinitionState *s) {
  Operations o = operations(s);
  Symbol inj = require_graph_injective_on(s), apply = require_graph_apply(s),
         on = require_curve_image_on(s), select = require_select(s),
         upair = definition_symbol(s, "set.Upair");
  const DefinitionExpr *f = V0, *domain = V1, *a = P0(R(Y)), *b = P1(R(Y)),
                       *ends = A(upair, a, b),
                       *values = A(upair, A(apply, f, a), A(apply, f, b));
  return E(IMP(AND(A(inj, f, domain), AND(IN(a, domain), IN(b, domain))),
               EQ(A(on, f, SELECT(domain, NOT(IN(B, L(ends))))),
                  SELECT(A(on, f, domain), NOT(IN(B, L(values)))))));
}
JORDAN_LAW("curve-image-delete-pair",
           "An injective graph commutes with deleting two domain points from "
           "its image",
           curve_image_delete_pair);
static Symbol subarc_interior_image(DefinitionState *s) {
  Operations o = operations(s);
  Symbol sub = require_subarc(s), span = require_parameter_span(s),
         image = require_curve_image(s), on = require_curve_image_on(s),
         apply = require_graph_apply(s), real = require_real(s),
         inj = require_graph_injective_on(s), select = require_select(s),
         upair = definition_symbol(s, "set.Upair");
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y)), *domain = A(span, a, b),
                       *curve = A(sub, R(X), R(Y)),
                       *ends = A(upair, A(apply, curve, ZERO),
                                 A(apply, curve, ONE));
  return E(IMP(AND(AND(U(real, a), U(real, b)), A(inj, R(X), domain)),
               EQ(SELECT(U(image, curve), NOT(IN(B, L(ends)))),
                  A(on, R(X), SELECT(domain, NOT(IN(B, L(A(upair, a, b)))))))));
}
JORDAN_LAW("subarc-interior-image",
           "Deleting the subarc endpoints gives exactly the image of the "
           "endpoint-deleted parameter span",
           subarc_interior_image);
/* For 0 <= a < b < 1, the complementary direction goes b -> 1=0 -> a.
 * At a=0 omit the degenerate final piece, which would destroy injectivity. */
static Symbol wrapped_subarc(DefinitionState *s) {
  Operations o = operations(s);
  Symbol sub = require_subarc(s), concat = require_concat_curve(s);
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y)),
                       *tail = A(sub, R(X), PAIR(b, ONE)),
                       *head = A(sub, R(X), PAIR(ZERO, a));
  return E(ITE(EQ(a, ZERO), tail, A(concat, tail, head)));
}
GET(require_wrapped_subarc, "wrappedSubarcC", 2, wrapped_subarc)
static Symbol parameter_span_endpoints(DefinitionState *s) {
  Operations o = operations(s);
  Symbol real = require_real(s), span = require_parameter_span(s);
  return E(IMP(AND(U(real, R(X)), U(real, R(Y))),
               AND(IN(R(X), R(span)), IN(R(Y), R(span)))));
}
JORDAN_LAW("parameter-span-endpoints",
           "Real endpoints belong to their unoriented parameter span",
           parameter_span_endpoints);
static Symbol closed_curve_parameter_equality(DefinitionState *s) {
  Operations o = operations(s);
  Symbol closed = require_simple_closed_curve(s),
         unit = require_real_unit_interval(s), apply = require_graph_apply(s);
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y));
  return E(
      IMP(AND(U(closed, R(X)), AND(AND(IN(a, R(unit)), IN(b, R(unit))),
                                   EQ(A(apply, R(X), a), A(apply, R(X), b)))),
          OR(EQ(a, b),
             OR(AND(EQ(a, ZERO), EQ(b, ONE)), AND(EQ(a, ONE), EQ(b, ZERO))))));
}
JORDAN_LAW("closed-curve-parameter-equality",
           "Unit parameters of a simple closed curve agree unless they are its "
           "two seam endpoints",
           closed_curve_parameter_equality);
static Symbol closed_interval_arc(DefinitionState *s) {
  Operations o = operations(s);
  Symbol closed = require_simple_closed_curve(s),
         unit = require_real_unit_interval(s), lt = require_real_less(s),
         arc = require_plane_arc(s), sub = require_subarc(s);
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y));
  return E(IMP(AND(U(closed, R(X)),
                   AND(AND(IN(a, R(unit)), IN(b, R(unit))),
                       AND(A(lt, a, b), OR(A(lt, ZERO, a), A(lt, b, ONE))))),
               U(arc, A(sub, R(X), R(Y)))));
}
JORDAN_LAW(
    "closed-interval-arc",
    "A proper increasing parameter interval of a simple closed curve is an arc",
    closed_interval_arc);
static Symbol wrapped_parameter_span(DefinitionState *s) {
  Operations o = operations(s);
  Symbol interval = require_real_interval(s),
         join = definition_symbol(s, "set.Union2");
  return E(ITE(EQ(R(X), ZERO), A(interval, R(Y), ONE),
               A(join, A(interval, R(Y), ONE), A(interval, ZERO, R(X)))));
}
GET(require_wrapped_parameter_span, "wrappedParameterSpan", 2,
    wrapped_parameter_span)
static Symbol wrapped_subarc_properties(DefinitionState *s) {
  Operations o = operations(s);
  Symbol closed = require_simple_closed_curve(s),
         half = require_real_half_unit_interval(s), lt = require_real_less(s),
         arc = require_plane_arc(s), wrap = require_wrapped_subarc(s),
         span = require_wrapped_parameter_span(s),
         apply = require_graph_apply(s), image = require_curve_image(s),
         on = require_curve_image_on(s);
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y)),
                       *curve = A(wrap, R(X), R(Y));
  const DefinitionExpr *ends = AND(EQ(A(apply, curve, ZERO), A(apply, R(X), b)),
                                   EQ(A(apply, curve, ONE), A(apply, R(X), a)));
  return E(IMP(AND(U(closed, R(X)),
                   AND(AND(IN(a, R(half)), IN(b, R(half))), A(lt, a, b))),
               AND(U(arc, curve), AND(ends, EQ(U(image, curve),
                                               A(on, R(X), A(span, a, b)))))));
}
JORDAN_LAW("closed-wrapped-subarc",
           "The seam-crossing complementary direction is a simple arc with "
           "exact endpoints and parameter image",
           wrapped_subarc_properties);
