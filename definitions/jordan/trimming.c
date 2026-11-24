#include "trimming.h"
#include "first-contact.h"
#include "internal.h"
#include "metric-family.h"
#include "subarcs.h"
static Symbol open_square(DefinitionState *s) {
  Operations o = operations(s);
  Symbol re = require_complex_real_part(s), im = require_complex_imag_part(s),
         sub = require_real_sub(s), add = require_real_add(s),
         rectangle = require_open_rectangle(s);
  return E(A(rectangle,
             PAIR(A(sub, U(re, R(X)), R(Y)), A(add, U(re, R(X)), R(Y))),
             PAIR(A(sub, U(im, R(X)), R(Y)), A(add, U(im, R(X)), R(Y)))));
}
GET(require_open_square, "openSquareC", 2, open_square)
static Symbol square_neighborhood(DefinitionState *s) {
  Operations o = operations(s);
  Symbol open = require_open_square(s), closed = require_closed_square(s),
         op = require_plane_open(s), cl = require_plane_closed(s),
         real = require_real(s), lt = require_real_less(s);
  const DefinitionExpr *u = R(open), *v = R(closed);
  return E(IMP(AND(IN(R(X), R(require_complex_set(s))),
                   AND(U(real, R(Y)), A(lt, ZERO, R(Y)))),
               AND(U(op, u), AND(U(cl, v), AND(IN(R(X), u), SUBSET(u, v))))));
}
JORDAN_LAW("square-neighborhood",
           "A positive square is an open neighborhood of its complex center "
           "inside a closed square",
           square_neighborhood);
/* X=f, Y=((S,U),(T,V)): closed collars and open neighborhoods. */
static Symbol arc_collar_data(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), cl = require_plane_closed(s),
         op = require_plane_open(s), at = require_graph_apply(s),
         on = require_curve_image_on(s), interval = require_real_interval(s),
         disjoint = definition_symbol(s, "set.Disjoint");
  const DefinitionExpr *a = P0(P0(R(Y))), *u = P1(P0(R(Y))), *b = P0(P1(R(Y))),
                       *v = P1(P1(R(Y)));
  const DefinitionExpr *h =
      U(require_real_inv(s), A(require_real_add(s), ONE, ONE));
  return E(AND(
      U(arc, R(X)),
      AND(AND(U(cl, a),
              AND(U(op, u), AND(SUBSET(u, a), IN(A(at, R(X), ZERO), u)))),
          AND(AND(U(cl, b),
                  AND(U(op, v), AND(SUBSET(v, b), IN(A(at, R(X), ONE), v)))),
              AND(A(disjoint, A(on, R(X), A(interval, h, ONE)), a),
                  A(disjoint, A(on, R(X), A(interval, ZERO, h)), b))))));
}
GET(require_arc_collar_data, "arcCollarDataC", 2, arc_collar_data)
static Symbol arc_trim_parameters(DefinitionState *s) {
  Operations o = operations(s);
  Symbol first = require_first_contact_parameter(s),
         rev = require_reversed_curve(s), back = require_unit_reverse(s);
  return E(PAIR(U(back, A(first, U(rev, R(X)), P0(P0(R(Y))))),
                A(first, R(X), P0(P1(R(Y))))));
}
GET(require_arc_trim_parameters, "arcTrimParametersC", 2, arc_trim_parameters)
static Symbol arc_trimmed_middle(DefinitionState *s) {
  return E(A(require_subarc(s), R(X), R(require_arc_trim_parameters(s))));
}
GET(require_arc_trimmed_middle, "arcTrimmedMiddleC", 2, arc_trimmed_middle)
static Symbol arc_trimmed_properties(DefinitionState *s) {
  Operations o = operations(s);
  Symbol params = require_arc_trim_parameters(s),
         middle = require_arc_trimmed_middle(s), at = require_graph_apply(s),
         image = require_curve_image(s), on = require_curve_image_on(s),
         interval = require_real_interval(s), lt = require_real_less(s),
         real = require_real(s), arc = require_plane_arc(s),
         compact = require_plane_compact(s),
         connected = require_plane_connected(s),
         inter = require_intersection(s),
         single = definition_symbol(s, "set.Singleton");
  const DefinitionExpr *a = P0(P0(R(Y))), *u = P1(P0(R(Y))), *b = P0(P1(R(Y))),
                       *v = P1(P1(R(Y))), *lo = P0(R(params)),
                       *hi = P1(R(params)),
                       *h = U(require_real_inv(s),
                              A(require_real_add(s), ONE, ONE)),
                       *p = A(at, R(X), lo), *q = A(at, R(X), hi),
                       *trace = U(image, R(middle));
  const DefinitionExpr *bounds =
      AND(AND(U(real, lo), U(real, hi)),
          AND(A(lt, ZERO, lo),
              AND(A(lt, lo, h), AND(A(lt, h, hi), A(lt, hi, ONE)))));
  const DefinitionExpr *ends =
      AND(AND(IN(p, a), NOT(IN(p, u))), AND(IN(q, b), NOT(IN(q, v))));
  const DefinitionExpr *geometry =
      AND(U(arc, R(middle)), AND(U(compact, trace), U(connected, trace)));
  const DefinitionExpr *values =
      AND(EQ(A(at, R(middle), ZERO), p), EQ(A(at, R(middle), ONE), q));
  const DefinitionExpr *traces =
      AND(EQ(trace, A(on, R(X), A(interval, lo, hi))),
          SUBSET(trace, U(image, R(X))));
  const DefinitionExpr *contacts = AND(EQ(A(inter, trace, a), U(single, p)),
                                       EQ(A(inter, trace, b), U(single, q)));
  return E(AND(bounds,
               AND(ends, AND(geometry, AND(values, AND(traces, contacts))))));
}
GET(require_arc_trimmed_properties, "arcTrimmedPropertiesC", 2,
    arc_trimmed_properties)
static Symbol arc_trimmed_middle_law(DefinitionState *s) {
  Operations o = operations(s);
  return E(
      IMP(R(require_arc_collar_data(s)), R(require_arc_trimmed_properties(s))));
}
JORDAN_LAW("arc-trimmed-middle",
           "Trim an arc between two endpoint collars, with strict parameter "
           "bounds and exact boundary contacts",
           arc_trimmed_middle_law);
