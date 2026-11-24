#include "complementary-arcs.h"
#include "internal.h"

/* Y=(p,q). The existential witness is an ordered pair of parametrized arcs,
 * not merely a partition of their traces. */
static Symbol closed_curve_cut_points(DefinitionState *s) {
  Operations o = operations(s);
  Symbol closed = require_simple_closed_curve(s),
         image = require_curve_image(s), decomp = require_arc_decomposition(s),
         at = require_graph_apply(s);
  const DefinitionExpr *trace = U(image, R(X)), *p = P0(R(Y)), *q = P1(R(Y));
  return E(IMP(
      AND(U(closed, R(X)), AND(AND(IN(p, trace), IN(q, trace)), NOT(EQ(p, q)))),
      EX(AND(A(decomp, L(trace), B),
             AND(EQ(A(at, P0(B), ZERO), L(p)), EQ(A(at, P0(B), ONE), L(q)))))));
}
JORDAN_LAW("closed-curve-cut-points",
           "Distinct boundary points cut a simple closed curve into two "
           "complementary oriented arcs",
           closed_curve_cut_points);

#include "boundary-windows.h"
#include "definitions/numerals.h"
#include "definitions/rationals.h"
#include "subarcs.h"
/* Reduced rational constants keep comparison and printing canonical. */
static Symbol fraction(DefinitionState *s, unsigned n, unsigned d) {
  while (!(n & 1u) && !(d & 1u)) {
    n /= 2;
    d /= 2;
  }
  Symbol a = definition_numeral_u64(s, n), b = definition_numeral_u64(s, d);
  return definition_term(s, require_rational_div(s), a, b);
}
static Symbol closed_curve_windows(DefinitionState *s) {
  Operations o = operations(s);
  Symbol sub = require_subarc(s), arcs[3];
  for (unsigned i = 0; i < 3; ++i) {
    Symbol a = fraction(s, 2 * i + 1, 8), b = fraction(s, 2 * i + 2, 8);
    arcs[i] = E(A(sub, R(X), PAIR(R(a), R(b))));
  }
  return E(PAIR(R(arcs[0]), PAIR(R(arcs[1]), R(arcs[2]))));
}
GET(require_closed_curve_windows, "closedCurveWindowsC", 1,
    closed_curve_windows)
static Symbol three_boundary_windows(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), image = require_curve_image(s),
         at = require_graph_apply(s), h = fraction(s, 1, 2),
         disjoint = definition_symbol(s, "set.Disjoint");
  Symbol curves[] = {E(P0(R(Y))), E(P0(P1(R(Y)))), E(P1(P1(R(Y))))}, traces[3],
         marks[3], facts[3];
  for (unsigned i = 0; i < 3; ++i) {
    traces[i] = E(U(image, R(curves[i])));
    marks[i] = E(A(at, R(curves[i]), R(h)));
    facts[i] = E(AND(U(arc, R(curves[i])), AND(SUBSET(R(traces[i]), R(X)),
                                               IN(R(marks[i]), R(traces[i])))));
  }
  const DefinitionExpr *separate =
      AND(A(disjoint, R(traces[0]), R(traces[1])),
          AND(A(disjoint, R(traces[0]), R(traces[2])),
              A(disjoint, R(traces[1]), R(traces[2]))));
  const DefinitionExpr *distinct = AND(NOT(EQ(R(marks[0]), R(marks[1]))),
                                       AND(NOT(EQ(R(marks[0]), R(marks[2]))),
                                           NOT(EQ(R(marks[1]), R(marks[2])))));
  const DefinitionExpr *interior =
      AND(IN(R(h), R(require_real_unit_interval(s))),
          AND(NOT(EQ(R(h), ZERO)), NOT(EQ(R(h), ONE))));
  return E(AND(interior, AND(AND(R(facts[0]), AND(R(facts[1]), R(facts[2]))),
                             AND(separate, distinct))));
}
GET(require_three_boundary_windows, "threeBoundaryWindowsC", 2,
    three_boundary_windows)
static Symbol closed_curve_three_windows(DefinitionState *s) {
  Operations o = operations(s);
  return E(
      IMP(U(require_simple_closed_curve(s), R(X)),
          A(require_three_boundary_windows(s), U(require_curve_image(s), R(X)),
            U(require_closed_curve_windows(s), R(X)))));
}
JORDAN_LAW("closed-curve-three-windows",
           "Three explicit disjoint boundary arcs with distinct marked "
           "interior points",
           closed_curve_three_windows);
