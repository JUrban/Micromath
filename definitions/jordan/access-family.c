#include "access-family.h"
#include "accessibility.h"
#include "boundary-windows.h"
#include "definitions/numerals.h"
#include "definitions/rationals.h"
#include "internal.h"
static Symbol pick(DefinitionState *s, Symbol t, unsigned i) {
  Operations o = operations(s);
  return E(i == 0 ? P0(R(t)) : i == 1 ? P0(P1(R(t))) : P1(P1(R(t))));
}
static Symbol conjunction(DefinitionState *s, Symbol *v, unsigned n) {
  if (n == 1)
    return *v;
  Operations o = operations(s);
  Symbol l = conjunction(s, v, n / 2), r = conjunction(s, v + n / 2, n - n / 2);
  return E(AND(R(l), R(r)));
}
static Symbol arc_joined_path_joined(DefinitionState *s) {
  Operations o = operations(s);
  return E(IMP(A(require_arc_joined(s), R(X), R(Y)),
               A(require_path_joined(s), R(X), R(Y))));
}
JORDAN_LAW("arc-joined-path-joined", "Arc joining implies path joining",
           arc_joined_path_joined);
static Symbol curve_outside_prefix_joined(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cont = require_real_complex_continuous(s),
         prefix = require_curve_outside_prefix(s),
         image = require_curve_image(s), comp = require_plane_complement(s),
         at = require_graph_apply(s), joined = require_path_joined(s);
  return E(
      IMP(AND(U(cont, V0), AND(A(prefix, V0, V1), AND(IN(R(Y), U(image, V0)),
                                                      IN(R(Y), U(comp, V1))))),
          A(joined, PAIR(A(at, V0, ZERO), R(Y)), U(comp, V1))));
}
JORDAN_LAW("curve-outside-prefix-joined",
           "Every outside point of a curve with the outside-prefix property is "
           "joined to its start in the complement",
           curve_outside_prefix_joined);
static Symbol outside_prefix_separated(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cont = require_real_complex_continuous(s),
         prefix = require_curve_outside_prefix(s),
         image = require_curve_image(s), inter = require_intersection(s),
         comp = require_plane_complement(s), at = require_graph_apply(s),
         joined = require_path_joined(s);
  return E(IMP(AND(AND(U(cont, V0), U(cont, V1)),
                   AND(AND(A(prefix, V0, R(Y)), A(prefix, V1, R(Y))),
                       NOT(A(joined, PAIR(A(at, V0, ZERO), A(at, V1, ZERO)),
                             U(comp, R(Y)))))),
               SUBSET(A(inter, U(image, V0), U(image, V1)), R(Y))));
}
JORDAN_LAW("outside-prefix-separated",
           "Outside-prefix curves from different complementary path components "
           "intersect only on the boundary",
           outside_prefix_separated);
static Symbol three_complement_points(DefinitionState *s) {
  Operations o = operations(s);
  Symbol comp = require_plane_complement(s), joined = require_path_joined(s),
         p[3], v[6];
  unsigned n = 0;
  for (unsigned i = 0; i < 3; ++i) {
    p[i] = pick(s, Y, i);
    v[n++] = E(IN(R(p[i]), U(comp, R(X))));
  }
  for (unsigned i = 0; i < 3; ++i)
    for (unsigned j = i + 1; j < 3; ++j)
      v[n++] = E(NOT(A(joined, PAIR(R(p[i]), R(p[j])), U(comp, R(X)))));
  return conjunction(s, v, n);
}
GET(require_three_complement_points, "threeComplementPointsC", 2,
    three_complement_points)
static Symbol boundary_access(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), image = require_curve_image(s),
         inter = require_intersection(s);
  const DefinitionExpr *c = V0, *p = P0(V1), *w = P0(P1(V1)),
                       *mark = P1(P1(V1));
  return E(AND(U(require_plane_arc(s), R(Y)),
               AND(AND(EQ(A(at, R(Y), ZERO), p), EQ(A(at, R(Y), ONE), mark)),
                   AND(SUBSET(A(inter, U(image, R(Y)), c), w),
                       A(require_curve_outside_prefix(s), R(Y), c)))));
}
GET(require_boundary_access, "boundaryAccessC", 2, boundary_access)
static Symbol three_component_access(DefinitionState *s) {
  Operations o = operations(s);
  Symbol image = require_curve_image(s), inter = require_intersection(s),
         at = require_graph_apply(s),
         dis = definition_symbol(s, "set.Disjoint"), f = E(V0), points = E(V1),
         c = E(U(image, R(f))),
         windows = E(U(require_closed_curve_windows(s), R(f))),
         two = definition_numeral_u64(s, 2),
         half = definition_term(s, require_rational_div(s), o.one, two);
  Symbol v[66], trace[9];
  unsigned n = 0;
  v[n++] = E(U(require_simple_closed_curve(s), R(f)));
  v[n++] = E(A(require_three_complement_points(s), R(c), R(points)));
  v[n++] = E(A(require_three_boundary_windows(s), R(c), R(windows)));
  for (unsigned i = 0; i < 3; ++i)
    for (unsigned j = 0; j < 3; ++j) {
      Symbol a = pick(s, pick(s, Y, i), j), p = pick(s, points, i),
             w = pick(s, windows, j), wi = E(U(image, R(w))),
             mark = E(A(at, R(w), R(half)));
      trace[3 * i + j] = E(U(image, R(a)));
      v[n++] = E(A(require_boundary_access(s),
                   PAIR(R(c), PAIR(R(p), PAIR(R(wi), R(mark)))), R(a)));
    }
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned d = e + 1; d < 9; ++d)
      if (e / 3 != d / 3)
        v[n++] = E(SUBSET(A(inter, R(trace[e]), R(trace[d])), R(c)));
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned d = e + 1; d < 9; ++d)
      if (e % 3 != d % 3)
        v[n++] = E(A(dis, A(inter, R(trace[e]), R(trace[d])), R(c)));
  return conjunction(s, v, n);
}
GET(require_three_component_access, "threeComponentAccessC", 2,
    three_component_access)
static Symbol three_component_access_family(DefinitionState *s) {
  Operations o = operations(s);
  return E(
      IMP(AND(U(require_simple_closed_curve(s), R(X)),
              A(require_three_complement_points(s),
                U(require_curve_image(s), R(X)), R(Y))),
          EX(A(require_three_component_access(s), PAIR(L(R(X)), L(R(Y))), B))));
}
JORDAN_LAW("three-component-access-family",
           "Nine simultaneous access arcs with boundary-window contacts and "
           "row/column intersection restrictions",
           three_component_access_family);
