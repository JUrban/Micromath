#include "internal.h"

/* X=(F0,(F1,F2)), Y=z. Endpoints are read from F0. */
static Symbol theta_component_misses_arm(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), at = require_graph_apply(s),
         image = require_curve_image(s), inter = require_intersection(s),
         comp = require_plane_complement(s), closure = require_plane_closure(s),
         component = require_path_component(s), select = require_select(s),
         join = definition_symbol(s, "set.Union2"),
         upair = definition_symbol(s, "set.Upair"),
         disjoint = definition_symbol(s, "set.Disjoint");
  const DefinitionExpr *f = V0, *g = P0(V1), *h = P1(V1),
                       *a = A(at, f, ZERO), *b = A(at, f, ONE),
                       *ends = A(upair, a, b), *fi = U(image, f),
                       *gi = U(image, g), *hi = U(image, h),
                       *outside = U(comp, A(join, fi, A(join, gi, hi))),
                       *closed = U(closure, A(component, R(Y), outside)),
                       *offEnds = NOT(IN(B, L(ends)));
  return E(IMP(
      AND(AND(U(arc, f), AND(U(arc, g), U(arc, h))),
          AND(NOT(EQ(a, b)),
              AND(AND(EQ(A(at, g, ZERO), a), EQ(A(at, g, ONE), b)),
                  AND(AND(EQ(A(at, h, ZERO), a), EQ(A(at, h, ONE), b)),
                      AND(AND(EQ(A(inter, fi, gi), ends),
                              AND(EQ(A(inter, fi, hi), ends),
                                  EQ(A(inter, gi, hi), ends))),
                          IN(R(Y), outside)))))),
      OR(A(disjoint, SELECT(fi, offEnds), closed),
         OR(A(disjoint, SELECT(gi, offEnds), closed),
            A(disjoint, SELECT(hi, offEnds), closed)))));
}
JORDAN_LAW("theta-component-misses-arm",
           "The closure of each complementary path component misses the open trace of a theta arm",
           theta_component_misses_arm);
