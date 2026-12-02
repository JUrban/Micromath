#include "internal.h"
#include "oriented-lines.h"

static Symbol jordan_arc_outside_ball(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_closed_curve(s), image = require_curve_image(s),
         arc = require_plane_arc(s), ball = require_plane_ball(s),
         real = require_real(s), less = require_real_less(s),
         join = definition_symbol(s, "set.Union2");
  const DefinitionExpr *trace = U(image, R(X)), *p = P0(R(Y)), *r = P1(R(Y));
  const DefinitionExpr *part = U(image, B), *whole = L(trace),
                       *neighborhood = L(A(ball, p, r));
  return E(IMP(AND(U(simple, R(X)), AND(IN(p, trace), AND(U(real, r), A(less, ZERO, r)))),
               EX(AND(U(arc, B), AND(SUBSET(part, whole),
                     SUBSET(whole, A(join, part, neighborhood)))))));
}
JORDAN_LAW("jordan-arc-outside-ball",
           "One simple subarc contains the Jordan trace outside a ball centered on it",
           jordan_arc_outside_ball);

static Symbol jordan_common_boundary(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_closed_curve(s), image = require_curve_image(s),
         complement = require_plane_complement(s), two = require_two_plane_components(s),
         closure = require_plane_closure(s), join = definition_symbol(s, "set.Union2");
  const DefinitionExpr *trace = U(image, R(X)), *u = P0(R(Y)), *v = P1(R(Y));
  return E(IMP(AND(U(simple, R(X)), A(two, U(complement, trace), R(Y))),
               AND(EQ(U(closure, u), A(join, u, trace)),
                   EQ(U(closure, v), A(join, v, trace)))));
}
JORDAN_LAW("jordan-common-boundary",
           "Both supplied complementary components have closure equal to their union with the Jordan trace",
           jordan_common_boundary);

static Symbol plane_segment_in_ball(DefinitionState *s) {
  Operations o = operations(s);
  Symbol ball = require_plane_ball(s), seg = require_plane_segment_curve(s),
         path = require_path_in(s);
  const DefinitionExpr *a = V0, *b = V1, *region = A(ball, P0(R(Y)), P1(R(Y)));
  return E(IMP(AND(AND(IN(a, region), IN(b, region)), NOT(EQ(a, b))),
               A(path, A(seg, a, b), region)));
}
JORDAN_LAW("plane-segment-in-ball", "A straight traversal between distinct points of an open ball stays in the ball",
           plane_segment_in_ball);

static Symbol plane_half_ball_connected(DefinitionState *s) {
  Operations o = operations(s);
  Symbol ball = require_plane_ball(s), left = require_plane_left_side(s),
         conn = require_plane_connected(s), inter = require_intersection(s);
  return E(U(conn, A(inter, A(ball, P0(R(Y)), P1(R(Y))), U(left, R(X)))));
}
JORDAN_LAW("plane-half-ball-connected", "The strict left part of any open ball is connected",
           plane_half_ball_connected);

static Symbol jordan_transverse_statement(DefinitionState *s, bool supplied) {
  Operations o = operations(s);
  Symbol simple = require_simple_closed_curve(s), image = require_curve_image(s),
         complement = require_plane_complement(s), two = require_two_plane_components(s),
         ball = require_plane_ball(s), side = require_plane_side_value(s),
         c = require_complex_set(s), real = require_real(s), less = require_real_less(s),
         joined = require_path_joined(s);
  const DefinitionExpr *f = supplied ? V0 : R(X), *trace = U(image, f),
                       *outside = U(complement, trace), *geometry = P0(R(Y)),
                       *p = P0(geometry), *qr = P1(geometry), *q = P0(qr), *r = P1(qr),
                       *line = PAIR(p, q), *region = A(ball, p, r),
                       *marks = P1(R(Y)), *a = P0(marks), *b = P1(marks),
                       *sa = A(side, line, a), *sb = A(side, line, b);
  const DefinitionExpr *valid = AND(AND(IN(p, R(c)), IN(q, R(c))),
                                    AND(NOT(EQ(p, q)), AND(U(real, r), A(less, ZERO, r))));
  const DefinitionExpr *diameter = AI(IN(B, L(region)),
      EQ(IN(B, L(trace)), EQ(A(side, L(line), B), ZERO)));
  const DefinitionExpr *opposite = OR(AND(A(less, ZERO, sa), A(less, sb, ZERO)),
                                      AND(A(less, sa, ZERO), A(less, ZERO, sb)));
  const DefinitionExpr *curve = supplied ? AND(U(simple, f), A(two, outside, V1)) : U(simple, f);
  return E(IMP(AND(curve, AND(AND(valid, diameter), AND(AND(IN(a, region), IN(b, region)), opposite))),
               NOT(A(joined, marks, outside))));
}
static Symbol jordan_transverse_separation_with_components(DefinitionState *s) {
  return jordan_transverse_statement(s, true);
}
static Symbol jordan_transverse_separation(DefinitionState *s) {
  return jordan_transverse_statement(s, false);
}
JORDAN_LAW("jordan-transverse-separation-with-components",
           "Opposite marked sides of a locally straight Jordan trace cannot be joined, using the supplied components",
           jordan_transverse_separation_with_components);
JORDAN_LAW("jordan-transverse-separation",
           "Opposite marked sides of a locally straight Jordan trace cannot be joined in its complement",
           jordan_transverse_separation);
