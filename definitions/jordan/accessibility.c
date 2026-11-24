#include "accessibility.h"
#include "internal.h"
#include "subarcs.h"
static Symbol curve_outside_prefix(DefinitionState *s) {
  Operations o = operations(s);
  Symbol unit = require_real_unit_interval(s), le = require_real_le(s),
         apply = require_graph_apply(s);
  const DefinitionExpr *u = P0(B), *v = P1(B);
  return E(AI(AND(AND(IN(u, R(unit)), IN(v, R(unit))),
                  AND(A(le, u, v), NOT(IN(A(apply, L(R(X)), v), L(R(Y)))))),
              NOT(IN(A(apply, L(R(X)), u), L(R(Y))))));
}
GET(require_curve_outside_prefix, "curveOutsidePrefix", 2, curve_outside_prefix)
static Symbol arc_terminal_prefix(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), image = require_curve_image(s),
         apply = require_graph_apply(s), inter = require_intersection(s),
         single = definition_symbol(s, "set.Singleton"),
         prefix = require_curve_outside_prefix(s);
  return E(IMP(AND(U(arc, R(X)), SUBSET(A(inter, U(image, R(X)), R(Y)),
                                        U(single, A(apply, R(X), ONE)))),
               A(prefix, R(X), R(Y))));
}
JORDAN_LAW("arc-terminal-prefix",
           "An arc meeting a boundary only at its final endpoint has the "
           "outside-prefix property",
           arc_terminal_prefix);
static Symbol concat_boundary_prefix(DefinitionState *s) {
  Operations o = operations(s);
  Symbol prefix = require_curve_outside_prefix(s),
         image = require_curve_image(s), concat = require_concat_curve(s);
  return E(IMP(AND(A(prefix, V0, R(Y)), SUBSET(U(image, V1), R(Y))),
               A(prefix, A(concat, V0, V1), R(Y))));
}
JORDAN_LAW(
    "concat-boundary-prefix",
    "Appending a curve in the boundary preserves the outside-prefix property",
    concat_boundary_prefix);
static Symbol subarc_contained(DefinitionState *s) {
  Operations o = operations(s);
  Symbol unit = require_real_unit_interval(s), image = require_curve_image(s),
         sub = require_subarc(s);
  return E(IMP(AND(IN(P0(R(Y)), R(unit)), IN(P1(R(Y)), R(unit))),
               SUBSET(U(image, A(sub, R(X), R(Y))), U(image, R(X)))));
}
JORDAN_LAW("subarc-contained",
           "A restriction between unit parameters has image in the original "
           "curve, in either orientation",
           subarc_contained);
static Symbol arc_follow_boundary_statement(DefinitionState *s, bool contained) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), image = require_curve_image(s),
         apply = require_graph_apply(s), inter = require_intersection(s),
         single = definition_symbol(s, "set.Singleton"),
         prefix = require_curve_outside_prefix(s);
  const DefinitionExpr *e = V0, *a = V1, *c = P0(R(Y)), *x = P1(R(Y)),
                       *end = A(apply, e, ONE), *ai = U(image, a);
  const DefinitionExpr *given =
      AND(AND(U(arc, e), U(arc, a)),
          AND(SUBSET(ai, c),
              AND(IN(end, ai), AND(IN(x, ai), SUBSET(A(inter, U(image, e), c),
                                                     U(single, end))))));
  const DefinitionExpr *result = AND(
      U(arc, B),
      AND(AND(EQ(A(apply, B, ZERO), L(A(apply, e, ZERO))),
              EQ(A(apply, B, ONE), L(x))),
          AND(SUBSET(A(inter, U(image, B), L(c)), L(ai)), A(prefix, B, L(c)))));
  if (contained) {
    Symbol join = definition_symbol(s, "set.Union2");
    return E(IMP(given, EX(AND(result, SUBSET(U(image, B),
                                              L(A(join, U(image, e), ai)))))));
  }
  return E(IMP(given, EX(result)));
}
static Symbol arc_follow_boundary(DefinitionState *s) {
  return arc_follow_boundary_statement(s, false);
}
static Symbol arc_follow_boundary_contained(DefinitionState *s) {
  return arc_follow_boundary_statement(s, true);
}
JORDAN_LAW("arc-follow-boundary-contained",
           "Extend a single-contact arc along another arc, keeping its trace "
           "in their union",
           arc_follow_boundary_contained);

JORDAN_LAW("arc-follow-boundary",
           "Extend a single-contact incoming arc along a simple boundary arc "
           "while preserving the outside-prefix property",
           arc_follow_boundary);
