#include "star-surgery.h"
#include "internal.h"
static Symbol three_arc_arms(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), at = require_graph_apply(s),
         image = require_curve_image(s);
  const DefinitionExpr *a = P0(R(X)), *b = P0(P1(R(X))), *c = P1(P1(R(X))),
                       *ai = U(image, a), *bi = U(image, b), *ci = U(image, c),
                       *p = A(at, a, ZERO), *q0 = A(at, a, ONE),
                       *q1 = A(at, b, ONE), *q2 = A(at, c, ONE);
  return E(AND(AND(U(arc, a), AND(U(arc, b), U(arc, c))),
               AND(AND(EQ(A(at, b, ZERO), p), EQ(A(at, c, ZERO), p)),
                   AND(AND(NOT(IN(q1, ai)), NOT(IN(q2, ai))),
                       AND(AND(NOT(IN(q0, bi)), NOT(IN(q2, bi))),
                           AND(NOT(IN(q0, ci)), NOT(IN(q1, ci))))))));
}
GET(require_three_arc_arms, "threeArcArmsC", 1, three_arc_arms)
static Symbol three_arcs_protected_arm(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arms = require_three_arc_arms(s), image = require_curve_image(s),
         at = require_graph_apply(s), join = definition_symbol(s, "set.Union2"),
         inter = require_intersection(s),
         single = definition_symbol(s, "set.Singleton");
  const DefinitionExpr *a = P0(B), *b = P0(P1(B)), *c = P1(P1(B)),
                       *ai = U(image, a), *bi = U(image, b), *ci = U(image, c),
                       *center = A(at, a, ZERO),
                       *total =
                           A(join, U(image, R(X)),
                             A(join, U(image, P0(R(Y))), U(image, P1(R(Y)))));
  return E(
      IMP(U(arms, PAIR(R(X), R(Y))),
          EX(AND(U(arms, B),
                 AND(AND(EQ(A(at, a, ONE), L(A(at, R(X), ONE))),
                         AND(EQ(A(at, b, ONE), L(A(at, P0(R(Y)), ONE))),
                             EQ(A(at, c, ONE), L(A(at, P1(R(Y)), ONE))))),
                     AND(AND(SUBSET(ai, L(total)),
                             AND(SUBSET(bi, L(total)), SUBSET(ci, L(total)))),
                         AND(EQ(A(inter, ai, bi), U(single, center)),
                             EQ(A(inter, ai, ci), U(single, center)))))))));
}
JORDAN_LAW("three-arcs-protected-arm",
           "Move the center of three arms so that the first meets the others "
           "only at their common center",
           three_arcs_protected_arm);
/* Recenter two mutually leaf-avoiding arms at an interior point of the first.
 */
static Symbol two_arcs_recenter(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), at = require_graph_apply(s),
         image = require_curve_image(s),
         join = definition_symbol(s, "set.Union2");
  const DefinitionExpr *f = V0, *g = V1, *p = A(at, f, ZERO),
                       *q = A(at, f, ONE), *r = A(at, g, ONE),
                       *fi = U(image, f), *gi = U(image, g), *a = P0(B),
                       *b = P1(B), *ai = U(image, a), *bi = U(image, b);
  return E(IMP(
      AND(AND(U(arc, f), U(arc, g)),
          AND(EQ(A(at, g, ZERO), p),
              AND(AND(NOT(IN(r, fi)), NOT(IN(q, gi))),
                  AND(IN(R(Y), fi), AND(NOT(EQ(R(Y), p)), NOT(EQ(R(Y), q))))))),
      EX(AND(AND(U(arc, a), U(arc, b)),
             AND(AND(EQ(A(at, a, ZERO), L(R(Y))), EQ(A(at, b, ZERO), L(R(Y)))),
                 AND(AND(EQ(A(at, a, ONE), L(q)), EQ(A(at, b, ONE), L(r))),
                     AND(AND(SUBSET(ai, L(A(join, fi, gi))),
                             SUBSET(bi, L(A(join, fi, gi)))),
                         AND(NOT(IN(L(r), ai)), NOT(IN(L(q), bi))))))))));
}
JORDAN_LAW("two-arcs-recenter",
           "Recenter two mutually leaf-avoiding arms at an interior point of "
           "the first, preserving leaves and containment",
           two_arcs_recenter);

/* A star keeps the three labelled leaves, but need not keep the old center. */
static Symbol three_arc_star(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), at = require_graph_apply(s),
         image = require_curve_image(s), inter = require_intersection(s),
         single = definition_symbol(s, "set.Singleton");
  const DefinitionExpr *a = P0(R(X)), *b = P0(P1(R(X))), *c = P1(P1(R(X))),
                       *p = A(at, a, ZERO), *ai = U(image, a),
                       *bi = U(image, b), *ci = U(image, c);
  return E(AND(
      AND(U(arc, a), AND(U(arc, b), U(arc, c))),
      AND(AND(EQ(A(at, b, ZERO), p), EQ(A(at, c, ZERO), p)),
          AND(AND(NOT(EQ(p, A(at, a, ONE))),
                  AND(NOT(EQ(p, A(at, b, ONE))), NOT(EQ(p, A(at, c, ONE))))),
              AND(EQ(A(inter, ai, bi), U(single, p)),
                  AND(EQ(A(inter, ai, ci), U(single, p)),
                      EQ(A(inter, bi, ci), U(single, p))))))));
}
GET(require_three_arc_star, "threeArcStarC", 1, three_arc_star)

static Symbol disjoint_star_statement(DefinitionState *s, bool protected) {
  Operations o = operations(s);
  Symbol arms = require_three_arc_arms(s), star = require_three_arc_star(s),
         image = require_curve_image(s), at = require_graph_apply(s),
         join = definition_symbol(s, "set.Union2"),
         inter = require_intersection(s),
         single = definition_symbol(s, "set.Singleton");
  const DefinitionExpr *a = P0(B), *b = P0(P1(B)), *c = P1(P1(B)),
                       *ai = U(image, R(X)), *bi = U(image, P0(R(Y))),
                       *ci = U(image, P1(R(Y))), *p = A(at, R(X), ZERO),
                       *total = A(join, ai, A(join, bi, ci)),
                       *premise = U(arms, PAIR(R(X), R(Y)));
  const DefinitionExpr *stronger =
      AND(premise, AND(EQ(A(inter, ai, bi), U(single, p)),
                       EQ(A(inter, ai, ci), U(single, p))));
  if (protected)
    premise = stronger;
  return E(IMP(premise,
               EX(AND(U(star, B),
                      AND(AND(EQ(A(at, a, ONE), L(A(at, R(X), ONE))),
                              AND(EQ(A(at, b, ONE), L(A(at, P0(R(Y)), ONE))),
                                  EQ(A(at, c, ONE), L(A(at, P1(R(Y)), ONE))))),
                          AND(SUBSET(U(image, a), L(total)),
                              AND(SUBSET(U(image, b), L(total)),
                                  SUBSET(U(image, c), L(total)))))))));
}
static Symbol protected_arcs_disjoint_star(DefinitionState *s) {
  return disjoint_star_statement(s, true);
}
JORDAN_LAW("protected-arcs-disjoint-star",
           "Finish star surgery from a protected arm",
           protected_arcs_disjoint_star);
static Symbol three_arcs_disjoint_star(DefinitionState *s) {
  return disjoint_star_statement(s, false);
}
JORDAN_LAW("three-arcs-disjoint-star",
           "Extract three arcs with their labelled leaves and pairwise "
           "singleton intersections",
           three_arcs_disjoint_star);
static Symbol three_arc_star_arms(DefinitionState *s) {
  Operations o=operations(s);
  Symbol star=require_three_arc_star(s),arms=require_three_arc_arms(s);
  return E(IMP(U(star,R(X)),U(arms,R(X))));
}
JORDAN_LAW("three-arc-star-arms","A disjoint star avoids its other labelled leaves",three_arc_star_arms);
