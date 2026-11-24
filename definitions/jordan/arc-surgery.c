#include "arc-surgery.h"
#include "first-contact.h"
#include "internal.h"
#include "subarcs.h"

/* X is oriented from the first closed target towards the second. The two
 * first-contact parameters remain in the term; no arbitrary replacement arc. */
static Symbol arc_between_targets(DefinitionState *s) {
  Operations o = operations(s);
  Symbol first = require_first_contact_arc(s),
         reverse = require_reversed_curve(s);
  return E(
      U(reverse, A(first, U(reverse, A(first, R(X), P1(R(Y)))), P0(R(Y)))));
}
GET(require_arc_between_targets, "arcBetweenTargetsC", 2, arc_between_targets)
/* Exact endpoint contact contract, independent of the construction. */
static Symbol arc_target_contacts(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), image = require_curve_image(s),
         at = require_graph_apply(s), inter = require_intersection(s),
         single = definition_symbol(s, "set.Singleton");
  const DefinitionExpr *k = P0(R(Y)), *l = P1(R(Y)), *im = U(image, R(X)),
                       *p = A(at, R(X), ZERO), *q = A(at, R(X), ONE);
  return E(AND(U(arc, R(X)), AND(AND(IN(p, k), IN(q, l)),
                                 AND(EQ(A(inter, im, k), U(single, p)),
                                     EQ(A(inter, im, l), U(single, q))))));
}
GET(require_arc_target_contacts, "arcTargetContactsC", 2, arc_target_contacts)
static Symbol arc_trim_closed_targets(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), closed = require_plane_closed(s),
         image = require_curve_image(s), at = require_graph_apply(s),
         inter = require_intersection(s),
         disjoint = definition_symbol(s, "set.Disjoint"),
         trim = require_arc_between_targets(s),
         contacts = require_arc_target_contacts(s);
  const DefinitionExpr *k = P0(R(Y)), *l = P1(R(Y)), *im = U(image, R(X));
  return E(IMP(AND(U(arc, R(X)), AND(AND(U(closed, k), U(closed, l)),
                                     AND(AND(IN(A(at, R(X), ZERO), k),
                                             IN(A(at, R(X), ONE), l)),
                                         A(disjoint, A(inter, im, k), l)))),
               AND(A(contacts, R(trim), R(Y)), SUBSET(U(image, R(trim)), im))));
}
JORDAN_LAW("arc-trim-closed-targets",
           "Trim an arc from one closed target to another, retaining only "
           "endpoint contacts",
           arc_trim_closed_targets);
static Symbol arc_between_closed_targets(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), closed = require_plane_closed(s),
         image = require_curve_image(s), at = require_graph_apply(s),
         inter = require_intersection(s),
         disjoint = definition_symbol(s, "set.Disjoint"),
         trim = require_arc_between_targets(s),
         contacts = require_arc_target_contacts(s), sub = require_subarc(s),
         unit = require_real_unit_interval(s);
  const DefinitionExpr *k = P0(R(Y)), *l = P1(R(Y)), *im = U(image, R(X)),
                       *seed = A(sub, L(R(X)), B), *j = A(trim, seed, L(R(Y)));
  return E(IMP(AND(U(arc, R(X)), AND(AND(U(closed, k), U(closed, l)),
                                     AND(AND(NOT(A(disjoint, im, k)),
                                             NOT(A(disjoint, im, l))),
                                         A(disjoint, A(inter, im, k), l)))),
               EX(AND(AND(IN(P0(B), R(unit)), IN(P1(B), R(unit))),
                      AND(NOT(EQ(P0(B), P1(B))),
                          AND(AND(IN(A(at, L(R(X)), P0(B)), L(k)),
                                  IN(A(at, L(R(X)), P1(B)), L(l))),
                              AND(A(contacts, j, L(R(Y))),
                                  SUBSET(U(image, j), L(im)))))))));
}
JORDAN_LAW("arc-between-closed-targets",
           "An arc meeting two closed targets disjoint on its trace has an "
           "oriented restriction with exact endpoint contacts",
           arc_between_closed_targets);
static Symbol two_arcs_join(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), image = require_curve_image(s),
         at = require_graph_apply(s),
         disjoint = definition_symbol(s, "set.Disjoint"),
         join = definition_symbol(s, "set.Union2");
  const DefinitionExpr *p = A(at, R(X), ZERO), *q = A(at, R(Y), ONE),
                       *im = U(image, R(X)), *jm = U(image, R(Y));
  return E(
      IMP(AND(AND(U(arc, R(X)), U(arc, R(Y))),
              AND(NOT(A(disjoint, im, jm)), NOT(EQ(p, q)))),
          EX(AND(U(arc, B),
                 AND(AND(EQ(A(at, B, ZERO), L(p)), EQ(A(at, B, ONE), L(q))),
                     SUBSET(U(image, B), L(A(join, im, jm))))))));
}
JORDAN_LAW("two-arcs-join",
           "Two meeting arcs join their distinct outer endpoints by an arc "
           "inside their union",
           two_arcs_join);

static Symbol arc_split_interior(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), sub = require_subarc(s),
         at = require_graph_apply(s), image = require_curve_image(s),
         inter = require_intersection(s),
         single = definition_symbol(s, "set.Singleton"),
         unit = require_real_unit_interval(s);
  const DefinitionExpr *a = A(sub, R(X), PAIR(R(Y), ZERO)),
                       *b = A(sub, R(X), PAIR(R(Y), ONE)),
                       *p = A(at, R(X), ZERO), *q = A(at, R(X), ONE),
                       *c = A(at, R(X), R(Y)), *ai = U(image, a),
                       *bi = U(image, b), *im = U(image, R(X));
  return E(
      IMP(AND(U(arc, R(X)), AND(IN(R(Y), R(unit)),
                                AND(NOT(EQ(R(Y), ZERO)), NOT(EQ(R(Y), ONE))))),
          AND(AND(U(arc, a), U(arc, b)),
              AND(AND(AND(EQ(A(at, a, ZERO), c), EQ(A(at, a, ONE), p)),
                      AND(EQ(A(at, b, ZERO), c), EQ(A(at, b, ONE), q))),
                  AND(AND(SUBSET(ai, im), SUBSET(bi, im)),
                      AND(AND(NOT(IN(q, ai)), NOT(IN(p, bi))),
                          EQ(A(inter, ai, bi), U(single, c))))))));
}
JORDAN_LAW("arc-split-interior",
           "Cut an arc at an interior parameter into two outward arcs with "
           "exactly one common point",
           arc_split_interior);

static Symbol arc_endpoints_distinct(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), at = require_graph_apply(s);
  return E(IMP(U(arc,R(X)),NOT(EQ(A(at,R(X),ZERO),A(at,R(X),ONE)))));
}
JORDAN_LAW("arc-endpoints-distinct", "An injective arc has distinct endpoints", arc_endpoints_distinct);
