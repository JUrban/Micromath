#include "access-splitting.h"
#include "access-family.h"
#include "accessibility.h"
#include "arc-surgery.h"
#include "internal.h"
#include "six-stars.h"
#include "subarcs.h"
#include "terminal-tails.h"
static Symbol arc_outside_after(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), lt = require_real_less(s),
         unit = require_real_unit_interval(s);
  const DefinitionExpr *t = P0(R(Y)), *q = P1(R(Y));
  const DefinitionExpr *premise = AND(
      U(require_plane_arc(s), R(X)),
      AND(IN(t, R(unit)),
          AND(A(lt, t, ONE),
              AND(U(require_plane_closed(s), q),
                  AND(NOT(IN(A(at, R(X), t), q)), IN(A(at, R(X), ONE), q))))));
  const DefinitionExpr *result =
      EX(AND(IN(B, R(unit)), AND(AND(A(lt, L(t), B), A(lt, B, ONE)),
                                 NOT(IN(A(at, L(R(X)), B), L(q))))));
  return E(IMP(premise, result));
}
JORDAN_LAW("arc-outside-after",
           "A closed boundary leaves an interior outside parameter after an "
           "outside point of an arc ending on it",
           arc_outside_after);
static Symbol private_access_split(DefinitionState *s) {
  Operations o = operations(s);
  Symbol sub = require_subarc(s), rev = require_reversed_curve(s),
         at = require_graph_apply(s), image = require_curve_image(s),
         arc = require_plane_arc(s), dis = definition_symbol(s, "set.Disjoint"),
         inter = require_intersection(s),
         single = definition_symbol(s, "set.Singleton");
  const DefinitionExpr *e = V0, *v = V1, *k = P0(R(Y)), *q = P1(R(Y)),
                       *a = U(rev, A(sub, e, PAIR(v, ZERO))),
                       *b = U(rev, A(sub, e, PAIR(v, ONE))), *p = A(at, e, v);
  return E(
      AND(AND(U(arc, a), U(arc, b)),
          AND(AND(AND(EQ(A(at, a, ZERO), A(at, e, ZERO)), EQ(A(at, a, ONE), p)),
                  AND(EQ(A(at, b, ZERO), A(at, e, ONE)), EQ(A(at, b, ONE), p))),
              AND(AND(SUBSET(U(image, a), U(image, e)),
                      SUBSET(U(image, b), U(image, e))),
                  AND(AND(A(dis, U(image, a), q), A(dis, U(image, b), k)),
                      EQ(A(inter, U(image, a), U(image, b)), U(single, p)))))));
}
GET(require_private_access_split, "privateAccessSplitC", 2,
    private_access_split)
static Symbol private_access_split_law(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), lt = require_real_less(s),
         unit = require_real_unit_interval(s);
  const DefinitionExpr *e = V0, *k = V1,
                       *t = A(require_last_contact_parameter(s), e, k);
  return E(
      IMP(AND(U(require_plane_arc(s), e),
              AND(A(require_curve_outside_prefix(s), e, R(Y)),
                  AND(U(require_plane_closed(s), R(Y)),
                      AND(IN(A(at, e, ONE), R(Y)),
                          A(require_private_terminal_tail(s), R(X), R(Y)))))),
          EX(AND(IN(B, R(unit)), AND(AND(A(lt, L(t), B), A(lt, B, ONE)),
                                     A(require_private_access_split(s),
                                       PAIR(L(e), B), PAIR(L(k), L(R(Y)))))))));
}
JORDAN_LAW("private-access-split",
           "Choose an original interior parameter, an outside prefix and a "
           "private reversed suffix",
           private_access_split_law);
static Symbol three_component_six_stars(DefinitionState *s) {
  Operations o = operations(s);
  return E(IMP(A(require_three_component_access(s), R(X), R(Y)),
               EX(A(require_six_arc_stars(s), P0(B), P1(B)))));
}
JORDAN_LAW("three-component-six-stars",
           "A nine-arc access family supplies six overlapping stars with the "
           "full labelled intersection table",
           three_component_six_stars);
