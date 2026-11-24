#include "first-contact.h"
#include "internal.h"
#include "subarcs.h"

static Symbol contact_parameters(DefinitionState *s) {
  Operations o = operations(s);
  Symbol unit = require_real_unit_interval(s), apply = require_graph_apply(s),
         select = require_select(s);
  return E(SELECT(R(unit), IN(A(apply, L(R(X)), B), L(R(Y)))));
}
GET(require_curve_contact_parameters, "curveContactParameters", 2,
    contact_parameters)
static Symbol first_contact_parameter(DefinitionState *s) {
  Operations o = operations(s);
  Symbol contact = require_curve_contact_parameters(s),
         minimum = require_real_set_minimum(s);
  return E(U(minimum, A(contact, R(X), R(Y))));
}
GET(require_first_contact_parameter, "firstContactParameter", 2,
    first_contact_parameter)
static Symbol first_contact_arc(DefinitionState *s) {
  Operations o = operations(s);
  Symbol sub = require_subarc(s), first = require_first_contact_parameter(s);
  return E(A(sub, R(X), PAIR(ZERO, A(first, R(X), R(Y)))));
}
GET(require_first_contact_arc, "firstContactArc", 2, first_contact_arc)
static Symbol curve_contact_compact(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cont = require_real_complex_continuous(s),
         closed = require_plane_closed(s), compact = require_plane_compact(s),
         contact = require_curve_contact_parameters(s);
  return E(IMP(AND(U(cont, R(X)), U(closed, R(Y))),
               U(compact, A(contact, R(X), R(Y)))));
}
JORDAN_LAW("curve-contact-compact",
           "The contact parameters of a continuous curve with a closed target "
           "form a compact set",
           curve_contact_compact);
static Symbol curve_contact_nonempty(DefinitionState *s) {
  Operations o = operations(s);
  Symbol image = require_curve_image(s),
         disjoint = definition_symbol(s, "set.Disjoint"),
         contact = require_curve_contact_parameters(s);
  return E(IMP(NOT(A(disjoint, U(image, R(X)), R(Y))),
               NOT(EQ(A(contact, R(X), R(Y)), ZERO))));
}
JORDAN_LAW(
    "curve-contact-nonempty",
    "A meeting of a curve image with a target supplies a contact parameter",
    curve_contact_nonempty);
static Symbol closed_real_first_contact(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cont = require_real_complex_continuous(s),
         closed = require_plane_closed(s), apply = require_graph_apply(s),
         image = require_curve_image(s),
         disjoint = definition_symbol(s, "set.Disjoint"),
         first = require_first_contact_parameter(s),
         contact = require_curve_contact_parameters(s),
         least = require_real_least(s), unit = require_real_unit_interval(s),
         lt = require_real_less(s);
  const DefinitionExpr *t = A(first, R(X), R(Y));
  return E(
      IMP(AND(U(cont, R(X)), AND(U(closed, R(Y)),
                                 AND(NOT(IN(A(apply, R(X), ZERO), R(Y))),
                                     NOT(A(disjoint, U(image, R(X)), R(Y)))))),
          AND(A(least, t, A(contact, R(X), R(Y))),
              AND(IN(t, R(unit)),
                  AND(A(lt, ZERO, t), IN(A(apply, R(X), t), R(Y)))))));
}
JORDAN_LAW("closed-real-first-contact",
           "The least contact parameter is attained and positive when a "
           "continuous curve starts outside a closed target that it meets",
           closed_real_first_contact);
static Symbol first_contact_restriction(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), closed = require_plane_closed(s),
         apply = require_graph_apply(s), image = require_curve_image(s),
         disjoint = definition_symbol(s, "set.Disjoint"),
         incoming = require_first_contact_arc(s),
         inter = require_intersection(s),
         single = definition_symbol(s, "set.Singleton"),
         half = require_real_half_unit_interval(s);
  const DefinitionExpr *h = A(incoming, R(X), R(Y)), *end = A(apply, h, ONE);
  const DefinitionExpr *earlier =
      AI(IN(B, R(half)), NOT(IN(A(apply, L(h), B), L(R(Y)))));
  return E(
      IMP(AND(U(arc, R(X)), AND(U(closed, R(Y)),
                                AND(NOT(IN(A(apply, R(X), ZERO), R(Y))),
                                    NOT(A(disjoint, U(image, R(X)), R(Y)))))),
          AND(U(arc, h),
              AND(EQ(A(apply, h, ZERO), A(apply, R(X), ZERO)),
                  AND(IN(end, R(Y)),
                      AND(SUBSET(U(image, h), U(image, R(X))),
                          AND(EQ(A(inter, U(image, h), R(Y)), U(single, end)),
                              earlier)))))));
}
JORDAN_LAW(
    "first-contact-restriction",
    "Restrict an arc at its first contact with a closed target, preserving its "
    "start and avoiding the target at every earlier parameter",
    first_contact_restriction);

/* X=f, Y=(closed target, open subset of target). */
static Symbol first_contact_open_boundary(DefinitionState *s) {
  Operations o=operations(s);
  Symbol arc=require_plane_arc(s),closed=require_plane_closed(s),open=require_plane_open(s),
    at=require_graph_apply(s),image=require_curve_image(s),first=require_first_contact_arc(s),
    disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *target=P0(R(Y)),*inside=P1(R(Y));
  const DefinitionExpr *contact=AND(U(arc,R(X)),AND(U(closed,target),
    AND(NOT(IN(A(at,R(X),ZERO),target)),NOT(A(disjoint,U(image,R(X)),target)))));
  return E(IMP(AND(contact,AND(U(open,inside),SUBSET(inside,target))),
    NOT(IN(A(at,A(first,R(X),target),ONE),inside))));
}
JORDAN_LAW("first-contact-open-boundary",
  "An arc first entering a closed set cannot arrive in an open subset of it",
  first_contact_open_boundary);
