#include "terminal-tails.h"
#include "access-family.h"
#include "first-contact.h"
#include "internal.h"
#include "subarcs.h"
static Symbol last_contact_parameter(DefinitionState *s) {
  return E(
      U(require_unit_reverse(s), A(require_first_contact_parameter(s),
                                   U(require_reversed_curve(s), R(X)), R(Y))));
}
GET(require_last_contact_parameter, "lastContactParameter", 2,
    last_contact_parameter)
static Symbol last_contact_arc(DefinitionState *s) {
  Operations o = operations(s);
  return E(A(require_subarc(s), R(X),
             PAIR(A(require_last_contact_parameter(s), R(X), R(Y)), ONE)));
}
GET(require_last_contact_arc, "lastContactArc", 2, last_contact_arc)
static Symbol terminal_contact(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), image = require_curve_image(s),
         inter = require_intersection(s),
         single = definition_symbol(s, "set.Singleton");
  const DefinitionExpr *t = A(require_last_contact_parameter(s), R(X), R(Y)),
                       *h = A(require_last_contact_arc(s), R(X), R(Y)),
                       *point = A(at, R(X), t);
  return E(AND(
      AND(IN(t, R(require_real_unit_interval(s))),
          A(require_real_less(s), t, ONE)),
      AND(U(require_plane_arc(s), h),
          AND(AND(EQ(A(at, h, ZERO), point),
                  EQ(A(at, h, ONE), A(at, R(X), ONE))),
              AND(IN(point, R(Y)),
                  AND(SUBSET(U(image, h), U(image, R(X))),
                      EQ(A(inter, U(image, h), R(Y)), U(single, point))))))));
}
GET(require_terminal_contact, "terminalContactC", 2, terminal_contact)
static Symbol last_contact_restriction(DefinitionState *s) {
  Operations o = operations(s);
  return E(IMP(AND(U(require_plane_arc(s), R(X)),
                   AND(U(require_plane_closed(s), R(Y)),
                       AND(NOT(IN(A(require_graph_apply(s), R(X), ONE), R(Y))),
                           NOT(A(definition_symbol(s, "set.Disjoint"),
                                 U(require_curve_image(s), R(X)), R(Y)))))),
               A(require_terminal_contact(s), R(X), R(Y))));
}
JORDAN_LAW("last-contact-restriction",
           "A closed target met before an arc's final endpoint determines an "
           "original-parameter terminal arc with exactly one contact",
           last_contact_restriction);
static Symbol private_terminal_tail(DefinitionState *s) {
  Operations o = operations(s);
  return E(AND(A(require_terminal_contact(s), V0, V1),
               IN(A(require_graph_apply(s), V0,
                    A(require_last_contact_parameter(s), V0, V1)),
                  U(require_plane_complement(s), R(Y)))));
}
GET(require_private_terminal_tail, "privateTerminalTailC", 2,
    private_terminal_tail)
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
static Symbol access_private_terminal_tails(DefinitionState *s) {
  Operations o = operations(s);
  Symbol image = require_curve_image(s),
         join = definition_symbol(s, "set.Union2"), c = E(U(image, V0)), v[9];
  for (unsigned i = 0; i < 3; ++i) {
    Symbol row = pick(s, Y, i), e[3], im[3];
    for (unsigned j = 0; j < 3; ++j) {
      e[j] = pick(s, row, j);
      im[j] = E(U(image, R(e[j])));
    }
    for (unsigned j = 0; j < 3; ++j) {
      Symbol k = E(A(join, R(im[(j + 1) % 3]), R(im[(j + 2) % 3])));
      v[3 * i + j] =
          E(A(require_private_terminal_tail(s), PAIR(R(e[j]), R(k)), R(c)));
    }
  }
  Symbol all = conjunction(s, v, 9);
  return E(AND(A(require_three_component_access(s), R(X), R(Y)), R(all)));
}
GET(require_access_private_terminal_tails, "accessPrivateTerminalTailsC", 2,
    access_private_terminal_tails)
static Symbol access_private_terminal_tails_law(DefinitionState *s) {
  Operations o = operations(s);
  return E(IMP(A(require_three_component_access(s), R(X), R(Y)),
               A(require_access_private_terminal_tails(s), R(X), R(Y))));
}
JORDAN_LAW("access-private-terminal-tails",
           "All nine access arcs have private nondegenerate terminal "
           "restrictions with original parameters and outside contacts",
           access_private_terminal_tails_law);
