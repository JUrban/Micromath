#include "complementary-arcs.h"
#include "internal.h"
#include "subarcs.h"

static Symbol connected_closed_cover(DefinitionState *s) {
  Operations o = operations(s);
  Symbol conn = require_plane_connected(s), closed = require_plane_closed(s),
         join = definition_symbol(s, "set.Union2"),
         inter = require_intersection(s),
         disjoint = definition_symbol(s, "set.Disjoint");
  return E(IMP(AND(U(conn, R(X)),
                   AND(AND(U(closed, P0(R(Y))), U(closed, P1(R(Y)))),
                       AND(SUBSET(R(X), A(join, P0(R(Y)), P1(R(Y)))),
                           A(disjoint, R(X), A(inter, P0(R(Y)), P1(R(Y))))))),
               OR(SUBSET(R(X), P0(R(Y))), SUBSET(R(X), P1(R(Y))))));
}
JORDAN_LAW(
    "connected-closed-cover",
    "A connected set avoiding the overlap of a closed cover lies on one side",
    connected_closed_cover);
static Symbol arc_connected_endpoints(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), conn = require_plane_connected(s),
         image = require_curve_image(s), apply = require_graph_apply(s);
  return E(IMP(AND(U(arc, R(X)),
                   AND(U(conn, R(Y)), AND(SUBSET(R(Y), U(image, R(X))),
                                          AND(IN(A(apply, R(X), ZERO), R(Y)),
                                              IN(A(apply, R(X), ONE), R(Y)))))),
               EQ(R(Y), U(image, R(X)))));
}
JORDAN_LAW(
    "arc-connected-endpoints",
    "A connected subset of an arc containing both endpoints is the whole arc",
    arc_connected_endpoints);
/* The two arcs are oppositely oriented. The second is a genuine witness,
 * not an assumed decomposition of the supplied first arc. */
static Symbol arc_decomposition(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), image = require_curve_image(s),
         apply = require_graph_apply(s),
         join = definition_symbol(s, "set.Union2"),
         inter = require_intersection(s),
         upair = definition_symbol(s, "set.Upair");
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y)), *start = A(apply, a, ZERO),
                       *end = A(apply, a, ONE);
  return E(AND(
      AND(U(arc, a), U(arc, b)),
      AND(AND(EQ(A(apply, b, ZERO), end), EQ(A(apply, b, ONE), start)),
          AND(EQ(A(join, U(image, a), U(image, b)), R(X)),
              EQ(A(inter, U(image, a), U(image, b)), A(upair, start, end))))));
}
GET(require_arc_decomposition, "arcDecompositionC", 2, arc_decomposition)
static Symbol complementary_boundary_subarc(DefinitionState *s) {
  Operations o = operations(s);
  Symbol closed = require_simple_closed_curve(s), arc = require_plane_arc(s),
         image = require_curve_image(s), decomp = require_arc_decomposition(s);
  return E(IMP(AND(U(closed, R(X)),
                   AND(U(arc, R(Y)), SUBSET(U(image, R(Y)), U(image, R(X))))),
               EX(A(decomp, L(U(image, R(X))), PAIR(L(R(Y)), B)))));
}
JORDAN_LAW(
    "complementary-boundary-subarc",
    "Every supplied simple arc in a simple closed curve has a complementary "
    "simple arc with exact union and endpoint intersection",
    complementary_boundary_subarc);

static Symbol closed_curve_two_arcs(DefinitionState *s) {
  Operations o = operations(s);
  Symbol closed = require_simple_closed_curve(s),
         half = require_real_half_unit_interval(s), lt = require_real_less(s),
         image = require_curve_image(s), decomp = require_arc_decomposition(s),
         sub = require_subarc(s), wrap = require_wrapped_subarc(s);
  return E(IMP(AND(U(closed, R(X)),
                   AND(AND(IN(P0(R(Y)), R(half)), IN(P1(R(Y)), R(half))),
                       A(lt, P0(R(Y)), P1(R(Y))))),
               A(decomp, U(image, R(X)),
                 PAIR(A(sub, R(X), R(Y)), A(wrap, R(X), R(Y))))));
}
JORDAN_LAW("closed-curve-two-arcs",
           "The ordinary and wrapped restrictions between ordered distinct "
           "half-open parameters decompose a simple closed curve",
           closed_curve_two_arcs);

static Symbol arc_in_decomposition(DefinitionState *s) {
  Operations o = operations(s);
  Symbol decomp = require_arc_decomposition(s), arc = require_plane_arc(s),
         image = require_curve_image(s), apply = require_graph_apply(s),
         upair = definition_symbol(s, "set.Upair");
  const DefinitionExpr *a = V1, *r = P0(R(Y)), *t = P1(R(Y)),
                       *ae = A(upair, A(apply, a, ZERO), A(apply, a, ONE)),
                       *re = A(upair, A(apply, r, ZERO), A(apply, r, ONE));
  return E(IMP(AND(A(decomp, V0, R(Y)),
                   AND(U(arc, a), AND(SUBSET(U(image, a), V0), EQ(ae, re)))),
               OR(EQ(U(image, a), U(image, r)), EQ(U(image, a), U(image, t)))));
}
JORDAN_LAW("arc-in-decomposition",
           "A supplied arc with the common endpoints of a two-arc "
           "decomposition is one of its two images",
           arc_in_decomposition);
