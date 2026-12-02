#include "internal.h"
#include "complementary-arcs.h"

/* X=f, Y=U. A component with a Jordan frontier is an entire Jordan side. */
static Symbol jordan_region_side(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_closed_curve(s), image = require_curve_image(s),
         open = require_plane_open(s), connected = require_plane_connected(s),
         closure = require_plane_closure(s), outside = require_plane_complement(s),
         join = definition_symbol(s, "set.Union2"), two = require_two_plane_components(s);
  const DefinitionExpr *trace = U(image, R(X)), *region = R(Y), *ambient = U(outside, trace);
  const DefinitionExpr *given = AND(U(simple, R(X)), AND(U(open, region), AND(U(connected, region),
      AND(NOT(EQ(region, ZERO)), AND(SUBSET(region, ambient),
          EQ(U(closure, region), A(join, region, trace)))))));
  return E(IMP(given, EX(A(two, L(ambient), PAIR(L(region), B)))));
}
JORDAN_LAW("jordan-region-side",
           "A nonempty open connected region with a Jordan frontier is a whole Jordan side",
           jordan_region_side);

/* Y is a point in the old face. X stores (old obstacle,(boundary curve,ear arc)),
 * with an additional pair of directed boundary arcs in the supplied form. */
static Symbol drawn_face_crosscut_body(DefinitionState *s, bool supplied) {
  Operations o = operations(s);
  Symbol closed = require_plane_closed(s), simple = require_simple_closed_curve(s),
         arc = require_plane_arc(s), image = require_curve_image(s), at = require_graph_apply(s),
         comp = require_plane_complement(s), component = require_path_component(s),
         closure = require_plane_closure(s), select = require_select(s),
         join = definition_symbol(s, "set.Union2"), upair = definition_symbol(s, "set.Upair"),
         two = require_two_plane_components(s), decomp = require_arc_decomposition(s);
  const DefinitionExpr *input = supplied ? V0 : R(X), *old = P0(input), *f = P0(P1(input)),
                       *p = P1(P1(input)), *j = U(image, f), *trace = U(image, p),
                       *a = A(at, p, ZERO), *b = A(at, p, ONE), *ends = A(upair, a, b),
                       *ambient = U(comp, old), *w = A(component, R(Y), ambient),
                       *next = U(comp, A(join, old, trace)),
                       *interior = SELECT(trace, NOT(IN(B, L(ends)))),
                       *remaining = SELECT(w, NOT(IN(B, L(trace)))),
                       *unaffected = SELECT(ambient, NOT(IN(B, L(w))));
  const DefinitionExpr *given = AND(U(closed, old), AND(IN(R(Y), ambient),
      AND(U(simple, f), AND(SUBSET(j, old), AND(EQ(U(closure, w), A(join, w, j)),
          AND(U(arc, p), AND(AND(IN(a, j), IN(b, j)), SUBSET(interior, w))))))));
  const DefinitionExpr *ab = supplied ? V1 : P0(B), *children = supplied ? B : P1(B), *u = P0(children), *v = P1(children);
  const DefinitionExpr *firstTrace = supplied ? L(U(image,P0(ab))) : U(image,P0(ab)),
                       *secondTrace = supplied ? L(U(image,P1(ab))) : U(image,P1(ab));
  const DefinitionExpr *bounds =
      AND(EQ(U(closure, u), A(join, u, A(join, firstTrace, L(trace)))),
          EQ(U(closure, v), A(join, v, A(join, secondTrace, L(trace)))));
  const DefinitionExpr *rooted =
      AND(AI(IN(B, L(u)), EQ(A(component, B, L(L(next))), L(u))), /* first child */
          AI(IN(B, L(v)), EQ(A(component, B, L(L(next))), L(v))));
  const DefinitionExpr *preserved = AI(IN(B, L(L(unaffected))),
      EQ(A(component, B, L(L(next))), A(component, B, L(L(ambient)))));
  const DefinitionExpr *result = AND(A(two,L(remaining),children),AND(bounds,AND(rooted,preserved)));
  if (supplied) {
    const DefinitionExpr *endsMatch = AND(EQ(A(at,P0(ab),ZERO),a),EQ(A(at,P0(ab),ONE),b));
    return E(IMP(AND(given,AND(A(decomp,j,ab),endsMatch)),EX(result)));
  }
  const DefinitionExpr *cutEnds = AND(EQ(A(at,P0(ab),ZERO),L(a)),EQ(A(at,P0(ab),ONE),L(b)));
  return E(IMP(given,EX(AND(A(decomp,L(j),ab),AND(cutEnds,result)))));
}

static Symbol drawn_face_crosscut(DefinitionState *s) { return drawn_face_crosscut_body(s,false); }
static Symbol drawn_face_crosscut_with_boundary_arcs(DefinitionState *s) { return drawn_face_crosscut_body(s,true); }
JORDAN_LAW("drawn-face-crosscut",
           "Cutting one component of an open drawing complement produces two labelled components and preserves every other component",
           drawn_face_crosscut);
JORDAN_LAW("drawn-face-crosscut-with-boundary-arcs",
           "Cutting a drawn face with supplied boundary arcs labels both actual components by those arcs and preserves all other components",
           drawn_face_crosscut_with_boundary_arcs);
