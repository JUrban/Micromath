#include "internal.h"
#include "complementary-arcs.h"
#include "theta-regions.h"

static Symbol theta_arms(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), at = require_graph_apply(s),
         image = require_curve_image(s), inter = require_intersection(s),
         upair = definition_symbol(s, "set.Upair");
  const DefinitionExpr *f = V0, *g = P0(V1), *h = P1(V1),
                       *a = A(at, f, ZERO), *b = A(at, f, ONE),
                       *ends = A(upair, a, b), *fi = U(image, f),
                       *gi = U(image, g), *hi = U(image, h);
  return E(AND(AND(U(arc, f), AND(U(arc, g), U(arc, h))),
      AND(NOT(EQ(a, b)),
          AND(AND(EQ(A(at, g, ZERO), a), EQ(A(at, g, ONE), b)),
              AND(AND(EQ(A(at, h, ZERO), a), EQ(A(at, h, ONE), b)),
                  AND(EQ(A(inter, fi, gi), ends),
                      AND(EQ(A(inter, fi, hi), ends), EQ(A(inter, gi, hi), ends))))))));
}
GET(require_theta_arms, "thetaArmsC", 1, theta_arms)

static Symbol three_plane_components(DefinitionState *s) {
  Operations o = operations(s);
  Symbol open = require_plane_open(s), connected = require_plane_connected(s),
         disjoint = definition_symbol(s, "set.Disjoint"), join = definition_symbol(s, "set.Union2");
  const DefinitionExpr *a = P0(R(Y)), *b = P0(P1(R(Y))), *c = P1(P1(R(Y)));
  return E(AND(AND(U(open, a), AND(U(open, b), U(open, c))),
      AND(AND(U(connected, a), AND(U(connected, b), U(connected, c))),
          AND(AND(NOT(EQ(a, ZERO)), AND(NOT(EQ(b, ZERO)), NOT(EQ(c, ZERO)))),
              AND(AND(A(disjoint, a, b), AND(A(disjoint, a, c), A(disjoint, b, c))),
                  EQ(A(join, a, A(join, b, c)), R(X)))))));
}
GET(require_three_plane_components, "threeComponentsC", 2, three_plane_components)

/* Reread the selected Jordan sides in the order (opposite, containing H). */
static Symbol theta_pair_sides(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arms = require_theta_arms(s), image = require_curve_image(s),
         closure = require_plane_closure(s), join = definition_symbol(s, "set.Union2"),
         two = require_two_plane_components(s), comp = require_plane_complement(s),
         select = require_select(s), at = require_graph_apply(s),
         upair = definition_symbol(s, "set.Upair");
  const DefinitionExpr *trace = A(join, U(image, V0), U(image, V1)),
                       *ends = A(upair, A(at, R(Y), ZERO), A(at, R(Y), ONE)),
                       *interior = SELECT(U(image, R(Y)), NOT(IN(B, L(ends)))),
                       *a = P0(B), *b = P1(B);
  return E(IMP(U(arms, PAIR(V0, PAIR(V1, R(Y)))),
      EX(AND(A(two, L(U(comp, trace)), B),
             AND(SUBSET(L(interior), b),
                 EQ(U(closure, a), A(join, a, L(trace))))))));
}
JORDAN_LAW("theta-pair-sides",
           "The omitted theta arm lies on one Jordan side of the retained pair and the opposite side has that pair as boundary",
           theta_pair_sides);

/* R_i is opposite the endpoint-deleted trace of F_i. */
static Symbol theta_component_classification(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arms = require_theta_arms(s), image = require_curve_image(s),
         closure = require_plane_closure(s), comp = require_plane_complement(s),
         three = require_three_plane_components(s), join = definition_symbol(s, "set.Union2");
  const DefinitionExpr *a = U(image, V0), *b = U(image, P0(V1)), *c = U(image, P1(V1)),
                       *outside = U(comp, A(join, a, A(join, b, c))),
                       *r0 = P0(B), *r1 = P0(P1(B)), *r2 = P1(P1(B));
  return E(IMP(U(arms, R(X)),
      EX(AND(A(three, L(outside), B),
             AND(EQ(U(closure, r0), A(join, r0, L(A(join, b, c)))),
                 AND(EQ(U(closure, r1), A(join, r1, L(A(join, a, c)))),
                     EQ(U(closure, r2), A(join, r2, L(A(join, a, b))))))))));
}
JORDAN_LAW("theta-component-classification",
           "The three components of a theta complement have the three pairs of arms as their respective boundaries",
           theta_component_classification);

/* X=(boundary curve, crosscut), Y=(cut side, other side).
 * The witness is ((forward boundary arc, backward boundary arc),(R_A,R_B)). */
static Symbol jordan_crosscut(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_closed_curve(s), arc = require_plane_arc(s),
         image = require_curve_image(s), at = require_graph_apply(s),
         two = require_two_plane_components(s), three = require_three_plane_components(s),
         decomp = require_arc_decomposition(s), comp = require_plane_complement(s),
         closure = require_plane_closure(s), select = require_select(s),
         inter = require_intersection(s), upair = definition_symbol(s, "set.Upair"),
         join = definition_symbol(s, "set.Union2");
  const DefinitionExpr *j = U(image, V0), *p = U(image, V1),
                       *a = A(at, V1, ZERO), *b = A(at, V1, ONE),
                       *ends = A(upair, a, b), *u = P0(R(Y)), *v = P1(R(Y)),
                       *interior = SELECT(p, NOT(IN(B, L(ends)))),
                       *remaining = SELECT(u, NOT(IN(B, L(p)))),
                       *ab = P0(B), *regions = P1(B), *r0 = P0(regions), *r1 = P1(regions);
  const DefinitionExpr *given = AND(U(simple, V0), AND(A(two, U(comp, j), R(Y)),
      AND(U(arc, V1), AND(EQ(A(inter, j, p), ends), SUBSET(interior, u)))));
  const DefinitionExpr *boundaries =
      AND(EQ(U(closure, r0), A(join, r0, A(join, U(image, P0(ab)), L(p)))),
          EQ(U(closure, r1), A(join, r1, A(join, U(image, P1(ab)), L(p)))));
  const DefinitionExpr *cutEnds = AND(EQ(A(at, P0(ab), ZERO), L(a)), EQ(A(at, P0(ab), ONE), L(b)));
  const DefinitionExpr *whole = A(three, L(U(comp, A(join, j, p))), PAIR(r0, PAIR(r1, L(v))));
  return E(IMP(given, EX(AND(A(decomp, L(j), ab),
      AND(cutEnds, AND(A(two, L(remaining), regions), AND(whole, boundaries)))))));
}
JORDAN_LAW("jordan-crosscut",
           "A simple crosscut of a supplied Jordan side produces two labelled components and preserves the other side",
           jordan_crosscut);

/* X=((boundary curve,crosscut),(forward boundary arc,backward boundary arc)). */
static Symbol jordan_crosscut_with_boundary_arcs(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_closed_curve(s), arc = require_plane_arc(s), image = require_curve_image(s),
         at = require_graph_apply(s), two = require_two_plane_components(s), three = require_three_plane_components(s),
         decomp = require_arc_decomposition(s), comp = require_plane_complement(s), closure = require_plane_closure(s),
         select = require_select(s), inter = require_intersection(s), upair = definition_symbol(s,"set.Upair"),
         join = definition_symbol(s,"set.Union2");
  const DefinitionExpr *f = P0(V0), *P = P1(V0), *j = U(image,f), *p = U(image,P), *ab = V1,
                       *a = A(at,P,ZERO), *b = A(at,P,ONE), *ends = A(upair,a,b),
                       *u = P0(R(Y)), *v = P1(R(Y)), *interior = SELECT(p,NOT(IN(B,L(ends)))),
                       *remaining = SELECT(u,NOT(IN(B,L(p)))), *r0 = P0(B), *r1 = P1(B);
  const DefinitionExpr *given = AND(U(simple,f),AND(A(two,U(comp,j),R(Y)),
      AND(U(arc,P),AND(EQ(A(inter,j,p),ends),SUBSET(interior,u)))));
  const DefinitionExpr *chosen = AND(A(decomp,j,ab),AND(EQ(A(at,P0(ab),ZERO),a),EQ(A(at,P0(ab),ONE),b)));
  const DefinitionExpr *bounds = AND(EQ(U(closure,r0),A(join,r0,L(A(join,U(image,P0(ab)),p)))),
                                     EQ(U(closure,r1),A(join,r1,L(A(join,U(image,P1(ab)),p)))));
  const DefinitionExpr *whole = A(three,L(U(comp,A(join,j,p))),PAIR(r0,PAIR(r1,L(v))));
  return E(IMP(AND(given,chosen),EX(AND(A(two,L(remaining),B),AND(whole,bounds)))));
}
JORDAN_LAW("jordan-crosscut-with-boundary-arcs",
           "A crosscut labels each child by the supplied boundary arc in its frontier",
           jordan_crosscut_with_boundary_arcs);

/* A and B are the arcs realized by the two directed face pieces. */
static Symbol covering_arcs_decompose_jordan(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_closed_curve(s), arc = require_plane_arc(s), image = require_curve_image(s),
         at = require_graph_apply(s), decomp = require_arc_decomposition(s), join = definition_symbol(s,"set.Union2");
  const DefinitionExpr *f = R(X), *a = P0(R(Y)), *b = P1(R(Y)), *j = U(image,f);
  const DefinitionExpr *arcs = AND(U(arc,a),U(arc,b));
  const DefinitionExpr *ends = AND(EQ(A(at,b,ZERO),A(at,a,ONE)),EQ(A(at,b,ONE),A(at,a,ZERO)));
  const DefinitionExpr *cover = EQ(A(join,U(image,a),U(image,b)),j);
  return E(IMP(AND(U(simple,f),AND(arcs,AND(ends,cover))),A(decomp,j,R(Y))));
}
JORDAN_LAW("covering-arcs-decompose-jordan",
           "Two supplied arcs with opposite endpoint orientation covering a Jordan curve have exactly its two boundary pieces",
           covering_arcs_decompose_jordan);
