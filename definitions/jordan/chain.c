#include "chain.h"
#include "edge-sets.h"
#include "internal.h"
#include "marked-cuts.h"
#include "two-connected.h"

/* X=(C0,(C1,C2)), Y=(G,((A,(B,Q)),p)). Same edge partition as
 * three-cycle-joining. The point is off all three boundaries. */
static Symbol three_cycle_trapped_cover(DefinitionState *s) {
  Operations o = operations(s);
  Symbol poly = require_grid_polygon(s), edges = require_polygon_edge_set(s),
         trace = require_polygon_trace(s), comp = require_plane_complement(s),
         trap = require_trapped_points(s), finite = require_finite(s),
         apart = definition_symbol(s, "set.Disjoint"),
         join = definition_symbol(s, "set.Union2");
  const DefinitionExpr *w[] = {V0, P0(V1), P1(V1)}, *grid = P0(R(Y)),
                       *data = P1(R(Y)), *families = P0(data), *p = P1(data),
                       *e[] = {P0(families), P0(P1(families)),
                               P1(P1(families))};
  const DefinitionExpr *polys =
      AND(A(poly, w[0], grid), AND(A(poly, w[1], grid), A(poly, w[2], grid)));
  const DefinitionExpr *fin = AND(U(finite, e[0]),
                                  AND(U(finite, e[1]), U(finite, e[2]))),
                       *disjoint =
                           AND(A(apart, e[0], e[1]),
                               AND(A(apart, e[0], e[2]), A(apart, e[1], e[2])));
  const DefinitionExpr *same =
      AND(EQ(U(edges, w[0]), A(join, e[0], e[1])),
          AND(EQ(U(edges, w[1]), A(join, e[0], e[2])),
              EQ(U(edges, w[2]), A(join, e[1], e[2]))));
  const DefinitionExpr *off =
      AND(IN(p, U(comp, U(trace, w[1]))), IN(p, U(comp, U(trace, w[2]))));
  return E(
      IMP(AND(polys, AND(AND(fin, disjoint),
                         AND(same, AND(IN(p, U(trap, U(trace, w[0]))), off)))),
          OR(IN(p, U(trap, U(trace, w[1]))), IN(p, U(trap, U(trace, w[2]))))));
}
JORDAN_LAW("three-cycle-trapped-cover",
           "A trapped point off both replacement cycles is trapped by at least "
           "one of them",
           three_cycle_trapped_cover);

/* X=(last index, family graph), Y=(grid, point). Families are indexed from
 * zero through last index, including the one-family case. No graph typing is
 * necessary: only its values at these natural indices are used. */
static Symbol grid_chain_nontrapping(DefinitionState *s) {
  Operations o = operations(s);
  Symbol nat = require_natural(s), succ = require_successor(s),
         next = require_natural_successor(s), apply = require_graph_apply(s),
         conn = require_grid_two_connected(s),
         comp = require_plane_complement(s),
         component = require_path_component(s),
         bounded = require_plane_bounded(s), meet = require_intersection(s),
         big = definition_symbol(s, "set.Bigunion"),
         iu = definition_symbol(s, "set.Iunion"),
         join = definition_symbol(s, "set.Union2"),
         apart = definition_symbol(s, "set.Disjoint");
  const DefinitionExpr *n = V0, *f = V1, *grid = P0(R(Y)), *p = P1(R(Y)),
                       *domain = U(succ, n), *e = A(apply, L(f), B),
                       *following = A(apply, L(f), U(next, B));
  const DefinitionExpr *each = AI(IN(B, L(domain)), A(conn, e, L(grid)));
  const DefinitionExpr *shared =
      AI(IN(B, L(n)), NOT(EQ(A(meet, e, following), ZERO)));
  const DefinitionExpr *i = P0(B), *j = P1(B), *ei = A(apply, L(f), i),
                       *ej = A(apply, L(f), j);
  const DefinitionExpr *separate =
      AI(AND(IN(i, L(domain)), AND(IN(j, L(domain)), IN(U(next, i), j))),
         A(apart, U(big, ei), U(big, ej)));
  const DefinitionExpr *neighborOutside =
      U(comp, U(big, A(join, e, following)));
  const DefinitionExpr *neighbors = AI(
      IN(B, L(n)), AND(IN(L(p), neighborOutside),
                       NOT(U(bounded, A(component, L(p), neighborOutside)))));
  const DefinitionExpr *firstOutside = U(comp, U(big, A(apply, f, ZERO))),
                       *base = IMP(
                           EQ(n, ZERO),
                           AND(IN(p, firstOutside),
                               NOT(U(bounded, A(component, p, firstOutside)))));
  const DefinitionExpr *total = A(iu, domain, e),
                       *outside = U(comp, U(big, total));
  return E(IMP(AND(U(nat, n),
                   AND(each, AND(shared, AND(separate, AND(base, neighbors))))),
               AND(IN(p, outside), NOT(U(bounded, A(component, p, outside))))));
}
JORDAN_LAW("grid-chain-nontrapping",
           "A point exterior to every adjacent pair of a two-connected chain "
           "is exterior to its full union",
           grid_chain_nontrapping);

/* X=(cycle,path), Y=(grid,((e,f),(B,p))). B contains the path edges;
 * neither marked boundary edge lies in B. The point is off the entire
 * union of B and the original boundary, and is trapped by the boundary. */
static Symbol grid_cycle_bridge_decrease(DefinitionState *s) {
  Operations o = operations(s);
  Symbol poly = require_grid_polygon(s), simple = require_vertex_simple_walk(s),
         edges = require_walk_edges(s), edge = require_grid_edge(s),
         start = require_walk_start(s), end = require_walk_end(s),
         vertex = require_grid_family_vertex(s),
         joined = require_grid_family_joined(s),
         pe = require_polygon_edge_set(s), we = require_walk_edge_set(s),
         select = require_select(s), card = require_cardinality(s),
         comp = require_plane_complement(s), trace = require_polygon_trace(s),
         trap = require_trapped_points(s),
         upair = definition_symbol(s, "set.Upair"),
         join = definition_symbol(s, "set.Union2"),
         apart = definition_symbol(s, "set.Disjoint"),
         big = definition_symbol(s, "set.Bigunion");
  const DefinitionExpr *c = V0, *path = V1, *grid = P0(R(Y)),
                       *marks = P0(P1(R(Y))), *e = P0(marks), *f = P1(marks),
                       *tail = P1(P1(R(Y))), *inside = P0(tail), *p = P1(tail),
                       *F = U(pe, c), *marked = A(upair, e, f),
                       *retained = SELECT(F, NOT(IN(B, L(marked)))),
                       *env = PAIR(F, grid);
  const DefinitionExpr *bridge =
      AND(A(poly, c, grid),
          AND(U(simple, path),
              AND(A(edges, path, A(edge, B, L(grid))),
                  AND(AND(A(vertex, U(start, path), env),
                          A(vertex, U(end, path), env)),
                      AND(AND(IN(e, F), AND(IN(f, F), NOT(EQ(e, f)))),
                          AND(A(apart, U(we, path), marked),
                              NOT(A(joined, PAIR(U(start, path), U(end, path)),
                                    PAIR(retained, grid)))))))));
  const DefinitionExpr *whole = A(join, F, inside),
                       *prem =
                           AND(bridge,
                               AND(SUBSET(U(we, path), inside),
                                   AND(NOT(IN(e, inside)),
                                       AND(NOT(IN(f, inside)),
                                           AND(IN(p, U(comp, U(big, whole))),
                                               IN(p, U(trap, U(trace, c))))))));
  const DefinitionExpr *r = B, *re = U(pe, r),
                       *rest = SELECT(re, NOT(IN(B, L(L(inside))))),
                       *old = SELECT(F, NOT(IN(B, L(inside))));
  const DefinitionExpr *out =
      AND(A(poly, r, L(grid)),
          AND(SUBSET(re, L(whole)), AND(IN(L(p), U(trap, U(trace, r))),
                                        IN(U(card, rest), L(U(card, old))))));
  return E(IMP(prem, EX(out)));
}
JORDAN_LAW("grid-cycle-bridge-decrease",
           "A bridge across two omitted marked edges supplies a trapping cycle "
           "with fewer edges outside the bridge family",
           grid_cycle_bridge_decrease);

static Symbol grid_trapping_cycle(DefinitionState *s) {
  Operations o = operations(s);
  Symbol poly = require_grid_polygon(s), edges = require_polygon_edge_set(s),
         trace = require_polygon_trace(s), trap = require_trapped_points(s);
  const DefinitionExpr *family = P0(R(Y)), *data = P1(R(Y)), *grid = P0(data),
                       *p = P1(data);
  return E(AND(A(poly, R(X), grid), AND(SUBSET(U(edges, R(X)), family),
                                        IN(p, U(trap, U(trace, R(X)))))));
}
GET(require_grid_trapping_cycle, "gridTrappingCycleC", 2, grid_trapping_cycle)
/* X=family, Y=(grid,(point,B)). Minimize edges outside B, without
 * enumerating cycles or expanding the finite chain's graph. */
static Symbol grid_trapping_cycle_minimum(DefinitionState *s) {
  Operations o = operations(s);
  Symbol conn = require_grid_two_connected(s), trap = require_trapped_points(s),
         big = definition_symbol(s, "set.Bigunion"),
         candidate = require_grid_trapping_cycle(s),
         edges = require_polygon_edge_set(s), card = require_cardinality(s),
         select = require_select(s);
  const DefinitionExpr *grid = P0(R(Y)), *p = P0(P1(R(Y))), *b = P1(P1(R(Y))),
                       *env = PAIR(R(X), PAIR(grid, p)), *chosen = B;
  const DefinitionExpr *old =
      U(card, SELECT(U(edges, chosen), NOT(IN(B, L(L(b))))));
  const DefinitionExpr *every =
      AI(A(candidate, B, L(L(env))),
         NOT(IN(U(card, SELECT(U(edges, B), NOT(IN(B, L(L(L(b))))))), L(old))));
  return E(IMP(AND(A(conn, R(X), grid), IN(p, U(trap, U(big, R(X))))),
               EX(AND(A(candidate, chosen, L(env)), every))));
}
JORDAN_LAW("grid-trapping-cycle-minimum",
           "A trapped point has a contained surrounding polygon minimizing "
           "edges outside a specified family",
           grid_trapping_cycle_minimum);

/* X=(polygon,(u,v)), Y=(grid,f). The directed edge (u,v) is one
 * mark; f is the other unoriented edge. */
static Symbol grid_cycle_two_edge_cut(DefinitionState *s) {
  Operations o = operations(s);
  Symbol poly = require_grid_polygon(s), edge = require_grid_edge(s),
         axis = require_axis_trace(s), pe = require_polygon_edge_set(s),
         joined = require_grid_family_joined(s), select = require_select(s),
         upair = definition_symbol(s, "set.Upair");
  const DefinitionExpr *c = V0, *u = P0(V1), *v = P1(V1), *g = P0(R(Y)),
                       *f = P1(R(Y)), *e = A(axis, u, v), *F = U(pe, c),
                       *H = SELECT(F, NOT(IN(B, L(A(upair, e, f)))));
  return E(
      IMP(AND(A(poly, c, g), AND(A(edge, PAIR(u, v), g),
                                 AND(IN(e, F), AND(IN(f, F), NOT(EQ(e, f)))))),
          NOT(A(joined, PAIR(u, v), PAIR(H, g)))));
}
JORDAN_LAW("grid-cycle-two-edge-cut",
           "Removing two distinct cycle edges separates the endpoints of "
           "either removed edge",
           grid_cycle_two_edge_cut);

/* The cut labels are arbitrary set membership, independent of grid geometry. */
static Symbol polygon_cut_indices(DefinitionState *s) {
  Operations o = operations(s);
  Symbol edge = require_polygon_edge(s), next = require_natural_successor(s),
         select = require_select(s), xor = require_xor(s);
  const DefinitionExpr *e = A(edge, L(R(X)), B);
  return E(SELECT(U(next, WC(R(X))), A(xor, IN(P0(e), L(R(Y))), IN(P1(e), L(R(Y))))));
}
GET(require_polygon_cut_indices, "polygonCutIndices", 2, polygon_cut_indices)
static Symbol polygon_cut_parity(DefinitionState *s) {
  Operations o = operations(s);
  Symbol nat = require_natural(s), cut = require_polygon_cut_indices(s),
         parity = require_set_parity(s);
  return E(IMP(U(nat, WC(R(X))), EQ(U(parity, A(cut, R(X), R(Y))), ZERO)));
}
JORDAN_LAW(
    "polygon-cut-parity",
    "Every cyclic vertex labelling has an even number of membership changes",
    polygon_cut_parity);
/* X=polygon, Y=(grid,(label set,marked geometric edge)). */
static Symbol grid_cycle_single_cut_impossible(DefinitionState *s) {
  Operations o = operations(s);
  Symbol poly = require_grid_polygon(s), es = require_polygon_edge_set(s),
         edge = require_polygon_edge(s), trace = require_polygon_edge_trace(s),
         next = require_natural_successor(s), xor = require_xor(s);
  const DefinitionExpr *g = P0(R(Y)), *set = P0(P1(R(Y))), *mark = P1(P1(R(Y))),
                       *e = A(edge, L(R(X)), B),
                       *all =
                           AI(IN(B, L(U(next, WC(R(X))))),
                              EQ(A(xor, IN(P0(e), L(set)), IN(P1(e), L(set))),
                                 EQ(A(trace, L(R(X)), B), L(mark))));
  return E(IMP(AND(A(poly, R(X), g), AND(IN(mark, U(es, R(X))), all)), ZERO));
}
JORDAN_LAW("grid-cycle-single-cut-impossible",
           "A partition of cycle vertices cannot be crossed by precisely one "
           "geometric edge",
           grid_cycle_single_cut_impossible);
static Symbol grid_joined_class(DefinitionState *s) {
  Operations o = operations(s);
  Symbol select = require_select(s), joined = require_grid_family_joined(s),
         complexes = require_complex_set(s);
  return E(SELECT(R(complexes), A(joined, PAIR(L(R(X)), B), L(R(Y)))));
}
GET(require_grid_joined_class, "gridJoinedClassC", 2, grid_joined_class)
/* X=(a,b), Y=(grid,label set). Labels depend only on the unoriented edge. */
static Symbol grid_edge_label_congruence(DefinitionState *s) {
  Operations o = operations(s);
  Symbol edge = require_grid_edge(s), axis = require_axis_trace(s),
         xor = require_xor(s);
  const DefinitionExpr *g = P0(R(Y)), *set = P1(R(Y)), *a = V0, *b = V1;
  return E(IMP(AND(AND(A(edge, a, g), A(edge, b, g)),
                   EQ(A(axis, P0(a), P1(a)), A(axis, P0(b), P1(b)))),
               EQ(A(xor, IN(P0(a), set), IN(P1(a), set)),
                  A(xor, IN(P0(b), set), IN(P1(b), set)))));
}
JORDAN_LAW("grid-edge-label-congruence",
           "The membership change on an elementary edge is independent of its "
           "orientation",
           grid_edge_label_congruence);
/* X=(a,b), Y=(origin,(family,grid)). */
static Symbol grid_joined_class_transport(DefinitionState *s) {
  Operations o = operations(s);
  Symbol j = require_grid_family_joined(s), cl = require_grid_joined_class(s),
         complexes = require_complex_set(s);
  const DefinitionExpr *env = P1(R(Y)), *set = A(cl, P0(R(Y)), env);
  return E(IMP(AND(AND(IN(V0, R(complexes)), IN(V1, R(complexes))),
                   A(j, PAIR(V0, V1), env)),
               EQ(IN(V0, set), IN(V1, set))));
}
JORDAN_LAW("grid-joined-class-transport",
           "Joining preserves membership in each reachability class",
           grid_joined_class_transport);
/* X=(cycle,oriented mark), Y=(grid,(L,(B,(R,(other mark,label set))))).
 * Every retained edge preserves the label. Non-neighbour supports are disjoint.
 */
static Symbol grid_cycle_separator_contacts(DefinitionState *s) {
  Operations o = operations(s);
  Symbol poly = require_grid_polygon(s), es = require_polygon_edge_set(s),
         edge = require_grid_edge(s), axis = require_axis_trace(s),
         indexed = require_polygon_edge(s),
         trace = require_polygon_edge_trace(s),
         next = require_natural_successor(s), xor = require_xor(s),
         vertex = require_grid_family_vertex(s),
         join = definition_symbol(s, "set.Union2"),
         big = definition_symbol(s, "set.Bigunion"),
         disjoint = definition_symbol(s, "set.Disjoint");
  const DefinitionExpr *c = V0, *mark = V1, *grid = P0(R(Y)), *r = P1(R(Y)),
                       *left = P0(r), *r1 = P1(r), *middle = P0(r1),
                       *r2 = P1(r1), *right = P0(r2), *r3 = P1(r2), *f = P0(r3),
                       *set = P1(r3), *e = A(axis, P0(mark), P1(mark)),
                       *F = U(es, c), *q = A(indexed, L(c), B),
                       *qt = A(trace, L(c), B),
                       *body =
                           AI(AND(IN(B, L(U(next, WC(c)))),
                                  AND(NOT(EQ(qt, L(e))), NOT(EQ(qt, L(f))))),
                              EQ(IN(P0(q), L(set)), IN(P1(q), L(set))));
  const DefinitionExpr *prem = AND(
      A(poly, c, grid),
      AND(SUBSET(F, A(join, left, A(join, middle, right))),
          AND(A(disjoint, U(big, left), U(big, right)),
              AND(A(edge, mark, grid),
                  AND(IN(e, left),
                      AND(IN(e, F),
                          AND(IN(f, right),
                              AND(A(xor, IN(P0(mark), set), IN(P1(mark), set)),
                                  body))))))));
  const DefinitionExpr *common = AND(A(vertex, B, PAIR(L(F), L(grid))),
                                     A(vertex, B, PAIR(L(middle), L(grid))));
  const DefinitionExpr *yes = EX(AND(common, IN(B, L(set)))),
                       *no = EX(AND(common, NOT(IN(B, L(set)))));
  return E(IMP(prem, AND(yes, no)));
}
JORDAN_LAW(
    "grid-cycle-separator-contacts",
    "A separating middle family meets both retained-edge labels of a cycle",
    grid_cycle_separator_contacts);
static Symbol grid_two_connected_joined(DefinitionState *s) {
  Operations o = operations(s);
  Symbol conn = require_grid_two_connected(s),
         v = require_grid_family_vertex(s), j = require_grid_family_joined(s);
  const DefinitionExpr *env = PAIR(P0(R(Y)), P1(R(Y)));
  return E(
      IMP(AND(A(conn, P0(R(Y)), P1(R(Y))), AND(A(v, V0, env), A(v, V1, env))),
          A(j, PAIR(V0, V1), env)));
}
JORDAN_LAW("grid-two-connected-joined",
           "Two vertices of a two-connected family can be joined in the family",
           grid_two_connected_joined);
/* X=(cycle,oriented mark), Y=(grid,(L,(B,(R,f)))). */
static Symbol grid_cycle_separated_bridge(DefinitionState *s) {
  Operations o = operations(s);
  Symbol poly = require_grid_polygon(s), es = require_polygon_edge_set(s),
         conn = require_grid_two_connected(s),
         bridge = require_grid_component_bridge(s), edge = require_grid_edge(s),
         axis = require_axis_trace(s), select = require_select(s),
         upair = definition_symbol(s, "set.Upair"),
         join = definition_symbol(s, "set.Union2"),
         big = definition_symbol(s, "set.Bigunion"),
         apart = definition_symbol(s, "set.Disjoint");
  const DefinitionExpr *c = V0, *mark = V1, *e = A(axis, P0(mark), P1(mark)),
                       *g = P0(R(Y)), *r = P1(R(Y)), *l = P0(r), *r1 = P1(r),
                       *b = P0(r1), *r2 = P1(r1), *rr = P0(r2), *f = P1(r2),
                       *F = U(es, c),
                       *H = SELECT(F, NOT(IN(B, L(A(upair, e, f)))));
  const DefinitionExpr *prem =
      AND(A(poly, c, g),
          AND(A(conn, b, g),
              AND(SUBSET(F, A(join, l, A(join, b, rr))),
                  AND(A(apart, U(big, l), U(big, rr)),
                      AND(A(edge, mark, g),
                          AND(AND(IN(e, F), IN(e, l)),
                              AND(AND(IN(f, F), IN(f, rr)),
                                  AND(NOT(IN(e, b)), NOT(IN(f, b))))))))));
  return E(IMP(prem, EX(A(bridge, B, L(PAIR(b, PAIR(F, PAIR(g, H))))))));
}
JORDAN_LAW("grid-cycle-separated-bridge",
           "The middle family supplies a bridge between the two components of "
           "a twice-cut cycle",
           grid_cycle_separated_bridge);
static Symbol grid_two_connected_shared_edge(DefinitionState *s) {
  Operations o = operations(s);
  Symbol conn = require_grid_two_connected(s), inter = require_intersection(s),
         join = definition_symbol(s, "set.Union2");
  return E(IMP(AND(AND(A(conn, V0, R(Y)), A(conn, V1, R(Y))),
                   NOT(EQ(A(inter, V0, V1), ZERO))),
               A(conn, A(join, V0, V1), R(Y))));
}
JORDAN_LAW(
    "grid-two-connected-shared-edge",
    "Two two-connected grid families sharing an edge have two-connected union",
    grid_two_connected_shared_edge);
/* X=(L,(B,R)), Y=(grid,p). The whole family and B are two-connected.
 * This shape avoids repeating connectivity preparation during chain induction.
 */
static Symbol grid_three_family_nontrapping(DefinitionState *s) {
  Operations o = operations(s);
  Symbol conn = require_grid_two_connected(s),
         join = definition_symbol(s, "set.Union2"),
         big = definition_symbol(s, "set.Bigunion"),
         apart = definition_symbol(s, "set.Disjoint"),
         comp = require_plane_complement(s), bounded = require_plane_bounded(s),
         component = require_path_component(s);
  const DefinitionExpr *l = V0, *b = P0(V1), *r = P1(V1), *g = P0(R(Y)),
                       *p = P1(R(Y)), *whole = A(join, l, A(join, b, r)),
                       *pair0 = A(join, l, b), *pair1 = A(join, b, r),
                       *out0 = U(comp, U(big, pair0)),
                       *out1 = U(comp, U(big, pair1)),
                       *out = U(comp, U(big, whole));
  const DefinitionExpr *ext0 = AND(IN(p, out0),
                                   NOT(U(bounded, A(component, p, out0)))),
                       *ext1 = AND(IN(p, out1),
                                   NOT(U(bounded, A(component, p, out1))));
  return E(IMP(AND(A(conn, whole, g),
                   AND(A(conn, b, g),
                       AND(A(apart, U(big, l), U(big, r)), AND(ext0, ext1)))),
               AND(IN(p, out), NOT(U(bounded, A(component, p, out))))));
}
JORDAN_LAW("grid-three-family-nontrapping",
           "Exterior points of both neighboring unions remain exterior to the "
           "three-family union",
           grid_three_family_nontrapping);
static Symbol finite_family_union(DefinitionState *s) {
  Operations o = operations(s);
  Symbol iu = definition_symbol(s, "set.Iunion"),
         apply = require_graph_apply(s);
  return E(A(iu, R(X), A(apply, L(R(Y)), B)));
}
GET(require_finite_family_union, "finiteFamilyUnion", 2, finite_family_union)
static Symbol grid_chain_state(DefinitionState *s) {
  Operations o = operations(s);
  Symbol fu = require_finite_family_union(s), succ = require_successor(s),
         conn = require_grid_two_connected(s),
         big = definition_symbol(s, "set.Bigunion"),
         comp = require_plane_complement(s), bounded = require_plane_bounded(s),
         component = require_path_component(s);
  const DefinitionExpr *f = P0(R(Y)), *g = P0(P1(R(Y))), *p = P1(P1(R(Y))),
                       *e = A(fu, U(succ, R(X)), f),
                       *outside = U(comp, U(big, e));
  return E(AND(A(conn, e, g),
               AND(IN(p, outside), NOT(U(bounded, A(component, p, outside))))));
}
GET(require_grid_chain_state, "gridChainStateC", 2, grid_chain_state)
/* Connectivity of a sampled block chain does not need the geometric
 * nontrapping assumptions. Keep this finite induction separately reusable. */
static Symbol grid_chain_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),next=require_natural_successor(s),apply=require_graph_apply(s),conn=require_grid_two_connected(s),meet=require_intersection(s),family=require_finite_family_union(s);
  const DefinitionExpr *n=V0,*f=V1,*domain=U(succ,n),*a=A(apply,L(f),B),*b=A(apply,L(f),U(next,B));
  const DefinitionExpr *each=AI(IN(B,L(domain)),A(conn,a,L(R(Y)))),*overlap=AI(IN(B,L(n)),NOT(EQ(A(meet,a,b),ZERO)));
  return E(IMP(AND(U(nat,n),AND(each,overlap)),A(conn,A(family,domain,f),R(Y))));
}
JORDAN_LAW("grid-chain-connected","A nonempty finite chain of two-connected grid families sharing consecutive edges has two-connected union",grid_chain_connected);
