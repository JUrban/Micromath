#include "definitions/jordan/surrounding.h"

/* Minimum-cardinality surrounding cycles. The finite path adapters from ears
 * and pruning remain folded; no traversal is unfolded inside the minimization. */
typedef struct {
  PruneScopes prune;
  FolFold extra[3];
} SurroundScopes;
static void surround_scopes(SurroundScopes *s) {
  prune_scopes(&s->prune);
  FolOperator ops[] = {{require_plane_compact(topology_state), 0, 1},
                       {require_cardinality(topology_state), 0, 1},
                       {require_plane_arc(topology_state), 0, 1}};
  fol_operators_begin(s->extra, 3, ops);
}
static void surround_end(SurroundScopes *s) {
  fol_operators_end(s->extra, 3);
  prune_end(&s->prune);
}
PROFILE_STATIC_PROOF(simple_grid_walk_geometry, (void), ()) {
  const char *deps[] = {"simple-grid-walk-arc", "arc-compact", "arc-interior-nonempty",
                        "walk-arc-interior-equality"};
  for (unsigned i = 0; i < 4; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  SurroundScopes s;
  surround_scopes(&s);
  ThmBody law = conn_law("simple-grid-walk-geometry");
  Symbol g = law.x;
  Theorem ex = topology_implication("simple-grid-walk-arc", X, Y, logic_assume(g));
  Symbol f = fol_witness(get_thm(ex)->y, true);
  Theorem parametrized = fol_exists_eliminate(ex),
          parts =
              fol_rewrite(parametrized, topology_opened(require_walk_arc(topology_state), f, X)),
          arc = logic_and_left(parts), image = logic_and_right(logic_and_right(parts)),
          compact = topology_implication("arc-compact", f, f, arc);
  compact = ear_rewrite(
      compact,
      fol_object_congruence(image, unary(require_plane_compact(topology_state), context.Bvar0)));
  Theorem ne = topology_implication("arc-interior-nonempty", f, f, arc),
          same = topology_implication("walk-arc-interior-equality", f, X, parametrized);
  ne = ear_rewrite(ne,
                   fol_object_congruence(
                       same, unary(boolean.Not, eq_value(context.Bvar0, ctx_lift(boolean.False)))));
  Theorem result = bool_implications_conjoin(compact, ne);
  surround_end(&s);
  return result;
}
static Symbol surround_three(Symbol a[3]) { return set_union2(a[0], set_union2(a[1], a[2])); }
static Theorem surround_union_sub(Symbol a, Symbol b, Symbol target, Theorem first,
                                  Theorem second) {
  return fol_apply_bounded(
      logic_from_truth(get_thm(first)->x, proof_equation(set_union_subset(a, b, target))),
      bool_implications_conjoin(first, second), NULL);
}
static Theorem surround_inclusion(Symbol a[3], unsigned i, Symbol g) {
  if (!i)
    return logic_from_truth(g, union_inclusion(a[0], set_union2(a[1], a[2]), false));
  return topology_subset_chain(
      a[i], set_union2(a[1], a[2]), surround_three(a),
      logic_from_truth(g, union_inclusion(a[1], a[2], i == 2)),
      logic_from_truth(g, union_inclusion(a[0], set_union2(a[1], a[2]), true)));
}
static Theorem surround_three_member(Symbol p, Symbol a[3], unsigned i, Theorem member) {
  return topology_subset_member(p, a[i], surround_three(a),
                                surround_inclusion(a, i, get_thm(member)->x), member);
}
static Theorem surround_typed_compact(Symbol K, Theorem compact) {
  return logic_and_left(
      fol_rewrite(compact, topology_opened(require_plane_compact(topology_state), K, K)));
}
/* No boundedness propagation through path definitions: a single component
 * inclusion makes unboundedness contravariant under deleting obstacles. */
static Theorem surround_unbounded(Symbol z, Symbol A, Symbol B, Theorem sub, Theorem unbounded) {
  Symbol g = get_thm(sub)->x, ua = unary(require_plane_complement(topology_state), A),
         ub = unary(require_plane_complement(topology_state), B),
         ca = term(require_path_component(topology_state), z, ua),
         cb = term(require_path_component(topology_state), z, ub),
         test = unary(require_plane_bounded(topology_state), ca);
  Theorem ambient = topology_implication("plane-complement-antitone", A, B, sub),
          components = topology_implication("path-component-monotone", term(boolean.Pair, ub, ua),
                                            z, ambient);
  Symbol h = term(boolean.And, g, test);
  Theorem bounded = topology_implication(
      "bounded-subset", ca, cb,
      bool_implications_conjoin(logic_and_right(logic_assume(h)), logic_weaken(h, components)));
  return topology_negate_after_contradiction(
      ear_contradiction(bounded, logic_weaken(h, unbounded), boolean.False));
}
PROFILE_STATIC_PROOF(grid_theta_trapped_cycle, (void), ()) {
  const char *deps[] = {"simple-grid-walk-geometry",
                        "nonempty-three-arcs-grid-separation",
                        "compact-union",
                        "compact-unbounded-component",
                        "grid-polygon-compact",
                        "plane-complement-antitone",
                        "path-component-monotone",
                        "bounded-subset",
                        "compact-separated-trapped"};
  for (unsigned i = 0; i < 9; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  SurroundScopes s;
  surround_scopes(&s);
  ThmBody law = conn_law("grid-theta-trapped-cycle");
  Symbol g = law.x,
         w[] = {boolean.P0, unary(boolean.P0, boolean.P1), unary(boolean.P1, boolean.P1)}, K[3],
         es[3], I[3], mark[3], start = unary(require_walk_start(topology_state), w[0]),
         end = unary(require_walk_end(topology_state), w[0]), commonEnds = set_upair(start, end);
  Theorem given = logic_assume(g), sh = logic_and_left(given), rest = logic_and_right(given),
          joins = logic_and_left(rest), only = logic_and_right(rest),
          shape[] = {logic_and_left(sh), logic_and_left(logic_and_right(sh)),
                     logic_and_right(logic_and_right(sh))},
          intersections[] = {logic_and_left(only), logic_and_left(logic_and_right(only)),
                             logic_and_right(logic_and_right(only))},
          compact[3], on[3], offEnds[3], marked[3], typed[3];
  for (unsigned i = 0; i < 3; ++i) {
    K[i] = unary(require_walk_trace(topology_state), w[i]);
    es[i] = unary(require_walk_edge_set(topology_state), w[i]);
    I[i] = unary(require_walk_interior(topology_state), w[i]);
    Theorem geometry = topology_implication("simple-grid-walk-geometry", w[i], Y, shape[i]);
    compact[i] = logic_and_left(geometry);
    mark[i] = set_nonempty_witness(I[i]);
    marked[i] = fol_apply_bounded(logic_from_truth(g, proof_equation(set_nonempty_member(I[i]))),
                                  logic_and_right(geometry), NULL);
    Theorem inside =
        fol_rewrite(marked[i], prune_member(require_walk_interior(topology_state), w[i], mark[i]));
    on[i] = logic_and_left(inside);
    offEnds[i] = logic_and_right(inside);
    typed[i] = topology_subset_member(mark[i], K[i], require_complex_set(topology_state),
                                      surround_typed_compact(K[i], compact[i]), on[i]);
    if (i) {
      Theorem ends = i == 1 ? logic_and_left(joins) : logic_and_right(joins);
      Symbol ei = unary(require_walk_end(topology_state), w[i]);
      Theorem first = fol_object_congruence(logic_eq_symmetry(logic_and_left(ends)),
                                            set_upair(context.Bvar0, ctx_lift(ei))),
              second = fol_object_congruence(logic_and_right(ends),
                                             set_upair(ctx_lift(end), context.Bvar0)),
              same =
                  topology_equal_chain(topology_equal_chain(first, second),
                                       topology_exact_under(g, set_upair_commutative(end, start)));
      offEnds[i] =
          ear_not_rewrite(offEnds[i], topology_guarded_argument(sets.In, same, mark[i], true));
    }
  }
  Symbol whole = surround_three(K), family = surround_three(es),
         outside = unary(require_plane_complement(topology_state), whole);
  Theorem wholeCompact = topology_implication(
              "compact-union", K[0], set_union2(K[1], K[2]),
              bool_implications_conjoin(
                  compact[0],
                  topology_implication("compact-union", K[1], K[2],
                                       bool_implications_conjoin(compact[1], compact[2])))),
          ex = topology_implication("compact-unbounded-component", whole, whole, wholeCompact);
  Symbol z = fol_witness(get_thm(ex)->y, true);
  Theorem chosen = fol_exists_eliminate(ex), zm = logic_and_left(chosen),
          unbounded = logic_and_left(logic_and_right(chosen));
  Theorem off[3][3];
  for (unsigned i = 0; i < 3; ++i)
    for (unsigned j = 0; j < 3; ++j)
      if (i != j) {
        Symbol h = term(boolean.And, g, set_in(mark[i], K[j]));
        Theorem both = fol_rewrite_reverse(
            bool_implications_conjoin(logic_weaken(h, on[i]), logic_and_right(logic_assume(h))),
            set_intersection_membership(mark[i], K[i], K[j]));
        unsigned lo = i < j ? i : j, hi = i < j ? j : i, index = lo == 0 ? (hi == 1 ? 0 : 1) : 2;
        if (i > j)
          both = fol_rewrite(both, proof_congruence(sets.In, proof_refl(mark[i]),
                                                    set_lattice_commutative(false, K[i], K[j])));
        Theorem endpoint = topology_subset_member(mark[i], set_intersect2(K[lo], K[hi]), commonEnds,
                                                  logic_weaken(h, intersections[index]), both);
        off[i][j] = topology_negate_after_contradiction(
            ear_contradiction(endpoint, logic_weaken(h, offEnds[i]), boolean.False));
      }
  Theorem markedAll =
      bool_implications_conjoin(marked[0], bool_implications_conjoin(marked[1], marked[2]));
  ex = topology_implication(
      "nonempty-three-arcs-grid-separation", X,
      term(
          boolean.Pair, Y,
          term(boolean.Pair, z, term(boolean.Pair, mark[0], term(boolean.Pair, mark[1], mark[2])))),
      bool_implications_conjoin(given, bool_implications_conjoin(markedAll, zm)));
  Symbol triple = fol_witness(get_thm(ex)->y, true);
  chosen = fol_exists_eliminate(ex);
  Theorem payload = logic_and_left(chosen), neg = logic_and_right(chosen),
          data[] = {logic_and_left(payload), logic_and_left(logic_and_right(payload)),
                    logic_and_right(logic_and_right(payload))};
  Symbol cycles[] = {unary(boolean.P0, triple), unary(boolean.P0, unary(boolean.P1, triple)),
                     unary(boolean.P1, unary(boolean.P1, triple))};
  ThmBody negShape = topology_application(get_thm(neg)->y, boolean.Not),
          and1 = topology_application(negShape.x, boolean.And),
          and2 = topology_application(and1.y, boolean.And);
  Symbol atoms[] = {and1.x, and2.x, and2.y},
         notAtoms[] = {unary(boolean.Not, atoms[0]), unary(boolean.Not, atoms[1]),
                       unary(boolean.Not, atoms[2])},
         alt = term(boolean.Or, notAtoms[0], term(boolean.Or, notAtoms[1], notAtoms[2]));
  Theorem alternatives = fol_rewrite(neg, boolean_equation(get_thm(neg)->y, alt, 3, atoms)),
          answers[3];
  unsigned left[] = {0, 0, 1}, right[] = {1, 2, 2};
  for (unsigned i = 0; i < 3; ++i) {
    unsigned ci = 2 - i, a = left[ci], b = right[ci];
    Symbol parent = i ? term(boolean.And, g, term(boolean.Or, notAtoms[1], notAtoms[2])) : g,
           h = term(boolean.And, parent, notAtoms[i]),
           R = unary(require_polygon_trace(topology_state), cycles[ci]),
           U = unary(require_plane_complement(topology_state), R);
    Theorem polygon = logic_weaken(h, logic_and_left(data[ci])), tail = logic_and_right(data[ci]),
            traceEq = logic_weaken(h, logic_and_left(tail)),
            edgeEq = logic_weaken(h, logic_and_right(tail)),
            cover = surround_union_sub(K[a], K[b], whole, surround_inclusion(K, a, h),
                                       surround_inclusion(K, b, h));
    cover = ear_rewrite(cover, fol_object_congruence(logic_eq_symmetry(traceEq),
                                                     set_subset(context.Bvar0, ctx_lift(whole))));
    Theorem ambient = topology_implication("plane-complement-antitone", R, whole, cover),
            zOut = topology_subset_member(z, outside, U, ambient, logic_weaken(h, zm)),
            unboundedCycle = surround_unbounded(z, R, whole, cover, logic_weaken(h, unbounded));
    Theorem noUnion =
        bool_implications_conjoin(logic_weaken(h, off[i][a]), logic_weaken(h, off[i][b]));
    noUnion =
        fol_rewrite_reverse(noUnion, bool_not_or(set_in(mark[i], K[a]), set_in(mark[i], K[b])));
    noUnion = fol_rewrite_reverse(
        noUnion,
        proof_diagonal_congruence(boolean.Not, set_union2_membership(mark[i], K[a], K[b])));
    noUnion = ear_not_rewrite(
        noUnion, topology_guarded_argument(sets.In, logic_eq_symmetry(traceEq), mark[i], true));
    Theorem pm = fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(h, typed[i]), noUnion),
                                     topology_complement_member(mark[i], R)),
            bounded = topology_implication(
                "compact-separated-trapped", R, term(boolean.Pair, z, mark[i]),
                bool_implications_conjoin(
                    topology_implication("grid-polygon-compact", cycles[ci], Y, polygon),
                    bool_implications_conjoin(
                        zOut, bool_implications_conjoin(
                                  unboundedCycle, bool_implications_conjoin(
                                                      pm, logic_and_right(logic_assume(h)))))));
    Theorem edgeSub = surround_union_sub(es[a], es[b], family, surround_inclusion(es, a, h),
                                         surround_inclusion(es, b, h));
    edgeSub =
        ear_rewrite(edgeSub, fol_object_congruence(logic_eq_symmetry(edgeEq),
                                                   set_subset(context.Bvar0, ctx_lift(family))));
    Theorem onWhole = surround_three_member(mark[i], K, i, logic_weaken(h, on[i]));
    answers[i] = fol_exists_intro(
        law.y, term(boolean.Pair, cycles[ci], mark[i]),
        bool_implications_conjoin(
            polygon,
            bool_implications_conjoin(edgeSub, bool_implications_conjoin(onWhole, bounded))));
  }
  Theorem result = logic_or_cases(
      alternatives, answers[0],
      logic_or_cases(logic_and_right(logic_assume(
                         term(boolean.And, g, term(boolean.Or, notAtoms[1], notAtoms[2])))),
                     answers[1], answers[2]));
  surround_end(&s);
  return result;
}
static Theorem surround_part_subset(Symbol a, Symbol b, Theorem same, bool right) {
  Symbol g = get_thm(same)->x;
  Theorem sub = logic_from_truth(g, union_inclusion(a, b, right));
  return ear_rewrite(
      sub, fol_object_congruence(same, set_subset(ctx_lift(right ? b : a), context.Bvar0)));
}
static Theorem surround_upair(Theorem a, Theorem b) {
  ThmBody x = topology_application(get_thm(a)->y, equality_axioms.Eq),
          y = topology_application(get_thm(b)->y, equality_axioms.Eq);
  return topology_equal_chain(fol_object_congruence(a, set_upair(context.Bvar0, ctx_lift(y.x))),
                              fol_object_congruence(b, set_upair(ctx_lift(x.y), context.Bvar0)));
}
/* A subset of the cycle meets its external ear only at the ear endpoints. */
static Theorem surround_ear_meet(Symbol A, Symbol C, Symbol P, Symbol R, Symbol ends, Theorem sub,
                                 Theorem reversed, Theorem contact) {
  Symbol g = get_thm(sub)->x, inter = set_intersect2(A, C), p = set_subset_witness(inter, ends),
         h = term(boolean.And, g, set_in(p, inter));
  Theorem parts =
              fol_rewrite(logic_and_right(logic_assume(h)), set_intersection_membership(p, A, C)),
          onR = topology_subset_member(p, A, R, logic_weaken(h, sub), logic_and_left(parts)),
          onP = ear_rewrite(logic_and_right(parts),
                            topology_guarded_argument(sets.In, logic_weaken(h, reversed), p, true)),
          both = fol_rewrite_reverse(bool_implications_conjoin(onP, onR),
                                     set_intersection_membership(p, P, R));
  both = ear_rewrite(both, topology_guarded_argument(sets.In, logic_weaken(h, contact), p, true));
  return set_subset_intro(inter, ends, logic_curry(both));
}
PROFILE_STATIC_PROOF(grid_two_connected_cycle_reduction, (void), ()) {
  const char *deps[] = {"grid-two-connected-cycle",
                        "grid-polygon-two-connected",
                        "grid-two-connected-ear",
                        "grid-polygon-cut-vertices",
                        "nontrivial-grid-walk-endpoints",
                        "grid-theta-trapped-cycle",
                        "reverse-walk-simple",
                        "reverse-walk-endpoints",
                        "reverse-walk-trace",
                        "reverse-walk-graph",
                        "reverse-grid-walk-edges",
                        "reverse-walk-edge-set",
                        "nontrivial-walk-edge-set-support",
                        "polygon-edge-set-support"};
  for (unsigned i = 0; i < 14; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  SurroundScopes s;
  surround_scopes(&s);
  ThmBody law = conn_law("grid-two-connected-cycle-reduction"),
          goals = topology_application(law.y, boolean.Or);
  Symbol g = law.x;
  Theorem conn = logic_assume(g), ex = topology_implication("grid-two-connected-cycle", X, Y, conn);
  Symbol cycle = fol_witness(get_thm(ex)->y, true),
         H = unary(require_polygon_edge_set(topology_state), cycle),
         R = unary(require_polygon_trace(topology_state), cycle);
  Theorem chosen = fol_exists_eliminate(ex), poly = logic_and_left(chosen),
          contained = logic_and_right(chosen);
  Symbol equal = eq_value(X, H), yes = term(boolean.And, g, equal),
         no = term(boolean.And, g, unary(boolean.Not, equal));
  Theorem exact = fol_exists_intro(
              goals.x, cycle,
              bool_implications_conjoin(logic_weaken(yes, poly),
                                        logic_eq_symmetry(logic_and_right(logic_assume(yes))))),
          left = logic_or_intro(exact, goals.y, false);
  Theorem cycleConn =
      topology_implication("grid-polygon-two-connected", cycle, Y, logic_weaken(no, poly));
  ex = topology_implication(
      "grid-two-connected-ear", term(boolean.Pair, X, H), Y,
      bool_implications_conjoin(
          logic_weaken(no, conn),
          bool_implications_conjoin(cycleConn,
                                    bool_implications_conjoin(logic_weaken(no, contained),
                                                              logic_and_right(logic_assume(no))))));
  Symbol P = fol_witness(get_thm(ex)->y, true),
         pTrace = unary(require_walk_trace(topology_state), P),
         u = unary(require_walk_start(topology_state), P),
         v = unary(require_walk_end(topology_state), P);
  chosen = fol_exists_eliminate(ex);
  Theorem simple = logic_and_left(chosen), rest = logic_and_right(chosen),
          mixed = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem nonzero = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem different = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem contact = logic_and_left(rest), edgeSub = logic_and_left(logic_and_right(rest)),
          valid = ear_valid(P, simple), natural = ear_natural(P, valid);
  ThmBody mixedApp = topology_application(get_thm(mixed)->y, require_walk_edges(topology_state));
  Symbol gridBody = term(require_grid_edge(topology_state), context.Bvar0, ctx_lift(Y));
  Theorem edges = ear_map_edges(P, mixedApp.y, gridBody, mixed, prune_take_left, NULL),
          vertices = topology_implication(
              "nontrivial-grid-walk-endpoints", P, Y,
              bool_implications_conjoin(valid, bool_implications_conjoin(nonzero, edges))),
          familyVertices[2];
  Symbol points[] = {u, v};
  for (unsigned i = 0; i < 2; ++i) {
    Theorem member = fol_rewrite_reverse(
        logic_or_intro(same_under(no, points[i]), eq_value(points[i], points[1 - i]), i == 1),
        set_upair_membership(points[i], u, v));
    member = ear_rewrite(
        member, topology_guarded_argument(sets.In, logic_eq_symmetry(contact), points[i], true));
    member = logic_and_right(
        fol_rewrite(member, set_intersection_membership(points[i], pTrace, set_bigunion(H))));
    familyVertices[i] = fol_rewrite_reverse(
        bool_implications_conjoin(i ? logic_and_right(vertices) : logic_and_left(vertices), member),
        topology_opened(require_grid_family_vertex(topology_state), points[i],
                        term(boolean.Pair, H, Y)));
  }
  ex = topology_implication(
      "grid-polygon-cut-vertices", cycle, term(boolean.Pair, Y, term(boolean.Pair, u, v)),
      bool_implications_conjoin(
          logic_weaken(no, poly),
          bool_implications_conjoin(bool_implications_conjoin(familyVertices[0], familyVertices[1]),
                                    different)));
  Symbol cut = fol_witness(get_thm(ex)->y, true), a = unary(boolean.P0, cut),
         b = unary(boolean.P1, cut), c = unary(require_reverse_walk(topology_state), P),
         w[] = {a, b, c},
         K[] = {unary(require_walk_trace(topology_state), a),
                unary(require_walk_trace(topology_state), b),
                unary(require_walk_trace(topology_state), c)},
         es[] = {unary(require_walk_edge_set(topology_state), a),
                 unary(require_walk_edge_set(topology_state), b),
                 unary(require_walk_edge_set(topology_state), c)};
  chosen = fol_exists_eliminate(ex);
  Theorem simples = logic_and_left(chosen);
  rest = logic_and_right(chosen);
  Theorem allEdges = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem ends = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem nonzeros = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem abContact = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem traceUnion = logic_and_left(rest), edgeUnion = logic_and_right(rest),
          aEnds = logic_and_left(ends), bEnds = logic_and_right(ends),
          revEnds = topology_implication("reverse-walk-endpoints", P, P, natural),
          revTrace = topology_implication("reverse-walk-trace", P, P, valid),
          revEdges = topology_implication("reverse-grid-walk-edges", P, Y,
                                          bool_implications_conjoin(natural, edges)),
          revSimple = topology_implication("reverse-walk-simple", P, P, simple),
          revLength =
              logic_and_left(logic_from_truth(no, topology_truth("reverse-walk-graph", P, P))),
          revNonzero = ear_not_rewrite(
              nonzero, topology_guarded_argument(equality_axioms.Eq, logic_eq_symmetry(revLength),
                                                 boolean.False, false));
  Theorem shapes = bool_implications_conjoin(
      bool_implications_conjoin(
          logic_and_left(simples),
          bool_implications_conjoin(logic_and_left(allEdges), logic_and_left(nonzeros))),
      bool_implications_conjoin(
          bool_implications_conjoin(
              logic_and_right(simples),
              bool_implications_conjoin(logic_and_right(allEdges), logic_and_right(nonzeros))),
          bool_implications_conjoin(revSimple, bool_implications_conjoin(revEdges, revNonzero))));
  Theorem
      joinAB = bool_implications_conjoin(
          topology_equal_chain(logic_and_right(aEnds), logic_eq_symmetry(logic_and_left(bEnds))),
          topology_equal_chain(logic_and_right(bEnds), logic_eq_symmetry(logic_and_left(aEnds)))),
      joinAC = bool_implications_conjoin(
          topology_equal_chain(logic_and_right(aEnds), logic_eq_symmetry(logic_and_left(revEnds))),
          topology_equal_chain(logic_and_right(revEnds), logic_eq_symmetry(logic_and_left(aEnds))));
  Symbol common = set_upair(unary(require_walk_start(topology_state), a),
                            unary(require_walk_end(topology_state), a));
  Theorem commonEq =
      logic_eq_symmetry(surround_upair(logic_and_left(aEnds), logic_and_right(aEnds)));
  abContact = topology_equal_chain(abContact, commonEq);
  Theorem abSubset = ear_rewrite(
              logic_from_truth(no, set_subset_reflexive(set_intersect2(K[0], K[1]))),
              fol_object_congruence(
                  abContact, set_subset(ctx_lift(set_intersect2(K[0], K[1])), context.Bvar0))),
          aSub = surround_part_subset(K[0], K[1], traceUnion, false),
          bSub = surround_part_subset(K[0], K[1], traceUnion, true),
          support =
              topology_implication("polygon-edge-set-support", cycle, Y, logic_weaken(no, poly));
  contact = ear_rewrite(
      contact,
      fol_object_congruence(support, eq_value(set_intersect2(ctx_lift(pTrace), context.Bvar0),
                                              ctx_lift(set_upair(u, v)))));
  contact = topology_equal_chain(contact, commonEq);
  Theorem acSubset = surround_ear_meet(K[0], K[2], pTrace, R, common, aSub, revTrace, contact),
          bcSubset = surround_ear_meet(K[1], K[2], pTrace, R, common, bSub, revTrace, contact),
          theta = bool_implications_conjoin(
              shapes, bool_implications_conjoin(
                          bool_implications_conjoin(joinAB, joinAC),
                          bool_implications_conjoin(
                              abSubset, bool_implications_conjoin(acSubset, bcSubset))));
  ex = topology_implication("grid-theta-trapped-cycle",
                            term(boolean.Pair, a, term(boolean.Pair, b, c)), Y, theta);
  Symbol witness = fol_witness(get_thm(ex)->y, true), polygon = unary(boolean.P0, witness),
         point = unary(boolean.P1, witness);
  chosen = fol_exists_eliminate(ex);
  Theorem chosenPoly = logic_and_left(chosen);
  rest = logic_and_right(chosen);
  Theorem chosenSub = logic_and_left(rest), pointFacts = logic_and_right(rest), subs[3];
  subs[0] =
      topology_subset_chain(es[0], H, X, surround_part_subset(es[0], es[1], edgeUnion, false),
                            logic_weaken(no, contained));
  subs[1] =
      topology_subset_chain(es[1], H, X, surround_part_subset(es[0], es[1], edgeUnion, true),
                            logic_weaken(no, contained));
  Theorem revSet = topology_implication(
      "reverse-walk-edge-set", P, Y,
      bool_implications_conjoin(valid, bool_implications_conjoin(nonzero, edges)));
  subs[2] = ear_rewrite(edgeSub, fol_object_congruence(logic_eq_symmetry(revSet),
                                                       set_subset(context.Bvar0, ctx_lift(X))));
  Theorem allSub = surround_union_sub(es[0], set_union2(es[1], es[2]), X, subs[0],
                                      surround_union_sub(es[1], es[2], X, subs[1], subs[2]));
  chosenSub = topology_subset_chain(unary(require_polygon_edge_set(topology_state), polygon),
                                    surround_three(es), X, chosenSub, allSub);
  Theorem traceSubs[3];
  Theorem nonzeros3[] = {logic_and_left(nonzeros), logic_and_right(nonzeros), revNonzero},
          simple3[] = {logic_and_left(simples), logic_and_right(simples), revSimple};
  for (unsigned i = 0; i < 3; ++i) {
    Theorem eqSupport =
        topology_implication("nontrivial-walk-edge-set-support", w[i], w[i],
                             bool_implications_conjoin(ear_valid(w[i], simple3[i]), nonzeros3[i]));
    traceSubs[i] = ear_rewrite(
        prune_support_subset(es[i], X, subs[i]),
        fol_object_congruence(eqSupport, set_subset(context.Bvar0, ctx_lift(set_bigunion(X)))));
  }
  Theorem traceSub = surround_union_sub(
              K[0], set_union2(K[1], K[2]), set_bigunion(X), traceSubs[0],
              surround_union_sub(K[1], K[2], set_bigunion(X), traceSubs[1], traceSubs[2])),
          on = topology_subset_member(point, surround_three(K), set_bigunion(X), traceSub,
                                      logic_and_left(pointFacts)),
          reduction = fol_exists_intro(
              goals.y, witness,
              bool_implications_conjoin(
                  chosenPoly,
                  bool_implications_conjoin(
                      chosenSub, bool_implications_conjoin(on, logic_and_right(pointFacts))))),
          right = logic_or_intro(reduction, goals.x, true),
          result = logic_or_cases(logic_from_truth(g, proof_symm(bool_or_complement(equal))), left,
                                  right);
  surround_end(&s);
  return result;
}
static Theorem surround_candidate(Symbol E, Symbol grid, Symbol H, Theorem subset, Theorem conn,
                                  Theorem preserved) {
  Theorem def = topology_opened(require_grid_surrounding_candidate(topology_state), H,
                                term(boolean.Pair, E, grid));
  return fol_rewrite_reverse(
      bool_implications_conjoin(subset, bool_implications_conjoin(conn, preserved)), def);
}
PROFILE_STATIC_PROOF(grid_two_connected_surrounding, (void), ()) {
  const char *deps[] = {"grid-two-connected-cycle-reduction", "grid-interior-pruning",
                        "grid-prune-geometry", "polygon-edge-set-support"};
  for (unsigned i = 0; i < 4; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state, set_theory_challenge("minimum-value"));
  require_cardinal_theorem(topology_state, cardinal_challenge("finite-proper-subset-cardinality"));
  SurroundScopes s;
  surround_scopes(&s);
  FolFold candidateFold;
  Symbol candidate = require_grid_surrounding_candidate(topology_state);
  fol_fold_begin(&candidateFold, candidate);
  ThmBody law = conn_law("grid-two-connected-surrounding");
  Symbol g = law.x,
         originalTrapped = unary(require_trapped_points(topology_state), set_bigunion(X)),
         env0 = term(boolean.Pair, X, Y),
         predicate = term(candidate, context.Bvar0, ctx_lift(env0)),
         value = unary(require_cardinality(topology_state), context.Bvar0);
  Theorem conn = logic_assume(g),
          self = surround_candidate(X, Y, X, logic_from_truth(g, set_subset_reflexive(X)), conn,
                                    logic_from_truth(g, set_subset_reflexive(originalTrapped))),
          ex = fol_exists_intro(quant_exists(predicate), X, self),
          minimum = topology_walk_set_apply("minimum-value", predicate, value, ex);
  Symbol H = fol_witness(get_thm(minimum)->y, true);
  Theorem selected = fol_exists_eliminate(minimum),
          candidateH = ear_match(logic_and_left(selected), term(candidate, H, env0)),
          minimal = logic_and_right(selected),
          parts = fol_rewrite(candidateH, topology_opened(candidate, H, env0)),
          contained = logic_and_left(parts), rest = logic_and_right(parts),
          connH = logic_and_left(rest), preserved = logic_and_right(rest),
          outcomes = topology_implication("grid-two-connected-cycle-reduction", H, Y, connH);
  ThmBody choices = topology_application(get_thm(outcomes)->y, boolean.Or);
  Symbol left = term(boolean.And, g, choices.x), right = term(boolean.And, g, choices.y);
  Theorem resultCases[2];
  Symbol w = fol_witness(choices.x, true);
  Theorem chosen = fol_exists_eliminate(logic_and_right(logic_assume(left))),
          poly = logic_and_left(chosen), equal = logic_and_right(chosen);
  Symbol trace = unary(require_polygon_trace(topology_state), w);
  Theorem subset = ear_rewrite(logic_weaken(left, contained),
                               fol_object_congruence(logic_eq_symmetry(equal),
                                                     set_subset(context.Bvar0, ctx_lift(X)))),
          support = topology_implication("polygon-edge-set-support", w, Y, poly),
          bigSame = topology_equal_chain(
              fol_object_congruence(logic_eq_symmetry(equal), set_bigunion(context.Bvar0)),
              support),
          trapSame = fol_object_congruence(
              bigSame, unary(require_trapped_points(topology_state), context.Bvar0));
  Symbol goal = get_thm(fol_evaluate(w, fol_body(law.y, true)))->f,
         all = topology_application(topology_application(goal, boolean.And).y, boolean.And).y,
         p = fol_witness(all, false);
  ThmBody at =
      topology_application(get_thm(fol_evaluate(p, fol_body(all, false)))->f, boolean.Impl);
  Symbol local = term(boolean.And, left, at.x);
  Theorem oldMember = fol_rewrite_reverse(logic_and_right(logic_assume(local)),
                                          topology_trapped_member(p, set_bigunion(X))),
          newMember = topology_subset_member(
              p, originalTrapped, unary(require_trapped_points(topology_state), set_bigunion(H)),
              logic_weaken(local, preserved), oldMember);
  newMember = ear_rewrite(
      newMember, topology_guarded_argument(sets.In, logic_weaken(local, trapSame), p, true));
  Theorem implication = fol_rewrite(newMember, topology_trapped_member(p, trace)),
          every = fol_all_intro(all, logic_curry(ear_match(implication, at.y)));
  resultCases[0] = fol_exists_intro(
      law.y, w, bool_implications_conjoin(poly, bool_implications_conjoin(subset, every)));
  Symbol pair = fol_witness(choices.y, true);
  w = unary(boolean.P0, pair);
  p = unary(boolean.P1, pair);
  chosen = fol_exists_eliminate(logic_and_right(logic_assume(right)));
  poly = logic_and_left(chosen);
  rest = logic_and_right(chosen);
  Theorem cycleSub = logic_and_left(rest), pointFacts = logic_and_right(rest);
  PruneView v = prune_view(H, w, Y);
  Theorem pruned = topology_implication(
              "grid-interior-pruning", term(boolean.Pair, H, w), Y,
              bool_implications_conjoin(logic_weaken(right, connH),
                                        bool_implications_conjoin(poly, cycleSub))),
          sub = logic_and_left(pruned);
  rest = logic_and_right(logic_and_right(pruned));
  Theorem newConn = logic_and_left(rest), newPreserved = logic_and_right(rest),
          totalSubset = topology_subset_chain(v.N, H, X, sub, logic_weaken(right, contained)),
          totalPreserved = topology_subset_chain(
              originalTrapped, unary(require_trapped_points(topology_state), set_bigunion(H)),
              unary(require_trapped_points(topology_state), set_bigunion(v.N)),
              logic_weaken(right, preserved), newPreserved),
          newCandidate = surround_candidate(X, Y, v.N, totalSubset, newConn, totalPreserved);
  Theorem oldDetails =
              fol_rewrite(logic_weaken(right, connH),
                          topology_opened(require_grid_two_connected(topology_state), H, Y)),
          finite = logic_and_left(oldDetails), family = logic_and_left(logic_and_right(oldDetails)),
          geometry = topology_implication(
              "grid-prune-geometry", term(boolean.Pair, H, w), Y,
              bool_implications_conjoin(family, bool_implications_conjoin(poly, cycleSub))),
          disjoint = logic_and_right(logic_and_right(logic_and_right(geometry)));
  Symbol same = eq_value(v.N, H), bad = term(boolean.And, right, same);
  Theorem onNew = ear_rewrite(
              logic_weaken(bad, logic_and_left(pointFacts)),
              fol_object_congruence(logic_eq_symmetry(logic_and_right(logic_assume(bad))),
                                    set_in(ctx_lift(p), set_bigunion(context.Bvar0)))),
          off = set_disjoint_member(set_bigunion(v.N), v.T, p, logic_weaken(bad, disjoint), onNew),
          different = topology_negate_after_contradiction(ear_contradiction(
              logic_weaken(bad, logic_and_right(pointFacts)), off, boolean.False)),
          smaller = fol_apply_bounded(
              logic_from_truth(right,
                               topology_cardinal_truth("finite-proper-subset-cardinality", v.N, H)),
              bool_implications_conjoin(finite, bool_implications_conjoin(sub, different)), NULL),
          denied = fol_apply_bounded(fol_all_eliminate(logic_weaken(right, minimal), v.N),
                                     newCandidate, NULL);
  resultCases[1] = ear_contradiction(smaller, denied, law.y);
  Theorem result = logic_or_cases(outcomes, resultCases[0], resultCases[1]);
  fol_fold_end(&candidateFold);
  surround_end(&s);
  return result;
}
