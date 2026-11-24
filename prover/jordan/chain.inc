#include "definitions/jordan/chain.h"
/* The topological half of chain surgery, separated from the finite index
 * argument. A common exterior point is chosen once for all three cycles. */
PROFILE_STATIC_PROOF(three_cycle_trapped_cover, (void), ()) {
  const char *deps[] = {"three-cycle-joining",
                        "grid-polygon-compact",
                        "compact-union",
                        "compact-unbounded-component",
                        "plane-complement-antitone",
                        "path-component-monotone",
                        "bounded-subset",
                        "compact-separated-trapped",
                        "path-component-equal"};
  for (unsigned i = 0; i < sizeof(deps) / sizeof(*deps); ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  SurroundScopes s;
  surround_scopes(&s);
  ThmBody law = conn_law("three-cycle-trapped-cover");
  Symbol g = law.x;
  Symbol w[] = {boolean.P0, unary(boolean.P0, boolean.P1),
                unary(boolean.P1, boolean.P1)},
         grid = unary(boolean.P0, Y), data = unary(boolean.P1, Y),
         families = unary(boolean.P0, data), p = unary(boolean.P1, data), K[3],
         U[3], T[3];
  Theorem given = logic_assume(g), polys = logic_and_left(given),
          rest = logic_and_right(given), geometry = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem equations = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem trapped = logic_and_left(rest), off = logic_and_right(rest),
          poly[] = {logic_and_left(polys),
                    logic_and_left(logic_and_right(polys)),
                    logic_and_right(logic_and_right(polys))},
          compact[3], pm[3];
  for (unsigned i = 0; i < 3; ++i) {
    K[i] = unary(require_polygon_trace(topology_state), w[i]);
    U[i] = unary(require_plane_complement(topology_state), K[i]);
    T[i] = unary(require_trapped_points(topology_state), K[i]);
    compact[i] =
        topology_implication("grid-polygon-compact", w[i], grid, poly[i]);
  }
  Theorem original = fol_rewrite(trapped, topology_trapped_member(p, K[0]));
  pm[0] = logic_and_left(original);
  pm[1] = logic_and_left(off);
  pm[2] = logic_and_right(off);
  Symbol whole = surround_three(K),
         outside = unary(require_plane_complement(topology_state), whole);
  Theorem allCompact = topology_implication(
      "compact-union", K[0], set_union2(K[1], K[2]),
      bool_implications_conjoin(
          compact[0], topology_implication(
                          "compact-union", K[1], K[2],
                          bool_implications_conjoin(compact[1], compact[2]))));
  Theorem ex = topology_implication("compact-unbounded-component", whole, whole,
                                    allCompact),
          chosen = fol_exists_eliminate(ex);
  Symbol z = fol_witness(get_thm(ex)->y, true);
  Theorem zm = logic_and_left(chosen),
          unbounded = logic_and_left(logic_and_right(chosen)), zout[3], zu[3];
  for (unsigned i = 0; i < 3; ++i) {
    Theorem sub = surround_inclusion(K, i, g),
            ambient = topology_implication("plane-complement-antitone", K[i],
                                           whole, sub);
    zout[i] = topology_subset_member(z, outside, U[i], ambient, zm);
    zu[i] = surround_unbounded(z, K[i], whole, sub, unbounded);
  }
  /* Assume neither replacement traps p. Compactness then places p in the
   * component of z for both replacements. */
  Symbol want = law.y, h = term(boolean.And, g, unary(boolean.Not, want));
  Theorem neither = fol_rewrite(logic_and_right(logic_assume(h)),
                                bool_not_or(set_in(p, T[1]), set_in(p, T[2]))),
          paths[2];
  for (unsigned i = 1; i < 3; ++i) {
    Symbol cz = term(require_path_component(topology_state), z, U[i]),
           test = set_in(p, cz),
           k = term(boolean.And, h, unary(boolean.Not, test));
    Theorem noTrap = logic_weaken(k, i == 1 ? logic_and_left(neither)
                                            : logic_and_right(neither));
    Theorem isTrapped = topology_implication(
        "compact-separated-trapped", K[i], term(boolean.Pair, z, p),
        bool_implications_conjoin(
            logic_weaken(k, compact[i]),
            bool_implications_conjoin(
                logic_weaken(k, zout[i]),
                bool_implications_conjoin(
                    logic_weaken(k, zu[i]),
                    bool_implications_conjoin(
                        logic_weaken(k, pm[i]),
                        logic_and_right(logic_assume(k)))))));
    Theorem nn = topology_negate_after_contradiction(
        ear_contradiction(isTrapped, noTrap, boolean.False));
    Theorem member = fol_rewrite(nn, proof_equation_symm(proof_instantiate(
                                         boolean.involution, test, Y)));
    Theorem zp = logic_and_right(
        fol_rewrite(member, topology_component_member(p, z, U[i])));
    paths[i - 1] = topology_implication("path-joined-symmetric",
                                        term(boolean.Pair, z, p), U[i], zp);
  }
  Theorem joined = topology_implication(
      "three-cycle-joining", X,
      term(boolean.Pair, grid,
           term(boolean.Pair, families, term(boolean.Pair, p, z))),
      bool_implications_conjoin(
          logic_weaken(h, polys),
          bool_implications_conjoin(
              logic_weaken(h, geometry),
              bool_implications_conjoin(
                  logic_weaken(h, equations),
                  bool_implications_conjoin(
                      bool_implications_conjoin(logic_weaken(h, pm[0]),
                                                logic_weaken(h, zout[0])),
                      bool_implications_conjoin(paths[0], paths[1]))))));
  Theorem same = topology_implication("path-component-equal",
                                      term(boolean.Pair, p, z), U[0], joined),
          bounded =
              ear_rewrite(logic_weaken(h, logic_and_right(original)),
                          fol_object_congruence(
                              same, unary(require_plane_bounded(topology_state),
                                          context.Bvar0))),
          nn = topology_negate_after_contradiction(ear_contradiction(
              bounded, logic_weaken(h, zu[0]), boolean.False));
  Theorem result = fol_rewrite(
      nn, proof_equation_symm(proof_instantiate(boolean.involution, want, Y)));
  surround_end(&s);
  return result;
}

PROFILE_STATIC_PROOF(grid_cycle_bridge_decrease, (void), ()) {
  const char *deps[] = {"grid-marked-edge-crosscut",
                        "three-cycle-trapped-cover", "polygon-edge-set-support",
                        "polygon-edge-set-finite", "plane-complement-antitone"};
  for (unsigned i = 0; i < sizeof(deps) / sizeof(*deps); ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  require_cardinal_theorem(topology_state,
                           cardinal_challenge("finite-difference-decrease"));
  SurroundScopes s;
  surround_scopes(&s);
  FolFold folds[3];
  FolOperator ops[] = {{require_grid_family_joined(topology_state), 0, 2},
                       {require_grid_crosscut(topology_state), 0, 2},
                       {require_grid_component_bridge(topology_state), 0, 2}};
  fol_operators_begin(folds, 3, ops);
  ThmBody law = conn_law("grid-cycle-bridge-decrease");
  Symbol g = law.x, c = boolean.P0, path = boolean.P1,
         grid = unary(boolean.P0, Y), data = unary(boolean.P1, Y),
         marks = unary(boolean.P0, data), e = unary(boolean.P0, marks),
         f = unary(boolean.P1, marks), tail = unary(boolean.P1, data),
         B = unary(boolean.P0, tail), p = unary(boolean.P1, tail),
         F = unary(require_polygon_edge_set(topology_state), c),
         whole = set_union2(F, B),
         E = unary(require_walk_edge_set(topology_state), path);
  Theorem given = logic_assume(g), bridge = logic_and_left(given),
          rest = logic_and_right(given), inB = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem eOff = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem fOff = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem pm = logic_and_left(rest), trapped = logic_and_right(rest),
          poly = logic_and_left(bridge);
  Theorem originalMarks = logic_and_left(logic_and_right(
              logic_and_right(logic_and_right(logic_and_right(bridge))))),
          markIn[] = {logic_and_left(originalMarks),
                      logic_and_left(logic_and_right(originalMarks))},
          markOff[] = {eOff, fOff};
  proof_profile_enter("chain marked selection");
  Theorem ex = topology_implication("grid-marked-edge-crosscut", X,
                                    term(boolean.Pair, grid, marks), bridge);
  Symbol witness = fol_witness(get_thm(ex)->y, true),
         q = unary(boolean.P0, witness), details = unary(boolean.P1, witness),
         arms = unary(boolean.P0, details), cycles = unary(boolean.P1, details),
         A[] = {unary(boolean.P0, arms), unary(boolean.P1, arms)},
         w[] = {unary(boolean.P0, cycles), unary(boolean.P1, cycles)},
         Q = unary(require_walk_edge_set(topology_state), q), R[2];
  Theorem chosen = fol_exists_eliminate(ex);
  rest = logic_and_right(chosen);
  Theorem qSub = logic_and_left(rest);
  rest = logic_and_right(rest);
  rest = logic_and_right(rest);
  Theorem polys = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem geometry = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem equations = logic_and_left(rest), omissions = logic_and_right(rest),
          eqF = logic_and_left(equations),
          eqR[] = {logic_and_left(logic_and_right(equations)),
                   logic_and_right(logic_and_right(equations))},
          polyR[] = {logic_and_left(polys), logic_and_right(polys)}, subR[2],
          offR[2];
  proof_profile_leave();
  proof_profile_enter("chain replacement containment");
  Theorem qInB =
              topology_subset_chain(Q, E, B, ear_match(qSub, set_subset(Q, E)),
                                    ear_match(inB, set_subset(E, B))),
          bWhole = logic_from_truth(g, union_inclusion(F, B, true));
  for (unsigned i = 0; i < 2; ++i) {
    R[i] = unary(require_polygon_edge_set(topology_state), w[i]);
    Theorem aF = surround_part_subset(A[0], A[1], logic_eq_symmetry(eqF),
                                      i != 0),
            aWhole = topology_subset_chain(
                A[i], F, whole, aF,
                logic_from_truth(g, union_inclusion(F, B, false))),
            qWhole = topology_subset_chain(Q, B, whole, qInB, bWhole),
            covered = surround_union_sub(A[i], Q, whole, aWhole, qWhole);
    subR[i] = ear_rewrite(
        covered,
        fol_object_congruence(logic_eq_symmetry(eqR[i]),
                              set_subset(context.Bvar0, ctx_lift(whole))));
    Theorem support = topology_implication("polygon-edge-set-support", w[i],
                                           grid, polyR[i]),
            supportSub = prune_support_subset(R[i], whole, subR[i]);
    supportSub = ear_rewrite(
        supportSub,
        fol_object_congruence(
            support, set_subset(context.Bvar0, ctx_lift(set_bigunion(whole)))));
    Symbol tr = unary(require_polygon_trace(topology_state), w[i]),
           u = unary(require_plane_complement(topology_state), tr);
    Theorem ambient = topology_implication("plane-complement-antitone", tr,
                                           set_bigunion(whole), supportSub);
    offR[i] = topology_subset_member(
        p, unary(require_plane_complement(topology_state), set_bigunion(whole)),
        u, ambient, pm);
  }
  proof_profile_leave();
  proof_profile_enter("chain trapped selection");
  Theorem alternatives = topology_implication(
      "three-cycle-trapped-cover",
      term(boolean.Pair, c, term(boolean.Pair, w[0], w[1])),
      term(boolean.Pair, grid,
           term(boolean.Pair,
                term(boolean.Pair, A[0], term(boolean.Pair, A[1], Q)), p)),
      bool_implications_conjoin(
          bool_implications_conjoin(poly, polys),
          bool_implications_conjoin(
              geometry, bool_implications_conjoin(
                            equations, bool_implications_conjoin(
                                           trapped, bool_implications_conjoin(
                                                        offR[0], offR[1]))))));
  proof_profile_leave();
  proof_profile_enter("chain strict decrease");
  Theorem finite = logic_from_truth(
              g, topology_truth("polygon-edge-set-finite", c, c)),
          smaller[2];
  ThmBody omissionCases =
      topology_application(get_thm(omissions)->y, boolean.Or);
  Symbol om[] = {omissionCases.x, omissionCases.y}, mark[] = {e, f};
  for (unsigned i = 0; i < 2; ++i) {
    Theorem branches[2];
    for (unsigned j = 0; j < 2; ++j) {
      Symbol h = term(boolean.And, g, om[j]);
      unsigned k = i ^ j;
      Theorem absent = i ? logic_and_right(logic_and_right(logic_assume(h)))
                         : logic_and_left(logic_and_right(logic_assume(h))),
              outside = fol_rewrite_reverse(
                  bool_implications_conjoin(logic_weaken(h, markIn[k]),
                                            logic_weaken(h, markOff[k])),
                  set_difference_membership(mark[k], F, B)),
              premise = bool_implications_conjoin(
                  logic_weaken(h, finite),
                  bool_implications_conjoin(
                      logic_weaken(h, subR[i]),
                      bool_implications_conjoin(outside, absent)));
      branches[j] = fol_apply_bounded(
          logic_from_truth(
              h, topology_cardinal_truth("finite-difference-decrease",
                                         term(boolean.Pair, F, R[i]),
                                         term(boolean.Pair, B, mark[k]))),
          premise, NULL);
    }
    smaller[i] = logic_or_cases(omissions, branches[0], branches[1]);
  }
  proof_profile_leave();
  proof_profile_enter("chain final witness");
  ThmBody choices = topology_application(get_thm(alternatives)->y, boolean.Or);
  Symbol trappedIn[] = {choices.x, choices.y};
  Theorem answer[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = term(boolean.And, g, trappedIn[i]);
    answer[i] = fol_exists_intro(
        law.y, w[i],
        bool_implications_conjoin(
            logic_weaken(h, polyR[i]),
            bool_implications_conjoin(
                logic_weaken(h, subR[i]),
                bool_implications_conjoin(logic_and_right(logic_assume(h)),
                                          logic_weaken(h, smaller[i])))));
  }
  Theorem result = logic_or_cases(alternatives, answer[0], answer[1]);
  proof_profile_leave();
  fol_operators_end(folds, 3);
  surround_end(&s);
  return result;
}

PROFILE_STATIC_PROOF(grid_trapping_cycle_minimum, (void), ()) {
  require_topology_theorem(topology_state,
                           jordan_challenge("grid-two-connected-surrounding"));
  require_set_theory_theorem(topology_state,
                             set_theory_challenge("minimum-value"));
  SurroundScopes s;
  surround_scopes(&s);
  FolFold fold;
  Symbol candidate = require_grid_trapping_cycle(topology_state);
  fol_fold_begin(&fold, candidate);
  ThmBody law = conn_law("grid-trapping-cycle-minimum");
  Symbol g = law.x, grid = unary(boolean.P0, Y), tail = unary(boolean.P1, Y),
         p = unary(boolean.P0, tail), B = unary(boolean.P1, tail),
         env = term(boolean.Pair, X, term(boolean.Pair, grid, p));
  Theorem given = logic_assume(g),
          ex = topology_implication("grid-two-connected-surrounding", X, grid,
                                    logic_and_left(given));
  Symbol c = fol_witness(get_thm(ex)->y, true);
  Theorem chosen = fol_exists_eliminate(ex), poly = logic_and_left(chosen),
          rest = logic_and_right(chosen), sub = logic_and_left(rest),
          all = logic_and_right(rest);
  Theorem ptrap = fol_rewrite(logic_and_right(given),
                              topology_trapped_member(p, set_bigunion(X))),
          inside = fol_apply_bounded(fol_all_eliminate(all, p), ptrap, NULL),
          trapped = fol_rewrite_reverse(
              inside, topology_trapped_member(
                          p, unary(require_polygon_trace(topology_state), c))),
          witness = fol_rewrite_reverse(
              bool_implications_conjoin(
                  poly, bool_implications_conjoin(sub, trapped)),
              topology_opened(candidate, c, env));
  Symbol predicate = term(candidate, context.Bvar0, ctx_lift(env)),
         value = unary(
             require_cardinality(topology_state),
             set_difference(
                 unary(require_polygon_edge_set(topology_state), context.Bvar0),
                 ctx_lift(B)));
  Theorem exists = fol_exists_intro(quant_exists(predicate), c, witness),
          minimum = topology_walk_set_apply("minimum-value", predicate, value,
                                            exists);
  Symbol best = fol_witness(get_thm(minimum)->y, true);
  Theorem selected = fol_exists_eliminate(minimum);
  Theorem result = fol_exists_intro(law.y, best, selected);
  fol_fold_end(&fold);
  surround_end(&s);
  return result;
}
