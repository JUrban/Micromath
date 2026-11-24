/* Complete marked-edge surgery: the component-crosscut supplies Q, cycle cuts
 * supply A,B, and the existing theta constructor supplies A+Q and B+Q. */
static Theorem marked_overlap_retained(Symbol E, Symbol F, Symbol marks, Theorem disjoint) {
  disjoint = ear_match(disjoint, set_disjoint(E, marks));
  Symbol g = get_thm(disjoint)->x, H = set_difference(F, marks), I = set_intersect2(E, F),
         z = set_subset_witness(I, H), h = term(boolean.And, g, set_in(z, I));
  Theorem both =
              fol_rewrite(logic_and_right(logic_assume(h)), set_intersection_membership(z, E, F)),
          off = set_disjoint_member(E, marks, z, logic_weaken(h, disjoint), logic_and_left(both)),
          member = fol_rewrite_reverse(bool_implications_conjoin(logic_and_right(both), off),
                                       set_difference_membership(z, F, marks));
  return set_subset_intro(I, H, logic_curry(member));
}
/* Each complementary cycle arm must use one of the two removed edges:
 * otherwise the arm itself witnesses joining in the retained family. */
static Theorem marked_arm_hits(Symbol arm, Symbol grid, Symbol F, Symbol e, Symbol f, Symbol u,
                               Symbol v, Theorem simple, Theorem edges, Theorem ends, Theorem sub,
                               Theorem separated, bool backwards) {
  Symbol g = get_thm(simple)->x, A = unary(require_walk_edge_set(topology_state), arm),
         marks = set_upair(e, f), H = set_difference(F, marks), env = term(boolean.Pair, H, grid),
         test = set_subset(A, H), h = term(boolean.And, g, test);
  Theorem nn = ear_natural(arm, ear_valid(arm, logic_weaken(h, simple))),
          inFamily = topology_implication(
              "grid-walk-family-edges", arm, env,
              bool_implications_conjoin(
                  nn, bool_implications_conjoin(logic_weaken(h, edges),
                                                logic_and_right(logic_assume(h))))),
          joined = marked_join_intro(backwards ? v : u, backwards ? u : v, env, arm,
                                     logic_weaken(h, simple), logic_weaken(h, ends), inFamily);
  if (backwards)
    joined =
        topology_implication("grid-family-joined-symmetric", term(boolean.Pair, v, u), env, joined);
  Theorem noSub = topology_negate_after_contradiction(
      ear_contradiction(joined, logic_weaken(h, separated), boolean.False));
  Symbol z = set_subset_witness(A, H);
  Theorem failure =
      fol_rewrite(noSub, proof_diagonal_congruence(boolean.Not, set_subset_counterexample(A, H)));
  Symbol atoms[] = {set_in(z, A), set_in(z, H)};
  failure = fol_rewrite(failure,
                        boolean_equation(get_thm(failure)->y,
                                         term(boolean.And, atoms[0], unary(boolean.Not, atoms[1])),
                                         2, atoms));
  Theorem member = logic_and_left(failure), inF = topology_subset_member(z, A, F, sub, member),
          missing = fol_rewrite(
              logic_and_right(failure),
              proof_diagonal_congruence(boolean.Not, set_difference_membership(z, F, marks)));
  Symbol a = set_in(z, F), b = set_in(z, marks),
         prem =
             term(boolean.And, a, unary(boolean.Not, term(boolean.And, a, unary(boolean.Not, b))));
  Theorem taut = boolean_tautology(term(boolean.Impl, prem, b), 2, (Symbol[]){a, b}),
          marked = fol_apply_bounded(logic_from_truth(g, proof_equation(taut)),
                                     bool_implications_conjoin(inF, missing), NULL),
          cases = fol_rewrite(marked, set_upair_membership(z, e, f)), answer[2];
  Symbol values[] = {e, f};
  for (unsigned i = 0; i < 2; ++i) {
    Symbol local = term(boolean.And, g, eq_value(z, values[i]));
    Theorem hit =
        ear_member_move(logic_weaken(local, member), logic_and_right(logic_assume(local)), A);
    answer[i] = logic_or_intro(hit, set_in(values[1 - i], A), i != 0);
  }
  return logic_or_cases(cases, answer[0], answer[1]);
}
static Theorem marked_union_absent(Symbol mark, Symbol A, Symbol Q, Symbol cycle, Theorem noA,
                                   Theorem noQ, Theorem equation) {
  Theorem absent = fol_rewrite_reverse(bool_implications_conjoin(noA, noQ),
                                       bool_not_or(set_in(mark, A), set_in(mark, Q)));
  absent = fol_rewrite_reverse(
      absent, proof_diagonal_congruence(boolean.Not, set_union2_membership(mark, A, Q)));
  (void)cycle;
  return ear_not_rewrite(
      absent, topology_guarded_argument(sets.In, logic_eq_symmetry(equation), mark, true));
}
PROFILE_STATIC_PROOF(grid_marked_edge_crosscut, (void), ()) {
  const char *deps[] = {"grid-component-crosscut",
                        "grid-walk-family-edges",
                        "polygon-edge-family",
                        "polygon-edge-set-support",
                        "grid-polygon-cut-vertices",
                        "walk-distinct-endpoints-nonzero",
                        "reverse-walk-simple",
                        "reverse-walk-endpoints",
                        "reverse-walk-trace",
                        "reverse-grid-walk-edges",
                        "reverse-walk-graph",
                        "reverse-walk-edge-set",
                        "nonempty-three-arcs-grid-separators",
                        "grid-family-joined-symmetric"};
  for (unsigned i = 0; i < 14; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  SurroundScopes scopes;
  surround_scopes(&scopes);
  FolFold folds[3];
  FolOperator ops[] = {{require_grid_component_bridge(topology_state), 0, 2},
                       {require_grid_family_joined(topology_state), 0, 2},
                       {require_grid_crosscut(topology_state), 0, 2}};
  fol_operators_begin(folds, 3, ops);
  ThmBody law = conn_law("grid-marked-edge-crosscut");
  Symbol g = law.x, c = boolean.P0, p = boolean.P1, grid = unary(boolean.P0, Y),
         e = unary(boolean.P0, unary(boolean.P1, Y)), f = unary(boolean.P1, unary(boolean.P1, Y)),
         marks = set_upair(e, f), F = unary(require_polygon_edge_set(topology_state), c),
         E = unary(require_walk_edge_set(topology_state), p), H = set_difference(F, marks),
         body = term(require_grid_edge(topology_state), context.Bvar0, ctx_lift(grid)),
         environment = term(boolean.Pair, E, term(boolean.Pair, F, term(boolean.Pair, grid, H)));
  Theorem given = logic_assume(g), poly = logic_and_left(given), rest = logic_and_right(given),
          simpleP = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem edgesP = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem vertices = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem markFacts = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem avoids = logic_and_left(rest), separateP = logic_and_right(rest),
          naturalP = ear_natural(p, ear_valid(p, simpleP)),
          familyEdges = topology_implication(
              "grid-walk-family-edges", p, term(boolean.Pair, E, grid),
              bool_implications_conjoin(
                  naturalP,
                  bool_implications_conjoin(edgesP, logic_from_truth(g, set_subset_reflexive(E))))),
          candidate =
              marked_candidate_intro(p, environment, simpleP, familyEdges, logic_and_left(vertices),
                                     logic_and_right(vertices), separateP),
          family = topology_implication("polygon-edge-family", c, grid, poly),
          overlap = marked_overlap_retained(E, F, marks, avoids),
          ex = topology_implication(
              "grid-component-crosscut", p, environment,
              bool_implications_conjoin(candidate, bool_implications_conjoin(family, overlap)));
  Symbol q = fol_witness(get_thm(ex)->y, true), u = unary(require_walk_start(topology_state), q),
         v = unary(require_walk_end(topology_state), q),
         qTrace = unary(require_walk_trace(topology_state), q),
         qEdges = unary(require_walk_edge_set(topology_state), q),
         R = unary(require_polygon_trace(topology_state), c);
  Theorem chosen = fol_exists_eliminate(ex), cq = logic_and_left(chosen);
  rest = logic_and_right(chosen);
  Theorem different = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem contact = logic_and_left(rest), subsetQ = logic_and_left(logic_and_right(rest)),
          qDisjoint = logic_and_right(logic_and_right(rest)),
          detail = fol_rewrite(
              cq, topology_opened(require_grid_component_bridge(topology_state), q, environment)),
          simpleQ = logic_and_left(detail);
  detail = logic_and_right(detail);
  Theorem mixedQ = logic_and_left(detail);
  detail = logic_and_right(detail);
  Theorem vu = logic_and_left(detail), vv = logic_and_left(logic_and_right(detail)),
          separate = logic_and_right(logic_and_right(detail)),
          edgesQ = ear_map_edges(q, marked_edge_body(term(boolean.Pair, E, grid)), body, mixedQ,
                                 prune_take_left, NULL),
          validQ = ear_valid(q, simpleQ), naturalQ = ear_natural(q, validQ),
          nzQ = topology_implication("walk-distinct-endpoints-nonzero", q, q, different),
          support = topology_implication("polygon-edge-set-support", c, grid, poly);
  contact = ear_rewrite(
      contact,
      fol_object_congruence(support, eq_value(set_intersect2(ctx_lift(qTrace), context.Bvar0),
                                              ctx_lift(set_upair(u, v)))));
  Theorem cut = fol_rewrite_reverse(
      bool_implications_conjoin(
          simpleQ,
          bool_implications_conjoin(edgesQ, bool_implications_conjoin(different, contact))),
      topology_opened(require_grid_crosscut(topology_state), q, term(boolean.Pair, c, grid)));
  ex = topology_implication(
      "grid-polygon-cut-vertices", c, term(boolean.Pair, grid, term(boolean.Pair, u, v)),
      bool_implications_conjoin(
          poly, bool_implications_conjoin(bool_implications_conjoin(vu, vv), different)));
  Symbol arms = fol_witness(get_thm(ex)->y, true),
         w[] = {unary(boolean.P0, arms), unary(boolean.P1, arms),
                unary(require_reverse_walk(topology_state), q)},
         tr[3], es[3];
  for (unsigned i = 0; i < 3; ++i) {
    tr[i] = unary(require_walk_trace(topology_state), w[i]);
    es[i] = unary(require_walk_edge_set(topology_state), w[i]);
  }
  chosen = fol_exists_eliminate(ex);
  Theorem simples = logic_and_left(chosen);
  rest = logic_and_right(chosen);
  Theorem armEdges = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem ends = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem nonzero = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem abContact = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem traces = logic_and_left(rest), edgeUnion = logic_and_right(rest),
          aEnds = logic_and_left(ends), bEnds = logic_and_right(ends),
          revEnds = topology_implication("reverse-walk-endpoints", q, q, naturalQ),
          revTrace = topology_implication("reverse-walk-trace", q, q, validQ),
          revEdges = topology_implication("reverse-grid-walk-edges", q, grid,
                                          bool_implications_conjoin(naturalQ, edgesQ)),
          revSimple = topology_implication("reverse-walk-simple", q, q, simpleQ),
          revLength =
              logic_and_left(logic_from_truth(g, topology_truth("reverse-walk-graph", q, q))),
          revNonzero = ear_not_rewrite(nzQ, topology_guarded_argument(equality_axioms.Eq,
                                                                      logic_eq_symmetry(revLength),
                                                                      boolean.False, false)),
          revSet = topology_implication(
              "reverse-walk-edge-set", q, grid,
              bool_implications_conjoin(validQ, bool_implications_conjoin(nzQ, edgesQ)));
  Theorem shape = bool_implications_conjoin(
              bool_implications_conjoin(
                  logic_and_left(simples),
                  bool_implications_conjoin(logic_and_left(armEdges), logic_and_left(nonzero))),
              bool_implications_conjoin(
                  bool_implications_conjoin(logic_and_right(simples),
                                            bool_implications_conjoin(logic_and_right(armEdges),
                                                                      logic_and_right(nonzero))),
                  bool_implications_conjoin(revSimple,
                                            bool_implications_conjoin(revEdges, revNonzero)))),
          joins = bool_implications_conjoin(
              bool_implications_conjoin(
                  topology_equal_chain(logic_and_right(aEnds),
                                       logic_eq_symmetry(logic_and_left(bEnds))),
                  topology_equal_chain(logic_and_right(bEnds),
                                       logic_eq_symmetry(logic_and_left(aEnds)))),
              bool_implications_conjoin(
                  topology_equal_chain(logic_and_right(aEnds),
                                       logic_eq_symmetry(logic_and_left(revEnds))),
                  topology_equal_chain(logic_and_right(revEnds),
                                       logic_eq_symmetry(logic_and_left(aEnds)))));
  Symbol common = set_upair(unary(require_walk_start(topology_state), w[0]),
                            unary(require_walk_end(topology_state), w[0]));
  Theorem commonEq =
      logic_eq_symmetry(surround_upair(logic_and_left(aEnds), logic_and_right(aEnds)));
  abContact = topology_equal_chain(abContact, commonEq);
  Theorem abSubset = ear_rewrite(
              logic_from_truth(g, set_subset_reflexive(set_intersect2(tr[0], tr[1]))),
              fol_object_congruence(
                  abContact, set_subset(ctx_lift(set_intersect2(tr[0], tr[1])), context.Bvar0))),
          aSub = surround_part_subset(tr[0], tr[1], traces, false),
          bSub = surround_part_subset(tr[0], tr[1], traces, true);
  contact = topology_equal_chain(contact, commonEq);
  Theorem acSubset = surround_ear_meet(tr[0], tr[2], qTrace, R, common, aSub, revTrace, contact),
          bcSubset = surround_ear_meet(tr[1], tr[2], qTrace, R, common, bSub, revTrace, contact),
          theta = bool_implications_conjoin(
              shape, bool_implications_conjoin(
                         joins, bool_implications_conjoin(
                                    abSubset, bool_implications_conjoin(acSubset, bcSubset))));
  ex = topology_implication("nonempty-three-arcs-grid-separators",
                            term(boolean.Pair, w[0], term(boolean.Pair, w[1], w[2])), grid, theta);
  Symbol cycles = fol_witness(get_thm(ex)->y, true),
         r = unary(boolean.P0, unary(boolean.P1,cycles)),
         s = unary(boolean.P1, unary(boolean.P1,cycles));
  chosen = fol_exists_eliminate(ex);
  Theorem payload = logic_and_left(chosen), dataR = logic_and_left(logic_and_right(payload)),
          dataS = logic_and_right(logic_and_right(payload)), polyR = logic_and_left(dataR),
          polyS = logic_and_left(dataS), eqR = logic_and_right(logic_and_right(dataR)),
          eqS = logic_and_right(logic_and_right(dataS)),
          geometry = logic_and_left(logic_and_right(chosen)), finites = logic_and_left(geometry),
          disjoints = logic_and_right(geometry);
  Symbol re = unary(require_polygon_edge_set(topology_state), r),
         se = unary(require_polygon_edge_set(topology_state), s);
  eqR = ear_rewrite(
      eqR, fol_object_congruence(
               revSet, eq_value(ctx_lift(re), set_union2(ctx_lift(es[0]), context.Bvar0))));
  eqS = ear_rewrite(
      eqS, fol_object_congruence(
               revSet, eq_value(ctx_lift(se), set_union2(ctx_lift(es[1]), context.Bvar0))));
  Theorem finiteQ = ear_rewrite(
              logic_and_right(logic_and_right(finites)),
              fol_object_congruence(revSet, unary(require_finite(topology_state), context.Bvar0))),
          aq = ear_rewrite(
              logic_and_left(logic_and_right(disjoints)),
              fol_object_congruence(revSet, set_disjoint(ctx_lift(es[0]), context.Bvar0))),
          bq = ear_rewrite(
              logic_and_right(logic_and_right(disjoints)),
              fol_object_congruence(revSet, set_disjoint(ctx_lift(es[1]), context.Bvar0))),
          ab = logic_and_left(disjoints);
  geometry = bool_implications_conjoin(
      bool_implications_conjoin(
          logic_and_left(finites),
          bool_implications_conjoin(logic_and_left(logic_and_right(finites)), finiteQ)),
      bool_implications_conjoin(ab, bool_implications_conjoin(aq, bq)));
  Theorem asub = surround_part_subset(es[0], es[1], edgeUnion, false),
          bsub = surround_part_subset(es[0], es[1], edgeUnion, true),
          hitsA = marked_arm_hits(w[0], grid, F, e, f, u, v, logic_and_left(simples),
                                  logic_and_left(armEdges), aEnds, asub, separate, false),
          hitsB = marked_arm_hits(w[1], grid, F, e, f, u, v, logic_and_right(simples),
                                  logic_and_right(armEdges), bEnds, bsub, separate, true),
          symmetricAB = fol_rewrite(ab, set_disjoint_symmetric(es[0], es[1])),
          symmetricQ = fol_rewrite(qDisjoint, set_disjoint_symmetric(qEdges, F)),
          markMember[] = {logic_and_left(markFacts), logic_and_left(logic_and_right(markFacts))},
          notQ[2];
  Symbol ms[] = {e, f};
  for (unsigned i = 0; i < 2; ++i)
    notQ[i] = set_disjoint_member(F, qEdges, ms[i], symmetricQ,
                                  ear_match(markMember[i], set_in(ms[i], F)));
  Symbol omit0 = term(boolean.And, unary(boolean.Not, set_in(e, re)),
                      unary(boolean.Not, set_in(f, se))),
         omit1 = term(boolean.And, unary(boolean.Not, set_in(f, re)),
                      unary(boolean.Not, set_in(e, se))),
         omissions = term(boolean.Or, omit0, omit1);
  Theorem choices[2];
  for (unsigned x = 0; x < 2; ++x) {
    Symbol outer = term(boolean.And, g, set_in(ms[x], es[0]));
    Theorem branch[2];
    for (unsigned y = 0; y < 2; ++y) {
      Symbol local = term(boolean.And, outer, set_in(ms[y], es[1]));
      Theorem inA = logic_weaken(local, logic_and_right(logic_assume(outer))),
              inB = logic_and_right(logic_assume(local));
      if (x == y) {
        Theorem absent = set_disjoint_member(es[0], es[1], ms[x], logic_weaken(local, ab), inA);
        branch[y] = ear_contradiction(inB, absent, omissions);
      } else {
        Theorem noA =
                    set_disjoint_member(es[1], es[0], ms[y], logic_weaken(local, symmetricAB), inB),
                noB = set_disjoint_member(es[0], es[1], ms[x], logic_weaken(local, ab), inA),
                noR = marked_union_absent(ms[y], es[0], qEdges, re, noA,
                                          logic_weaken(local, notQ[y]), logic_weaken(local, eqR)),
                noS = marked_union_absent(ms[x], es[1], qEdges, se, noB,
                                          logic_weaken(local, notQ[x]), logic_weaken(local, eqS));
        branch[y] = logic_or_intro(bool_implications_conjoin(noR, noS), x ? omit1 : omit0, !x);
      }
    }
    choices[x] = logic_or_cases(logic_weaken(outer, hitsB), branch[0], branch[1]);
  }
  Theorem omitted = logic_or_cases(hitsA, choices[0], choices[1]),
          equations = bool_implications_conjoin(logic_eq_symmetry(edgeUnion),
                                                bool_implications_conjoin(eqR, eqS)),
          out = bool_implications_conjoin(
              cut,
              bool_implications_conjoin(
                  subsetQ, bool_implications_conjoin(
                               separate,
                               bool_implications_conjoin(
                                   bool_implications_conjoin(polyR, polyS),
                                   bool_implications_conjoin(
                                       geometry, bool_implications_conjoin(equations, omitted)))))),
          result = fol_exists_intro(
              law.y,
              term(boolean.Pair, q,
                   term(boolean.Pair, term(boolean.Pair, es[0], es[1]), term(boolean.Pair, r, s))),
              out);
  fol_operators_end(folds, 3);
  surround_end(&scopes);
  return result;
}
