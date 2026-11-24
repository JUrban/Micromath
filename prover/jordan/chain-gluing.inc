PROFILE_STATIC_PROOF(grid_two_connected_shared_edge, (void), ()) {
  const char *deps[] = {"grid-two-connected-union",
                        "grid-edge-endpoints-selected", "grid-edge-distinct",
                        "grid-edge-vertices", "grid-edge-endpoints"};
  for (unsigned i = 0; i < 5; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  EarScopes scopes;
  ear_scopes(&scopes);
  ThmBody law = conn_law("grid-two-connected-shared-edge");
  Symbol g = law.x, E = boolean.P0, F = boolean.P1, meet = set_intersect2(E, F),
         e = set_nonempty_witness(meet),
         pair = term(require_grid_edge_endpoints(topology_state), e, Y);
  Theorem given = logic_assume(g), conn = logic_and_left(given),
          present = bool_implication_transitive(
              ear_match(logic_and_right(given),
                        unary(boolean.Not, eq_value(meet, boolean.False))),
              set_nonempty_member(meet)),
          both = fol_rewrite(present, set_intersection_membership(e, E, F)),
          parts = fol_rewrite(
              logic_and_left(conn),
              topology_opened(require_grid_two_connected(topology_state), E,
                              Y)),
          family = logic_and_left(logic_and_right(parts)),
          selected = topology_implication(
              "grid-edge-endpoints-selected", E, term(boolean.Pair, Y, e),
              bool_implications_conjoin(family, logic_and_left(both))),
          edge = logic_and_left(selected), same = logic_and_right(selected),
          inE = ear_member_move(logic_and_left(both), same, E),
          inF = ear_member_move(logic_and_right(both), same, F), verts[2];
  for (unsigned i = 0; i < 2; ++i)
    verts[i] = bool_implications_conjoin(
        chain_endpoint_vertex(pair, Y, E, i, edge, inE),
        chain_endpoint_vertex(pair, Y, F, i, edge, inF));
  Theorem different = topology_implication("grid-edge-distinct", pair, Y, edge),
          result = topology_implication(
              "grid-two-connected-union", X,
              term(boolean.Pair, Y,
                   term(boolean.Pair, unary(boolean.P0, pair),
                        unary(boolean.P1, pair))),
              bool_implications_conjoin(
                  conn, bool_implications_conjoin(
                            different,
                            bool_implications_conjoin(verts[0], verts[1]))));
  ear_end(&scopes);
  return result;
}
static Theorem chain_counterexample(Symbol A, Symbol B, Theorem notSub) {
  Symbol z = set_subset_witness(A, B), atoms[] = {set_in(z, A), set_in(z, B)};
  Theorem t = fol_rewrite(
      notSub,
      proof_diagonal_congruence(boolean.Not, set_subset_counterexample(A, B)));
  return fol_rewrite(t, boolean_equation(get_thm(t)->y,
                                         term(boolean.And, atoms[0],
                                              unary(boolean.Not, atoms[1])),
                                         2, atoms));
}
/* A contained obstacle cannot trap a point exterior to its superset. */
static Theorem chain_no_trap(Symbol p, Symbol small, Symbol big, Theorem sub,
                             Theorem exterior) {
  Symbol g = get_thm(sub)->x,
         trap = set_in(p, unary(require_trapped_points(topology_state), small)),
         h = term(boolean.And, g, trap);
  Theorem unbounded =
              surround_unbounded(p, small, big, sub, logic_and_right(exterior)),
          bounded =
              logic_and_right(fol_rewrite(logic_and_right(logic_assume(h)),
                                          topology_trapped_member(p, small)));
  return topology_negate_after_contradiction(
      ear_contradiction(bounded, logic_weaken(h, unbounded), boolean.False));
}
static Theorem chain_outside_subset(Symbol p, Symbol E, Symbol F, Theorem sub,
                                    Theorem offF) {
  Symbol g = get_thm(sub)->x,
         ce = unary(require_plane_complement(topology_state), set_bigunion(E)),
         cf = unary(require_plane_complement(topology_state), set_bigunion(F));
  Theorem supports = prune_support_subset(E, F, sub),
          ambient =
              topology_implication("plane-complement-antitone", set_bigunion(E),
                                   set_bigunion(F), supports);
  return topology_subset_member(p, cf, ce, ambient, logic_weaken(g, offF));
}
static Theorem chain_outside_union(Symbol p, Symbol E, Symbol F, Theorem offE,
                                   Theorem offF) {
  Symbol g = get_thm(offE)->x, A = set_bigunion(E), B = set_bigunion(F),
         U = set_union2(E, F);
  Theorem a = fol_rewrite(offE, topology_complement_member(p, A)),
          b = fol_rewrite(offF, topology_complement_member(p, B)),
          no = fol_rewrite_reverse(
              bool_implications_conjoin(logic_and_right(a), logic_and_right(b)),
              bool_not_or(set_in(p, A), set_in(p, B)));
  no = fol_rewrite_reverse(
      no,
      proof_diagonal_congruence(boolean.Not, set_union2_membership(p, A, B)));
  Theorem support = topology_truth("edge-set-support-union", E, F);
  no = ear_not_rewrite(
      no,
      topology_guarded_argument(
          sets.In, logic_eq_symmetry(logic_from_truth(g, support)), p, true));
  return fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(a), no),
                             topology_complement_member(p, set_bigunion(U)));
}
PROFILE_STATIC_PROOF(grid_three_family_nontrapping, (void), ()) {
  const char *deps[] = {
      "grid-cycle-separated-bridge", "grid-trapping-cycle-minimum",
      "grid-cycle-bridge-decrease",  "grid-edge-endpoints-selected",
      "polygon-edge-family",         "polygon-edge-set-support",
      "edge-set-support-union",      "plane-complement-antitone",
      "path-component-monotone",     "bounded-subset"};
  for (unsigned i = 0; i < sizeof(deps) / sizeof(*deps); ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  SurroundScopes scopes;
  surround_scopes(&scopes);
  FolFold folds[4];
  FolOperator ops[] = {{require_grid_family_joined(topology_state), 0, 2},
                       {require_grid_component_bridge(topology_state), 0, 2},
                       {require_grid_trapping_cycle(topology_state), 0, 2},
                       {require_grid_crosscut(topology_state), 0, 2}};
  fol_operators_begin(folds, 4, ops);
  ThmBody law = conn_law("grid-three-family-nontrapping");
  Symbol g = law.x, L = boolean.P0, B = unary(boolean.P0, boolean.P1),
         R = unary(boolean.P1, boolean.P1), G = unary(boolean.P0, Y),
         p = unary(boolean.P1, Y),
         pairSets[] = {set_union2(L, B), set_union2(B, R)},
         whole = set_union2(L, pairSets[1]), support = set_bigunion(whole),
         outside = unary(require_plane_complement(topology_state), support),
         component = term(require_path_component(topology_state), p, outside);
  Theorem rest = logic_assume(g), conn = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem connB = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem apart = ear_match(logic_and_left(rest),
                            set_disjoint(set_bigunion(L), set_bigunion(R)));
  rest = logic_and_right(rest);
  Theorem exterior[] = {logic_and_left(rest), logic_and_right(rest)},
          offL = chain_outside_subset(
              p, L, pairSets[0],
              logic_from_truth(g, union_inclusion(L, B, false)),
              logic_and_left(exterior[0])),
          off = chain_outside_union(p, L, pairSets[1], offL,
                                    logic_and_left(exterior[1]));
  Symbol h = term(boolean.And, g,
                  unary(require_plane_bounded(topology_state), component));
  Theorem trapped = fol_rewrite_reverse(
              bool_implications_conjoin(logic_weaken(h, off),
                                        logic_and_right(logic_assume(h))),
              topology_trapped_member(p, support)),
          minimum = topology_implication(
              "grid-trapping-cycle-minimum", whole,
              term(boolean.Pair, G, term(boolean.Pair, p, B)),
              bool_implications_conjoin(logic_weaken(h, conn), trapped));
  Symbol c = fol_witness(get_thm(minimum)->y, true),
         F = unary(require_polygon_edge_set(topology_state), c),
         trace = unary(require_polygon_trace(topology_state), c),
         candidate = require_grid_trapping_cycle(topology_state),
         env = term(boolean.Pair, whole, term(boolean.Pair, G, p));
  Theorem chosen = fol_exists_eliminate(minimum), min = logic_and_right(chosen),
          cp = fol_rewrite(logic_and_left(chosen),
                           topology_opened(candidate, c, env)),
          poly = logic_and_left(cp), sub = logic_and_left(logic_and_right(cp)),
          inside = logic_and_right(logic_and_right(cp)),
          supportEq =
              topology_implication("polygon-edge-set-support", c, G, poly),
          noSub[2], counter[2];
  Symbol marks[2];
  /* The minimizer uses an edge outside each adjacent pair. */
  for (unsigned i = 0; i < 2; ++i) {
    Symbol test = set_subset(F, pairSets[1 - i]),
           local = term(boolean.And, h, test);
    Theorem inc = prune_support_subset(F, pairSets[1 - i],
                                       logic_and_right(logic_assume(local)));
    inc = ear_rewrite(inc, topology_guarded_argument(
                               sets.Subset, logic_weaken(local, supportEq),
                               set_bigunion(pairSets[1 - i]), false));
    Theorem denied = chain_no_trap(p, trace, set_bigunion(pairSets[1 - i]), inc,
                                   logic_weaken(local, exterior[1 - i]));
    noSub[i] = topology_negate_after_contradiction(
        ear_contradiction(logic_weaken(local, inside), denied, boolean.False));
    marks[i] = set_subset_witness(F, pairSets[1 - i]);
    counter[i] = chain_counterexample(F, pairSets[1 - i], noSub[i]);
  }
  Theorem memberships[2], offB[2];
  Symbol sides[] = {L, R};
  for (unsigned i = 0; i < 2; ++i) {
    Symbol z = marks[i];
    Theorem inWhole = topology_subset_member(z, F, whole, sub,
                                             logic_and_left(counter[i])),
            outer =
                fol_rewrite(inWhole, set_union2_membership(z, L, pairSets[1])),
            shape = proof_congruence(boolean.Or, proof_refl(set_in(z, L)),
                                     set_union2_membership(z, B, R));
    outer = fol_rewrite(outer, shape);
    Theorem absent = fol_rewrite(
        logic_and_right(counter[i]),
        proof_diagonal_congruence(
            boolean.Not, set_union2_membership(z, i ? L : B, i ? B : R)));
    Symbol atoms[] = {set_in(z, L), set_in(z, B), set_in(z, R)};
    Theorem conditions = bool_implications_conjoin(outer, absent);
    memberships[i] = logic_apply(
        logic_from_truth(
            h, boolean_tautology(term(boolean.Impl, get_thm(conditions)->y,
                                      set_in(z, sides[i])),
                                 3, atoms)),
        conditions);
    offB[i] = logic_apply(
        logic_from_truth(
            h, boolean_tautology(term(boolean.Impl, get_thm(absent)->y,
                                      unary(boolean.Not, set_in(z, B))),
                                 3, atoms)),
        absent);
  }
  Theorem family = topology_implication("polygon-edge-family", c, G, poly),
          selected = topology_implication(
              "grid-edge-endpoints-selected", F,
              term(boolean.Pair, G, marks[0]),
              bool_implications_conjoin(family, logic_and_left(counter[0])));
  Symbol marked =
             term(require_grid_edge_endpoints(topology_state), marks[0], G),
         a = unary(boolean.P0, marked), b = unary(boolean.P1, marked),
         e = term(require_axis_trace(topology_state), a, b), f = marks[1];
  Theorem edge = logic_and_left(selected), same = logic_and_right(selected),
          eF = ear_member_move(logic_and_left(counter[0]), same, F),
          eL = ear_member_move(memberships[0], same, L),
          eOff = ear_not_rewrite(
              offB[0], topology_guarded_argument(sets.In, same, B, false));
  Symbol bridgeParam = term(
      boolean.Pair, G,
      term(boolean.Pair, L, term(boolean.Pair, B, term(boolean.Pair, R, f))));
  Theorem bridgePrem = bool_implications_conjoin(
      bool_implications_conjoin(logic_and_left(counter[1]), memberships[1]),
      bool_implications_conjoin(eOff, offB[1]));
  bridgePrem =
      bool_implications_conjoin(bool_implications_conjoin(eF, eL), bridgePrem);
  bridgePrem = bool_implications_conjoin(edge, bridgePrem);
  bridgePrem = bool_implications_conjoin(logic_weaken(h, apart), bridgePrem);
  bridgePrem = bool_implications_conjoin(sub, bridgePrem);
  bridgePrem = bool_implications_conjoin(logic_weaken(h, connB), bridgePrem);
  bridgePrem = bool_implications_conjoin(poly, bridgePrem);
  Theorem bridge = topology_implication("grid-cycle-separated-bridge",
                                        term(boolean.Pair, c, marked),
                                        bridgeParam, bridgePrem);
  Symbol w = fol_witness(get_thm(bridge)->y, true),
         retained = set_difference(F, set_upair(e, f)),
         data = term(boolean.Pair, B,
                     term(boolean.Pair, F, term(boolean.Pair, G, retained))),
         envB = term(boolean.Pair, B, G);
  Theorem bc = fol_rewrite(
              fol_exists_eliminate(bridge),
              topology_opened(require_grid_component_bridge(topology_state), w,
                              data)),
          simple = logic_and_left(bc);
  rest = logic_and_right(bc);
  Theorem edges = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem first = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem last = logic_and_left(rest), separate = logic_and_right(rest),
          walkSub = chain_walk_subset(w, envB, simple, edges),
          gridEdges = ear_map_edges(w, marked_edge_body(envB),
                                    term(require_grid_edge(topology_state),
                                         context.Bvar0, ctx_lift(G)),
                                    edges, prune_take_left, NULL);
  /* Both marks lie outside B, so the whole bridge avoids them. */
  Symbol W = unary(require_walk_edge_set(topology_state), w),
         markedSet = set_upair(e, f);
  Theorem disjointDef = set_disjoint_definition(W, markedSet);
  Symbol allDisjoint = get_thm(disjointDef)->f,
         z = fol_witness(allDisjoint, false),
         local = term(boolean.And, h, set_in(z, W));
  Theorem inB = topology_subset_member(z, W, B, logic_weaken(local, walkSub),
                                       logic_and_right(logic_assume(local))),
          ne[2];
  Symbol ms[] = {e, f};
  Theorem offs[] = {eOff, offB[1]};
  for (unsigned i = 0; i < 2; ++i) {
    Symbol bad = term(boolean.And, local, eq_value(z, ms[i]));
    Theorem badMember = ear_member_move(logic_weaken(bad, inB),
                                        logic_and_right(logic_assume(bad)), B);
    ne[i] = topology_negate_after_contradiction(ear_contradiction(
        badMember, logic_weaken(bad, offs[i]), boolean.False));
  }
  Theorem noMarks =
      fol_rewrite_reverse(bool_implications_conjoin(ne[0], ne[1]),
                          bool_not_or(eq_value(z, e), eq_value(z, f)));
  noMarks = fol_rewrite_reverse(
      noMarks,
      proof_diagonal_congruence(boolean.Not, set_upair_membership(z, e, f)));
  Theorem avoid = fol_rewrite_reverse(
      fol_all_intro(allDisjoint, logic_curry(noMarks)), disjointDef);
  Symbol bad = term(boolean.And, h, eq_value(e, f));
  Theorem eR = ear_member_move(
              logic_weaken(bad, memberships[1]),
              logic_eq_symmetry(logic_and_right(logic_assume(bad))), R),
          ul = chain_endpoint_vertex(marked, G, L, false,
                                     logic_weaken(bad, edge),
                                     logic_weaken(bad, eL)),
          ur = chain_endpoint_vertex(marked, G, R, false,
                                     logic_weaken(bad, edge), eR),
          absent = set_disjoint_member(set_bigunion(L), set_bigunion(R), a,
                                       logic_weaken(bad, apart),
                                       chain_vertex_support(a, L, G, ul)),
          different = topology_negate_after_contradiction(ear_contradiction(
              chain_vertex_support(a, R, G, ur), absent, boolean.False));
  Theorem contract = bool_implications_conjoin(
      poly, bool_implications_conjoin(
                simple,
                bool_implications_conjoin(
                    gridEdges,
                    bool_implications_conjoin(
                        bool_implications_conjoin(first, last),
                        bool_implications_conjoin(
                            bool_implications_conjoin(
                                eF, bool_implications_conjoin(
                                        logic_and_left(counter[1]), different)),
                            bool_implications_conjoin(avoid, separate))))));
  Theorem bWhole = surround_inclusion((Symbol[]){L, B, R}, 1, h),
          fWhole = surround_union_sub(F, B, whole, sub, bWhole),
          outsideFB = chain_outside_subset(p, set_union2(F, B), whole, fWhole,
                                           logic_weaken(h, off)),
          replacement = topology_implication(
              "grid-cycle-bridge-decrease", term(boolean.Pair, c, w),
              term(boolean.Pair, G,
                   term(boolean.Pair, term(boolean.Pair, e, f),
                        term(boolean.Pair, B, p))),
              bool_implications_conjoin(
                  contract,
                  bool_implications_conjoin(
                      walkSub,
                      bool_implications_conjoin(
                          eOff, bool_implications_conjoin(
                                    offB[1], bool_implications_conjoin(
                                                 outsideFB, inside))))));
  Symbol newC = fol_witness(get_thm(replacement)->y, true),
         newF = unary(require_polygon_edge_set(topology_state), newC);
  Theorem smaller = fol_exists_eliminate(replacement),
          newPoly = logic_and_left(smaller);
  rest = logic_and_right(smaller);
  Theorem newSub = topology_subset_chain(newF, set_union2(F, B), whole,
                                         logic_and_left(rest), fWhole);
  rest = logic_and_right(rest);
  Theorem newInside = logic_and_left(rest), decrease = logic_and_right(rest),
          newCandidate = fol_rewrite_reverse(
              bool_implications_conjoin(
                  newPoly, bool_implications_conjoin(newSub, newInside)),
              topology_opened(candidate, newC, env)),
          notSmaller = fol_apply_bounded(fol_all_eliminate(min, newC),
                                         newCandidate, NULL),
          unbounded = topology_negate_after_contradiction(
              ear_contradiction(decrease, notSmaller, boolean.False)),
          result = bool_implications_conjoin(off, unbounded);
  fol_operators_end(folds, 4);
  surround_end(&scopes);
  return result;
}
