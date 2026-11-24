/* Edge-image elimination for a walk whose edge predicate records its family.
 * The whole vertex graph remains folded. */
static Theorem chain_walk_member(Symbol w, Symbol env, Theorem simple,
                                 Theorem edges, Symbol z, Theorem member) {
  Symbol g = get_thm(member)->x, E = unary(boolean.P0, env),
         es = unary(require_walk_edge_set(topology_state), w);
  Theorem def = topology_opened(require_walk_edge_set(topology_state), w, w);
  ThmBody im = topology_application(get_thm(def)->f, sets.Image);
  Theorem ex =
      fol_rewrite(ear_match(member, set_in(z, es)),
                  topology_chain(proof_congruence(sets.In, proof_refl(z), def),
                                 set_image_membership(z, im.x, im.y)));
  Symbol i = fol_witness(get_thm(ex)->y, true);
  Theorem at = fol_exists_eliminate(ex), bound = logic_and_left(at),
          same = logic_and_right(at),
          nn = ear_natural(w, ear_valid(w, logic_weaken(g, simple)));
  bound = ear_rewrite(
      bound, topology_guarded_argument(
                 sets.In, topology_walk_fixed_natural(topology_walk_count(w), nn),
                 i, true));
  Theorem step =
      ear_at(w, marked_edge_body(env), logic_weaken(g, edges), i, bound);
  return ear_member_move(logic_and_right(step), logic_eq_symmetry(same), E);
}
static Theorem chain_walk_subset(Symbol w, Symbol env, Theorem simple,
                                 Theorem edges) {
  Symbol g = get_thm(simple)->x, E = unary(boolean.P0, env),
         W = unary(require_walk_edge_set(topology_state), w),
         z = set_subset_witness(W, E), h = term(boolean.And, g, set_in(z, W));
  return set_subset_intro(
      W, E,
      logic_curry(chain_walk_member(w, env, logic_weaken(h, simple),
                                    logic_weaken(h, edges), z,
                                    logic_and_right(logic_assume(h)))));
}
static Theorem chain_take_right(Symbol p, Theorem fact, void *data) {
  (void)p;
  (void)data;
  return logic_and_right(fact);
}
static Theorem chain_singleton_subset(Symbol e, Symbol E, Theorem inE) {
  Symbol g = get_thm(inE)->x, S = set_singleton(e),
         z = set_subset_witness(S, E), h = term(boolean.And, g, set_in(z, S));
  Theorem same = fol_rewrite(logic_and_right(logic_assume(h)),
                             set_singleton_membership(z, e));
  return set_subset_intro(
      S, E,
      logic_curry(
          ear_member_move(logic_weaken(h, inE), logic_eq_symmetry(same), E)));
}
PROFILE_STATIC_PROOF(grid_cycle_two_edge_cut, (void), ()) {
  const char *deps[] = {
      "simple-grid-closing-polygon", "polygon-edge-cycle",
      "grid-edge-cycle-saturated",   "polygon-edge-set-contained",
      "grid-edge-symmetric",         "grid-edge-aligned",
      "axis-trace-symmetric"};
  for (unsigned i = 0; i < sizeof(deps) / sizeof(*deps); ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  SurroundScopes s;
  surround_scopes(&s);
  FolFold folds[2];
  FolOperator ops[] = {{require_grid_family_joined(topology_state), 0, 2},
                       {require_grid_edge_cycle(topology_state), 0, 2}};
  fol_operators_begin(folds, 2, ops);
  ThmBody law = conn_law("grid-cycle-two-edge-cut");
  Symbol g = law.x, c = boolean.P0, pair = boolean.P1,
         u = unary(boolean.P0, pair), v = unary(boolean.P1, pair),
         grid = unary(boolean.P0, Y), f = unary(boolean.P1, Y),
         axis = require_axis_trace(topology_state), e = term(axis, u, v),
         F = unary(require_polygon_edge_set(topology_state), c),
         marks = set_upair(e, f), H = set_difference(F, marks),
         env = term(boolean.Pair, H, grid), test = marked_join(u, v, env),
         h = term(boolean.And, g, test);
  Theorem given = logic_weaken(h, logic_assume(g)),
          poly = logic_and_left(given), rest = logic_and_right(given),
          edge = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem eIn = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem fIn = logic_and_left(rest), different = logic_and_right(rest),
          selected =
              marked_join_open(u, v, env, logic_and_right(logic_assume(h))),
          simple = logic_and_left(selected);
  Symbol w = topology_application(get_thm(simple)->y,
                                  require_vertex_simple_walk(topology_state))
                 .x,
         a = unary(require_walk_start(topology_state), w),
         b = unary(require_walk_end(topology_state), w),
         closing = term(axis, b, a),
         W = unary(require_walk_edge_set(topology_state), w),
         R = unary(require_polygon_edge_set(topology_state), w);
  rest = logic_and_right(selected);
  Theorem ends = logic_and_left(rest), edges = logic_and_right(rest),
          sub = chain_walk_subset(w, env, simple, edges),
          natural = ear_natural(w, ear_valid(w, simple)),
          gridEdges = ear_map_edges(w, marked_edge_body(env),
                                    term(require_grid_edge(topology_state),
                                         context.Bvar0, ctx_lift(grid)),
                                    edges, prune_take_left, NULL),
          pairEq = logic_eq_congruence(boolean.Pair, logic_and_right(ends),
                                       logic_and_left(ends)),
          reversed = topology_implication("grid-edge-symmetric",
                                          term(boolean.Pair, u, v), grid, edge),
          closingEdge = ear_rewrite(
              reversed, topology_guarded_argument(
                            require_grid_edge(topology_state),
                            logic_eq_symmetry(pairEq), grid, false)),
          same = topology_equal_chain(
              topology_guarded_argument(axis, logic_and_right(ends), a, false),
              topology_guarded_argument(axis, logic_and_left(ends), v, true)),
          symmetry = topology_implication(
              "axis-trace-symmetric", u, v,
              topology_implication("grid-edge-aligned",
                                   term(boolean.Pair, u, v), grid, edge));
  same = topology_equal_chain(same, logic_eq_symmetry(symmetry));
  Symbol bad = term(boolean.And, h, set_in(closing, W));
  Theorem inH = topology_subset_member(closing, W, H, logic_weaken(bad, sub),
                                       logic_and_right(logic_assume(bad))),
          parts =
              fol_rewrite(inH, set_difference_membership(closing, F, marks)),
          closeMark =
              fol_rewrite_reverse(logic_or_intro(logic_weaken(bad, same),
                                                 eq_value(closing, f), false),
                                  set_upair_membership(closing, e, f)),
          absent = topology_negate_after_contradiction(ear_contradiction(
              closeMark, logic_and_right(parts), boolean.False)),
          polygon = topology_implication(
              "simple-grid-closing-polygon", w, grid,
              bool_implications_conjoin(
                  simple, bool_implications_conjoin(
                              gridEdges,
                              bool_implications_conjoin(closingEdge, absent))));
  /* The path plus e lies inside F minus f, hence is a proper subcycle of F. */
  Symbol retained = set_difference(F, set_singleton(f)),
         z = set_subset_witness(H, retained),
         local = term(boolean.And, h, set_in(z, H));
  parts = fol_rewrite(logic_and_right(logic_assume(local)),
                      set_difference_membership(z, F, marks));
  Symbol eq = eq_value(z, f), eqg = term(boolean.And, local, eq);
  Theorem inMarks = fol_rewrite_reverse(
              logic_or_intro(logic_and_right(logic_assume(eqg)), eq_value(z, e),
                             true),
              set_upair_membership(z, e, f)),
          offF = topology_negate_after_contradiction(ear_contradiction(
              inMarks, logic_weaken(eqg, logic_and_right(parts)),
              boolean.False));
  offF = fol_rewrite_reverse(
      offF,
      proof_diagonal_congruence(boolean.Not, set_singleton_membership(z, f)));
  Theorem hs = set_subset_intro(
      H, retained,
      logic_curry(fol_rewrite_reverse(
          bool_implications_conjoin(logic_and_left(parts), offF),
          set_difference_membership(z, F, set_singleton(f)))));
  /* Transfer membership under the local walk predicate, then include closing.
   */
  /* It suffices first to place the new cycle in H union {e}. */
  Symbol J = set_union2(H, set_singleton(e));
  Theorem hj = logic_from_truth(h, union_inclusion(H, set_singleton(e), false)),
          newEnv = term(boolean.Pair, J, grid);
  Theorem wj = topology_subset_chain(W, H, J, sub, hj),
          full = topology_implication(
              "grid-walk-family-edges", w, newEnv,
              bool_implications_conjoin(
                  natural, bool_implications_conjoin(gridEdges, wj))),
          newOnly =
              ear_map_edges(w, marked_edge_body(newEnv),
                            set_in(term(axis, unary(boolean.P0, context.Bvar0),
                                        unary(boolean.P1, context.Bvar0)),
                                   ctx_lift(J)),
                            full, chain_take_right, NULL),
          closeIn =
              fol_rewrite_reverse(same, set_singleton_membership(closing, e));
  closeIn =
      fol_rewrite_reverse(logic_or_intro(closeIn, set_in(closing, H), true),
                          set_union2_membership(closing, H, set_singleton(e)));
  Theorem contained = topology_implication(
              "polygon-edge-set-contained", w, J,
              bool_implications_conjoin(
                  natural, bool_implications_conjoin(newOnly, closeIn))),
          eOff = fol_rewrite_reverse(
              different, proof_diagonal_congruence(
                             boolean.Not, set_singleton_membership(e, f))),
          eRetained = fol_rewrite_reverse(
              bool_implications_conjoin(eIn, eOff),
              set_difference_membership(e, F, set_singleton(f))),
          singletonSub = chain_singleton_subset(e, retained, eRetained),
          jr = surround_union_sub(H, set_singleton(e), retained, hs,
                                  singletonSub),
          rr = topology_subset_chain(R, J, retained, contained, jr),
          rF = topology_subset_chain(
              R, retained, F, rr,
              logic_from_truth(h, set_difference_subset(F, set_singleton(f)))),
          cycle = topology_implication("polygon-edge-cycle", c, grid, poly),
          saturated = topology_implication(
              "grid-edge-cycle-saturated", F, term(boolean.Pair, grid, w),
              bool_implications_conjoin(
                  cycle, bool_implications_conjoin(polygon, rF))),
          fr = ear_rewrite(fIn,
                           topology_guarded_argument(
                               sets.In, logic_eq_symmetry(saturated), f, true)),
          frt = topology_subset_member(f, R, retained, rr, fr),
          denied = logic_and_right(fol_rewrite(
              frt, set_difference_membership(f, F, set_singleton(f)))),
          result = topology_negate_after_contradiction(ear_contradiction(
              logic_from_truth(h, proof_symm(set_singleton_contains(f))),
              denied, boolean.False));
  fol_operators_end(folds, 2);
  surround_end(&s);
  return result;
}

static Theorem chain_class_member(Symbol origin, Symbol env, Symbol z) {
  Theorem def =
      topology_opened(require_grid_joined_class(topology_state), origin, env);
  ThmBody sel =
      topology_application(get_thm(def)->f, require_select(topology_state));
  Theorem t = topology_chain(proof_congruence(sets.In, proof_refl(z), def),
                             set_select_membership(z, sel.x, sel.y));
  return topology_chain(t, proof_congruence(boolean.And,
                                            proof_refl(set_in(z, sel.x)),
                                            fol_evaluate(z, sel.y)));
}
PROFILE_STATIC_PROOF(grid_edge_label_congruence, (void), ()) {
  require_topology_theorem(topology_state,
                           jordan_challenge("grid-edge-trace-equality"));
  EarScopes scopes;
  ear_scopes(&scopes);
  ThmBody law = conn_law("grid-edge-label-congruence");
  Symbol g = law.x, grid = unary(boolean.P0, Y), S = unary(boolean.P1, Y),
         a = boolean.P0, b = boolean.P1,
         aa[] = {unary(boolean.P0, a), unary(boolean.P1, a)},
         bb[] = {unary(boolean.P0, b), unary(boolean.P1, b)},
         xor= require_xor(topology_state);
  Theorem eq = topology_implication("grid-edge-trace-equality", X, grid,
                                    logic_assume(g)),
          same = fol_rewrite(
              eq,
              topology_opened(require_same_grid_edge(topology_state), a, b));
  ThmBody alternatives = topology_application(get_thm(same)->y, boolean.Or);
  Symbol choices[] = {alternatives.x, alternatives.y};
  Theorem branches[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = term(boolean.And, g, choices[i]);
    Theorem pair = logic_and_right(logic_assume(h)),
            left = topology_guarded_argument(sets.In, logic_and_left(pair), S,
                                             false),
            right = topology_guarded_argument(sets.In, logic_and_right(pair), S,
                                              false);
    branches[i] = logic_eq_congruence(xor, left, right);
    if (i) {
      Symbol atoms[] = {set_in(bb[1], S), set_in(bb[0], S)};
      branches[i] = topology_equal_chain(
          branches[i],
          topology_exact_under(
              h, boolean_equation(term(xor, atoms[0], atoms[1]),
                                  term(xor, atoms[1], atoms[0]), 2, atoms)));
    }
    branches[i] = ear_match(branches[i], law.y);
  }
  (void)aa;
  Theorem result = logic_or_cases(same, branches[0], branches[1]);
  ear_end(&scopes);
  return result;
}
PROFILE_STATIC_PROOF(grid_joined_class_transport, (void), ()) {
  require_topology_theorem(topology_state,
                           jordan_challenge("grid-family-joined-transitive"));
  require_topology_theorem(topology_state,
                           jordan_challenge("grid-family-joined-symmetric"));
  EarScopes scopes;
  ear_scopes(&scopes);
  FolFold folds[2];
  FolOperator ops[] = {{require_grid_family_joined(topology_state), 0, 2},
                       {require_grid_joined_class(topology_state), 0, 2}};
  fol_operators_begin(folds, 2, ops);
  ThmBody law = conn_law("grid-joined-class-transport");
  Symbol g = law.x, a = boolean.P0, b = boolean.P1,
         origin = unary(boolean.P0, Y), env = unary(boolean.P1, Y),
         S = term(require_grid_joined_class(topology_state), origin, env),
         pts[] = {a, b};
  Theorem given = logic_assume(g), typed = logic_and_left(given),
          joined = logic_and_right(given), directions[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = term(boolean.And, g, set_in(pts[i], S));
    Theorem member = fol_rewrite(logic_and_right(logic_assume(h)),
                                 chain_class_member(origin, env, pts[i])),
            step = logic_weaken(h, joined);
    if (i)
      step = topology_implication("grid-family-joined-symmetric",
                                  term(boolean.Pair, a, b), env, step);
    Theorem path = topology_implication(
                "grid-family-joined-transitive",
                term(boolean.Pair, origin,
                     term(boolean.Pair, pts[i], pts[1 - i])),
                env, bool_implications_conjoin(logic_and_right(member), step)),
            target = logic_weaken(h, i ? logic_and_left(typed)
                                       : logic_and_right(typed));
    Theorem shape = chain_class_member(origin, env, pts[1 - i]);
    target = fol_rewrite_reverse(
        ear_match(bool_implications_conjoin(target, path), get_thm(shape)->f),
        shape);
    directions[i] = logic_curry(target);
  }
  Theorem result = logic_equivalence(directions[0], directions[1]);
  fol_operators_end(folds, 2);
  ear_end(&scopes);
  return result;
}
static Theorem chain_forget_avoid(Symbol pair, Theorem fact, void *data) {
  Theorem opened = fol_rewrite(
      fact, topology_opened(require_grid_avoiding_edge(topology_state), pair,
                            *(Symbol *)data));
  return bool_implications_conjoin(logic_and_left(opened),
                                   logic_and_left(logic_and_right(opened)));
}
PROFILE_STATIC_PROOF(grid_two_connected_joined, (void), ()) {
  EarScopes scopes;
  ear_scopes(&scopes);
  FolFold joined;
  fol_fold_begin(&joined, require_grid_family_joined(topology_state));
  ThmBody law = conn_law("grid-two-connected-joined");
  Symbol g = law.x, E = unary(boolean.P0, Y), G = unary(boolean.P1, Y),
         a = boolean.P0, b = boolean.P1, joinEnv = term(boolean.Pair, E, G);
  Theorem given = logic_assume(g),
          conn = fol_rewrite(
              logic_and_left(given),
              topology_opened(require_grid_two_connected(topology_state), E,
                              G)),
          vertices = logic_and_right(given),
          tail = logic_and_right(logic_and_right(conn)),
          three = logic_and_left(tail), all = logic_and_right(tail),
          ex = third_vertex(E, G, a, b, three);
  Symbol c = fol_witness(get_thm(ex)->y, true);
  Theorem selected = fol_exists_eliminate(ex),
          apart = logic_and_right(selected), ne[2];
  Symbol pts[] = {a, b};
  ne[0] = logic_and_left(apart);
  ne[1] = logic_and_right(apart);
  for (unsigned i = 0; i < 2; ++i)
    ne[i] = fol_rewrite(
        ne[i],
        proof_diagonal_congruence(boolean.Not, eq_symmetric_values(c, pts[i])));
  Theorem path = fol_apply_bounded(
      fol_all_eliminate(all, term(boolean.Pair, a, term(boolean.Pair, b, c))),
      bool_implications_conjoin(vertices,
                                bool_implications_conjoin(ne[0], ne[1])),
      NULL);
  Symbol environment = env(E, G, c);
  Theorem raw = reach_open(a, b, environment, path),
          walk = logic_and_right(raw);
  Symbol w = fol_witness(get_thm(walk)->y, true);
  Theorem parts = fol_exists_eliminate(walk), simple = logic_and_left(parts),
          rest = logic_and_right(parts), ends = logic_and_left(rest),
          edges = ear_map_edges(
              w, edge_body(environment), marked_edge_body(joinEnv),
              logic_and_right(rest), chain_forget_avoid, &environment),
          result = marked_join_intro(a, b, joinEnv, w, simple, ends, edges);
  fol_fold_end(&joined);
  ear_end(&scopes);
  return result;
}
