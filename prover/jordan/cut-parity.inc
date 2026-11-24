/* Set-valued labels provide a geometry-independent cut argument. */
static Symbol cut_label_body(Symbol w, Symbol S) {
  return set_in(term(require_graph_apply(topology_state),
                     ctx_lift(w), context.Bvar0),
                ctx_lift(S));
}
static Theorem cut_value(Symbol w, Symbol S, Symbol k, Theorem bound) {
  Symbol g = get_thm(bound)->x,
         domain = unary(require_natural_successor(topology_state),
                        topology_walk_count(w)),
         body = cut_label_body(w, S),
         value = set_in(
             term(require_graph_apply(topology_state), w, k),
             S);
  Theorem v = topology_finite_label_value(domain, body, k, bound);
  v = topology_matched(
      v,
      eq_value(term(require_graph_apply(topology_state),
                    term(require_function_graph(topology_state), domain, body),
                    k),
               value));
  return topology_equal_chain(
      logic_eq_congruence(conditional.RoundBool, v, v),
      topology_exact_under(
          g, topology_chain(ite_round_definition(value),
                            proof_symm(logic_proposition(value)))));
}
static Theorem cut_delta(Theorem edge, Symbol S) {
  return fol_object_congruence(
      edge, term(require_xor(topology_state),
                 set_in(unary(boolean.P0, context.Bvar0), ctx_lift(S)),
                 set_in(unary(boolean.P1, context.Bvar0), ctx_lift(S))));
}
static Theorem cut_step(Symbol S, Symbol k, Theorem nn, Theorem inN) {
  Symbol n = topology_walk_count(X);
  Theorem fixed = topology_walk_fixed_natural(n, nn),
          old = logic_eq_rewrite(
              inN, topology_guarded_argument(sets.In, logic_eq_symmetry(fixed),
                                             k, true)),
          edge = topology_implication("polygon-edge-step", X, k, old),
          a = cut_value(
              X, S, k,
              topology_walk_successor_member(
                  n, k, nn, logic_or_intro(inN, eq_value(k, n), false))),
          b = cut_value(X, S,
                        unary(require_natural_successor(topology_state), k),
                        topology_walk_next_member(n, k, nn, inN));
  return topology_equal_chain(cut_delta(edge, S),
                              logic_eq_symmetry(logic_eq_congruence(
                                  require_xor(topology_state), a, b)));
}
static Theorem cut_close(Symbol S, Theorem nn) {
  Symbol n = topology_walk_count(X), g = get_thm(nn)->x,
         edge = require_polygon_edge(topology_state),
         apply = require_graph_apply(topology_state),
         xor= require_xor(topology_state),
         dom = unary(require_natural_successor(topology_state), n),
         f = term(require_function_graph(topology_state), dom,
                  cut_label_body(X, S));
  Theorem e = topology_guarded_argument(
      edge, logic_eq_symmetry(topology_walk_fixed_natural(n, nn)), X, true);
  e = topology_equal_chain(
      e, logic_from_truth(g, topology_truth("polygon-edge-close", X, Y)));
  Theorem first = topology_opened(require_walk_start(topology_state), X, X);
  first =
      topology_chain(first, fol_equal(get_thm(first)->f,
                                      term(apply, X, boolean.False)));
  Theorem a = topology_guarded_argument(
              sets.In, topology_polygon_last_value(nn), S, false),
          b = topology_exact_under(
              g, proof_congruence(sets.In, first, proof_refl(S))),
          change = topology_equal_chain(cut_delta(e, S),
                                        logic_eq_congruence(xor, a, b));
  Theorem bounds[] = {topology_natural_zero_successor(n, nn),
                      topology_ordinal_self_successor_member(n, g)},
          v[2];
  Symbol ids[] = {boolean.False, n};
  for (unsigned i = 0; i < 2; ++i) {
    bounds[i] = logic_eq_rewrite(
        bounds[i],
        topology_guarded_argument(
            sets.In, logic_eq_symmetry(topology_walk_next_as_successor(n, nn)),
            ids[i], true));
    v[i] = cut_value(X, S, ids[i],
                     topology_matched(bounds[i], set_in(ids[i], dom)));
  }
  change = topology_equal_chain(
      change, logic_eq_symmetry(logic_eq_congruence(xor, v[1], v[0])));
  Symbol atoms[] = {
      unary(conditional.RoundBool, term(apply, f, n)),
      unary(conditional.RoundBool, term(apply, f, boolean.False))};
  return topology_equal_chain(
      change,
      topology_exact_under(g, boolean_equation(term(xor, atoms[0], atoms[1]),
                                               term(xor, atoms[1], atoms[0]), 2,
                                               atoms)));
}
static Theorem cut_indices_member(Symbol w, Symbol S, Symbol k) {
  Theorem def =
      topology_opened(require_polygon_cut_indices(topology_state), w, S);
  ThmBody sel =
      topology_application(get_thm(def)->f, require_select(topology_state));
  Theorem result = topology_chain(proof_congruence(sets.In, proof_refl(k), def),
                                  set_select_membership(k, sel.x, sel.y));
  return topology_chain(result, proof_congruence(boolean.And,
                                                 proof_refl(set_in(k, sel.x)),
                                                 fol_evaluate(k, sel.y)));
}
PROFILE_STATIC_PROOF(polygon_cut_parity, (void), ()) {
  const char *deps[] = {"polygon-edge-step", "polygon-edge-close"};
  for (unsigned i = 0; i < 2; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  const char *cards[] = {"cycle-changes-membership",
                         "sequence-changes-membership", "cycle-changes-parity"};
  for (unsigned i = 0; i < 3; ++i)
    require_cardinal_theorem(topology_state, cardinal_challenge(cards[i]));
  (void)fun_graph_value(topology_state, X, Y, X);
  CyclicScopes scopes;
  cyclic_scopes(&scopes);
  FolFold cut;
  fol_fold_begin(&cut, require_polygon_cut_indices(topology_state));
  Symbol n = topology_walk_count(X), g = unary(require_natural(topology_state), n),
         domain = unary(require_natural_successor(topology_state), n),
         f = term(require_function_graph(topology_state), domain,
                  cut_label_body(X, Y)),
         C = term(require_polygon_cut_indices(topology_state), X, Y),
         D = term(require_cycle_changes(topology_state), n, f), ss[] = {C, D};
  Theorem nn = logic_assume(g), sub[2];
  for (unsigned side = 0; side < 2; ++side) {
    Symbol k = set_subset_witness(ss[side], ss[1 - side]),
           h = term(boolean.And, g, set_in(k, ss[side]));
    Theorem shapes[] = {cut_indices_member(X, Y, k),
                        cyclic_changes_member(k, f)},
            source =
                logic_rewrite(topology_matched(logic_and_right(logic_assume(h)),
                                               get_thm(shapes[side])->out),
                              shapes[side]),
            cases;
    if (!side) {
      Theorem bound =
          topology_matched(logic_and_left(source), set_in(k, domain));
      bound = logic_eq_rewrite(
          bound,
          topology_guarded_argument(
              sets.In, topology_walk_next_as_successor(n, logic_weaken(h, nn)),
              k, true));
      cases = logic_rewrite(bound, topology_exact_truth(topology_walk_set_truth(
                                       "successor-membership", n, k)));
    } else
      cases = source;
    ThmBody alternatives = topology_application(get_thm(cases)->y, boolean.Or);
    Symbol choices[] = {alternatives.x, alternatives.y};
    Theorem branches[2];
    for (unsigned closing = 0; closing < 2; ++closing) {
      Symbol local = term(boolean.And, h, choices[closing]);
      Theorem choice = logic_and_right(logic_assume(local)),
              index = side ? logic_and_left(choice) : choice,
              number = logic_weaken(local, nn),
              condition = side ? logic_and_right(choice)
                               : logic_weaken(local, logic_and_right(source));
      if (side && !closing)
        index = logic_eq_rewrite(
            index,
            topology_guarded_argument(
                sets.In, topology_walk_fixed_natural(n, number), k, true));
      Theorem bound = topology_walk_successor_member(
                  n, k, number,
                  logic_or_intro(index, closing ? set_in(k, n) : eq_value(k, n),
                                 closing != 0)),
              changed;
      if (!closing)
        changed = cut_step(Y, k, number, index);
      else
        changed = topology_equal_chain(
            cut_delta(topology_guarded_argument(
                          require_polygon_edge(topology_state), index, X, true),
                      Y),
            cut_close(Y, number));
      if (side) {
        Theorem delta = logic_eq_rewrite(
            topology_matched(
                condition,
                topology_application(get_thm(changed)->y, equality_axioms.Eq)
                    .y),
            logic_eq_symmetry(changed));
        branches[closing] = logic_rewrite_reverse(
            topology_matched(bool_implications_conjoin(bound, delta),
                             get_thm(shapes[0])->f),
            shapes[0]);
      } else {
        Theorem delta = logic_eq_rewrite(
            topology_matched(
                condition,
                topology_application(get_thm(changed)->y, equality_axioms.Eq)
                    .x),
            changed);
        if (!closing)
          index = logic_eq_rewrite(
              index,
              topology_guarded_argument(
                  sets.In,
                  logic_eq_symmetry(topology_walk_fixed_natural(n, number)), k,
                  true));
        Theorem pair = bool_implications_conjoin(index, delta);
        ThmBody target =
            topology_application(get_thm(shapes[1])->f, boolean.Or);
        pair = topology_matched(pair, closing ? target.y : target.x);
        branches[closing] = logic_rewrite_reverse(
            logic_or_intro(pair, closing ? target.x : target.y, closing != 0),
            shapes[1]);
      }
    }
    sub[side] =
        set_subset_intro(ss[side], ss[1 - side],
                         logic_curry(topology_matched(
                             logic_or_cases(cases, branches[0], branches[1]),
                             set_in(k, ss[1 - side]))));
  }
  Theorem same = logic_rewrite(bool_implications_conjoin(sub[0], sub[1]),
                               set_extensionality(C, D)),
          parity = fol_object_congruence(
              same, unary(require_set_parity(topology_state), context.Bvar0)),
          law = topology_cardinal_truth("cycle-changes-parity", n, f);
  ThmBody p = topology_application(get_thm(law)->f, boolean.Impl);
  Theorem even =
              logic_apply(logic_from_truth(g, law), topology_matched(nn, p.x)),
          result = topology_equal_chain(parity, even);
  fol_fold_end(&cut);
  cyclic_end(&scopes);
  return result;
}

PROFILE_STATIC_PROOF(grid_cycle_single_cut_impossible, (void), ()) {
  const char *deps[] = {"polygon-cut-parity", "polygon-edge-trace-injective"};
  for (unsigned i = 0; i < 2; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  require_cardinal_theorem(topology_state,
                           cardinal_challenge("set-parity-singleton"));
  CyclicScopes scopes;
  cyclic_scopes(&scopes);
  FolFold folds[4];
  FolOperator ops[] = {{require_polygon_cut_indices(topology_state), 0, 2},
                       {require_polygon_edge_trace(topology_state), 0, 2},
                       {require_polygon_edge_set(topology_state), 0, 1},
                       {require_grid_polygon(topology_state), 0, 2}};
  fol_operators_begin(folds, 4, ops);
  Symbol challenge = definition_require(
      topology_state,
      &jordan_challenge("grid-cycle-single-cut-impossible")->recipe);
  ThmBody law = topology_application(
      get_thm(topology_opened(challenge, X, Y))->f, boolean.Impl);
  Symbol g = law.x, grid = unary(boolean.P0, Y), tail = unary(boolean.P1, Y),
         S = unary(boolean.P0, tail), mark = unary(boolean.P1, tail),
         n = topology_walk_count(X),
         dom = unary(require_natural_successor(topology_state), n),
         cut = term(require_polygon_cut_indices(topology_state), X, S),
         trace = require_polygon_edge_trace(topology_state);
  Theorem given = logic_assume(g), polygon = logic_and_left(given),
          inF = logic_and_left(logic_and_right(given)),
          all = logic_and_right(logic_and_right(given)),
          nn = topology_polygon_natural(logic_and_left(fol_rewrite(
              polygon,
              topology_opened(require_grid_polygon(topology_state), X, grid))));
  Theorem def = topology_opened(require_polygon_edge_set(topology_state), X, X);
  ThmBody image = topology_application(get_thm(def)->f, sets.Image);
  Theorem ex = fol_rewrite(
      fol_rewrite(inF, proof_congruence(sets.In, proof_refl(mark), def)),
      set_image_membership(mark, image.x, image.y));
  Symbol i = fol_witness(get_thm(ex)->y, true);
  Theorem origin = fol_exists_eliminate(ex),
          ib = topology_matched(logic_and_left(origin), set_in(i, dom)),
          same = topology_matched(logic_and_right(origin),
                                  eq_value(mark, term(trace, X, i)));
  Symbol singleton = set_singleton(i), ss[] = {cut, singleton};
  Theorem sub[2];
  for (unsigned side = 0; side < 2; ++side) {
    Symbol k = set_subset_witness(ss[side], ss[1 - side]),
           h = term(boolean.And, g, set_in(k, ss[side]));
    Theorem source = logic_and_right(logic_assume(h)), bound, identity;
    if (!side) {
      Theorem parts = fol_rewrite(source, cut_indices_member(X, S, k));
      bound = topology_matched(logic_and_left(parts), set_in(k, dom));
      Theorem change = fol_all_eliminate(logic_weaken(h, all), k);
      change = logic_apply(
          change,
          topology_matched(
              bound, topology_application(get_thm(change)->y, boolean.Impl).x));
      Theorem equal =
          fol_eq_rewrite_bounded(logic_and_right(parts), change, NULL);
      equal = topology_equal_chain(equal, logic_weaken(h, same));
      Theorem kb = fol_eq_rewrite_bounded(
                  bound,
                  topology_guarded_argument(
                      sets.In,
                      topology_walk_next_as_successor(n, logic_weaken(h, nn)),
                      k, true),
                  NULL),
              ji = fol_eq_rewrite_bounded(
                  logic_weaken(h, ib),
                  topology_guarded_argument(
                      sets.In,
                      topology_walk_next_as_successor(n, logic_weaken(h, nn)),
                      i, true),
                  NULL);
      Theorem inject = topology_implication(
          "polygon-edge-trace-injective", X,
          term(boolean.Pair, grid, term(boolean.Pair, k, i)),
          bool_implications_conjoin(logic_weaken(h, polygon),
                                    bool_implications_conjoin(kb, ji)));
      identity = logic_apply(
          inject,
          topology_matched(
              equal, topology_application(get_thm(inject)->y, boolean.Impl).x));
      source = fol_rewrite_reverse(identity, set_singleton_membership(k, i));
    } else {
      identity = fol_rewrite(source, set_singleton_membership(k, i));
      bound = fol_eq_rewrite_bounded(
          logic_weaken(h, ib),
          topology_guarded_argument(sets.In, logic_eq_symmetry(identity), dom,
                                    false),
          NULL);
      Theorem edge = topology_guarded_argument(trace, identity, X, true);
      edge =
          topology_equal_chain(edge, logic_eq_symmetry(logic_weaken(h, same)));
      Theorem change = fol_all_eliminate(logic_weaken(h, all), k);
      change = logic_apply(
          change,
          topology_matched(
              bound, topology_application(get_thm(change)->y, boolean.Impl).x));
      Theorem delta =
          fol_eq_rewrite_bounded(edge, logic_eq_symmetry(change), NULL);
      Theorem shape = cut_indices_member(X, S, k);
      source = fol_rewrite_reverse(
          topology_matched(bool_implications_conjoin(bound, delta),
                           get_thm(shape)->f),
          shape);
    }
    sub[side] = set_subset_intro(
        ss[side], ss[1 - side],
        logic_curry(topology_matched(source, set_in(k, ss[1 - side]))));
  }
  Theorem sameSet = fol_rewrite(bool_implications_conjoin(sub[0], sub[1]),
                                set_extensionality(cut, singleton)),
          odd = fol_object_congruence(
              sameSet,
              unary(require_set_parity(topology_state), context.Bvar0));
  odd = topology_equal_chain(
      odd, logic_from_truth(
               g, topology_cardinal_truth("set-parity-singleton", i, i)));
  Theorem even = topology_implication("polygon-cut-parity", X, S, nn),
          absurd = topology_equal_chain(logic_eq_symmetry(odd), even),
          result = logic_eq_rewrite(
              logic_from_truth(g, proof_refl(boolean.True)), absurd);
  fol_operators_end(folds, 4);
  cyclic_end(&scopes);
  return result;
}
