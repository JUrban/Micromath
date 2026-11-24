static Theorem an_scaled_definition(Symbol data, Symbol curve, Symbol *graph,
                                    Symbol *body) {
  Theorem def =
      topology_opened(require_scaled_curve(topology_state), data, curve);
  *graph = get_thm(def)->f;
  *body =
      topology_application(*graph, require_function_graph(topology_state)).y;
  return def;
}
static Theorem scaled_curve_value(void) {
  require_topology_theorem(topology_state,
                           jordan_challenge("real-graph-value"));
  AnnulusScopes scope;
  an_begin(&scope);
  FolFold folded;
  fol_fold_begin(&folded, require_scaled_curve(topology_state));
  Symbol graph, body;
  Theorem def = an_scaled_definition(boolean.P0, boolean.P1, &graph, &body);
  Symbol g = unary(require_real(topology_state), Y),
         at = require_graph_apply(topology_state);
  Theorem result = topology_equal_chain(
      topology_exact_under(g, proof_congruence(at, def, proof_refl(Y))),
      topology_real_graph_value(body, Y, logic_assume(g)));
  fol_fold_end(&folded);
  an_end(&scope);
  return result;
}
static Theorem an_similarity_member(Symbol data, Symbol z, Symbol guard) {
  Theorem def =
      topology_opened(require_plane_similarity(topology_state), data, z);
  ThmBody pair = topology_application(get_thm(def)->f,
                                      require_complex_pair(topology_state));
  Theorem typed = topology_chain(
      complex_truth(topology_state, "cpx-pair-valid", pair.x, pair.y),
      proof_diagonal_congruence(require_complex(topology_state),
                                proof_symm(def)));
  return logic_from_truth(
      guard,
      topology_chain(
          typed,
          proof_symm(complex_equation(
              topology_state, "cpx-set-membership",
              term(require_plane_similarity(topology_state), data, z), Y))));
}
static Theorem scaled_curve_map(void) {
  const char *deps[] = {"cpx-pair-valid", "cpx-set-membership"};
  for (unsigned i = 0; i < 2; ++i)
    require_complex_theorem(topology_state, complex_challenge(deps[i]));
  AnnulusScopes scope;
  an_begin(&scope);
  FolFold folds[2];
  FolOperator ops[] = {{require_scaled_curve(topology_state), 0, 2},
                       {sets.Image, 2, 2}};
  fol_operators_begin(folds, 2, ops);
  Symbol graph, body;
  Theorem def = an_scaled_definition(X, Y, &graph, &body);
  Symbol reals = require_real_set(topology_state),
         complexes = require_complex_set(topology_state),
         image = set_image(reals, body),
         w = set_subset_witness(image, complexes),
         g = term(boolean.And, boolean.True, set_in(w, image));
  Theorem ex = fol_rewrite(logic_and_right(logic_assume(g)),
                           set_image_membership(w, reals, body));
  Symbol t = fol_witness(get_thm(ex)->y, true);
  Theorem chosen = fol_exists_eliminate(ex), evaluated = fol_value(t, body);
  ThmBody h = topology_application(get_thm(evaluated)->f,
                                   require_plane_similarity(topology_state));
  Theorem typed = an_similarity_member(h.x, h.y, g),
          eq = topology_equal_chain(logic_and_right(chosen),
                                    topology_exact_under(g, evaluated));
  typed = fol_eq_rewrite_bounded(
      typed,
      topology_guarded_argument(sets.In, logic_eq_symmetry(eq), complexes,
                                false),
      NULL);
  Theorem subset = set_subset_intro(image, complexes, logic_curry(typed));
  subset = fol_rewrite(
      subset, proof_congruence(sets.Subset,
                               proof_symm(topology_exact_truth(fun_graph_range(
                                   topology_state, reals, body))),
                               proof_refl(complexes)));
  Theorem result = bool_implications_conjoin(
      logic_from_truth(boolean.True,
                       fun_graph_function(topology_state, reals, body)),
      bool_implications_conjoin(
          logic_from_truth(boolean.True,
                           fun_graph_domain(topology_state, reals, body)),
          subset));
  result = fol_rewrite_reverse(
      result,
      topology_opened(require_real_complex_map(topology_state), graph, graph));
  result = fol_rewrite(
      result, proof_diagonal_congruence(
                  require_real_complex_map(topology_state), proof_symm(def)));
  fol_operators_end(folds, 2);
  an_end(&scope);
  return logic_close(result);
}
static Theorem an_at(Symbol f, Symbol t, Theorem continuous, Theorem real) {
  Theorem all = logic_and_right(fol_rewrite(
      continuous,
      topology_opened(require_real_complex_continuous(topology_state), f, f)));
  return fol_rewrite(
      fol_apply_bounded(fol_all_eliminate(all, t), real, NULL),
      topology_opened(require_real_complex_continuous_at(topology_state), f,
                      t));
}
static Theorem an_abs_normalized(Symbol x) {
  Theorem def = topology_opened(require_real_abs(topology_state), x, x);
  ThmBody m =
      topology_application(get_thm(def)->f, require_real_max(topology_state));
  Theorem norm = topology_chain(
      proof_diagonal_congruence(require_to_real(topology_state), def),
      real_operation_normalized(topology_state,
                                require_real_max(topology_state), m.x, m.y));
  return topology_chain(norm, proof_symm(def));
}
static Theorem continuous_scaled_unit_curve(void) {
  const char *deps[] = {"scaled-curve-map", "scaled-curve-value",
                        "plane-similarity-mixed-bound", "positive-radius-scale",
                        "distance-real-axis"};
  an_prepare(deps, 5);
  real_ordered_product_prepare(topology_state);
  require_real_theorem(topology_state, real_challenge("real-distributive"));
  AnnulusScopes scope;
  an_begin(&scope);
  FolFold folds[3];
  FolOperator ops[] = {{require_scaled_curve(topology_state), 0, 2},
                       {require_real_mul(topology_state), 0, 2},
                       {require_real_continuous(topology_state), 0, 1}};
  fol_operators_begin(folds, 3, ops);
  ThmBody law = an_law("continuous-scaled-unit-curve");
  Symbol g = law.x, f = boolean.P1, q = Y, p = boolean.P0,
         curve = term(require_scaled_curve(topology_state), X, Y),
         continuous = require_real_complex_continuous(topology_state),
         atop = require_real_complex_continuous_at(topology_state),
         real = require_real(topology_state),
         at = require_graph_apply(topology_state),
         d = require_plane_distance(topology_state),
         lt = require_real_less(topology_state),
         le = require_real_le(topology_state),
         abs = require_real_abs(topology_state),
         sub = require_real_sub(topology_state),
         mul = require_real_mul(topology_state),
         add = require_real_add(topology_state),
         min = require_real_min(topology_state);
  Theorem given = logic_assume(g),
          fr = fol_rewrite(
              logic_and_left(logic_and_left(given)),
              topology_opened(require_real_continuous(topology_state), f, f)),
          fc = logic_and_left(fr), types = logic_and_right(fr),
          qc = logic_and_right(logic_and_left(given)),
          bounded = logic_and_right(given);
  Theorem outer = topology_opened(continuous, curve, curve);
  Symbol every = topology_application(get_thm(outer)->f, boolean.And).y,
         t = fol_witness(every, false),
         h = term(boolean.And, g, unary(real, t));
  Theorem tr = logic_and_right(logic_assume(h)),
          fa = an_at(f, t, logic_weaken(h, fc), tr),
          qa = an_at(q, t, logic_weaken(h, qc), tr);
  Theorem local = topology_opened(atop, curve, t);
  Symbol epsall = get_thm(local)->f, e = fol_witness(epsall, false);
  ThmBody eps = topology_application(
      get_thm(fol_evaluate(e, fol_body(epsall, false)))->f, boolean.Impl);
  Symbol k = term(boolean.And, h, eps.x), ft = term(at, f, t),
         qt = term(at, q, t), aft = unary(abs, ft),
         K = term(add, aft, boolean.True);
  Theorem kp = topology_weak_strict(
      boolean.False, aft, K,
      logic_from_truth(k, topology_absolute_nonnegative(ft)),
      topology_add_positive_above(
          aft, boolean.True,
          logic_from_truth(k, real_one_positive(topology_state))));
  Theorem small = topology_implication(
      "positive-radius-scale", K, e,
      bool_implications_conjoin(
          kp, logic_and_right(logic_and_right(logic_assume(k)))));
  Symbol eta = fol_witness(get_thm(small)->y, true);
  Theorem ep = fol_exists_eliminate(small), deltas[2];
  Symbol delta[2];
  Theorem locals[] = {fa, qa};
  for (unsigned i = 0; i < 2; ++i) {
    Theorem ex =
        fol_apply_bounded(fol_all_eliminate(logic_weaken(k, locals[i]), eta),
                          logic_and_left(ep), NULL);
    delta[i] = fol_witness(get_thm(ex)->y, true);
    deltas[i] = fol_exists_eliminate(ex);
  }
  Symbol radius = term(min, delta[0], delta[1]);
  Theorem rp = topology_minimum_positive(
              delta[0], delta[1], logic_and_right(logic_and_left(deltas[0])),
              logic_and_right(logic_and_left(deltas[1]))),
          rt = logic_from_truth(k, real_truth(topology_state, "real-min-valid",
                                              delta[0], delta[1]));
  ThmBody deltaBody = topology_application(
      get_thm(fol_evaluate(radius, fol_body(eps.y, true)))->f, boolean.And);
  Symbol allu = deltaBody.y, u = fol_witness(allu, false);
  ThmBody ua = topology_application(
      get_thm(fol_evaluate(u, fol_body(allu, false)))->f, boolean.Impl);
  Symbol m = term(boolean.And, k, ua.x), fu = term(at, f, u),
         qu = term(at, q, u), difference = unary(abs, term(sub, fu, ft)),
         gap = term(d, qu, qt), norm = term(d, qu, boolean.False),
         scaled = term(mul, aft, gap), scaledEta = term(mul, aft, eta);
  Theorem close[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol input = unary(abs, term(sub, u, t));
    Theorem near = topology_strict_weak(
        input, radius, delta[i],
        logic_and_right(logic_and_right(logic_assume(m))),
        logic_from_truth(m, topology_minimum_bound(delta[0], delta[1], i)));
    close[i] = fol_apply_bounded(
        fol_all_eliminate(logic_weaken(m, logic_and_right(deltas[i])), u),
        bool_implications_conjoin(
            logic_and_left(logic_and_right(logic_assume(m))), near),
        NULL);
  }
  Theorem fvalid[2];
  Symbol pts[] = {u, t};
  for (unsigned i = 0; i < 2; ++i)
    fvalid[i] =
        fol_apply_bounded(fol_all_eliminate(logic_weaken(m, types), pts[i]),
                          logic_extract(m, unary(real, pts[i])), NULL);
  close[0] = fol_eq_rewrite_bounded(
      close[0],
      topology_guarded_argument(
          lt, topology_actual_real_distance(fu, ft, fvalid[0], fvalid[1]), eta,
          false),
      NULL);
  Theorem normBound =
      fol_apply_bounded(fol_all_eliminate(logic_weaken(m, bounded), u),
                        logic_extract(m, unary(real, u)), NULL);
  Theorem first = real_order_multiply(
      topology_state, norm, boolean.True, difference, normBound,
      logic_from_truth(m, topology_absolute_nonnegative(term(sub, fu, ft))));
  Theorem unit =
      topology_chain(an_eq("real-mul-comm", boolean.True, difference),
                     an_eq("real-mul-one", difference, difference));
  unit = topology_chain(unit, an_abs_normalized(term(sub, fu, ft)));
  first = fol_rewrite(
      first,
      proof_congruence(le, an_eq("real-mul-comm", norm, difference), unit));
  Theorem second = real_order_multiply(
      topology_state, gap, eta, aft,
      topology_strict_to_weak(gap, eta, close[1]),
      logic_from_truth(m, topology_absolute_nonnegative(ft)));
  second =
      fol_rewrite(second, proof_congruence(le, an_eq("real-mul-comm", gap, aft),
                                           an_eq("real-mul-comm", eta, aft)));
  Theorem sum = topology_weak_strict_sum(scaled, scaledEta, difference, eta,
                                         second, close[0]);
  sum = fol_rewrite(
      sum, proof_congruence(lt, an_eq("real-add-comm", scaled, difference),
                            an_eq("real-add-comm", scaledEta, eta)));
  Theorem bound = logic_from_truth(
      m, topology_truth("plane-similarity-mixed-bound",
                        term(boolean.Pair, term(boolean.Pair, p, fu), ft),
                        term(boolean.Pair, qu, qt)));
  Symbol l = term(require_plane_similarity(topology_state),
                  term(boolean.Pair, p, fu), qu),
         r = term(require_plane_similarity(topology_state),
                  term(boolean.Pair, p, ft), qt),
         actual = term(d, l, r), middle = term(add, difference, scaled);
  Theorem reduce = real_order_add(topology_state, term(mul, difference, norm),
                                  difference, scaled, first);
  bound = topology_transitive(actual,
                              term(add, term(mul, difference, norm), scaled),
                              middle, bound, reduce);
  Theorem final = topology_weak_strict(actual, middle,
                                       term(add, eta, scaledEta), bound, sum);
  // eta is a chosen real: keep its normalization conditional, not a new atom.
  Theorem etaFixed =
      an_fixed(eta, logic_weaken(m, logic_and_left(logic_and_left(ep))));
  Theorem normalizedSum = topology_equal_chain(
      topology_exact_under(
          m, topology_chain(an_eq("real-mul-comm", K, eta),
                            an_eq("real-distributive",
                                  term(boolean.Pair, eta, aft), boolean.True))),
      topology_exact_under(
          m, proof_congruence(add, an_eq("real-mul-comm", eta, aft),
                              an_eq("real-mul-one", eta, eta))));
  normalizedSum = topology_equal_chain(
      normalizedSum, topology_guarded_argument(add, etaFixed, scaledEta, true));
  normalizedSum = topology_equal_chain(
      normalizedSum,
      topology_exact_under(m, an_eq("real-add-comm", scaledEta, eta)));
  final = fol_eq_rewrite_bounded(
      final,
      topology_guarded_argument(lt, logic_eq_symmetry(normalizedSum), actual,
                                true),
      NULL);
  final = topology_strict_weak(actual, term(mul, K, eta), e, final,
                               logic_weaken(m, logic_and_right(ep)));
  Theorem values[2];
  for (unsigned i = 0; i < 2; ++i)
    values[i] =
        topology_implication("scaled-curve-value", term(boolean.Pair, X, Y),
                             pts[i], logic_extract(m, unary(real, pts[i])));
  Theorem dist =
      topology_guarded_argument(d, values[0], term(at, curve, t), false);
  dist = topology_equal_chain(dist,
                              topology_guarded_argument(d, values[1], l, true));
  final = fol_eq_rewrite_bounded(
      final, topology_guarded_argument(lt, logic_eq_symmetry(dist), e, false),
      NULL);
  Theorem everyU = fol_all_intro(allu, logic_curry(final)),
          exists =
              fol_exists_intro(eps.y, radius,
                               bool_implications_conjoin(
                                   bool_implications_conjoin(rt, rp), everyU)),
          localFact = fol_rewrite_reverse(
              fol_all_intro(epsall, logic_curry(exists)), local),
          everywhere = fol_all_intro(every, logic_curry(localFact));
  Theorem result = fol_rewrite_reverse(
      bool_implications_conjoin(
          logic_from_truth(g, topology_truth("scaled-curve-map", X, Y)),
          everywhere),
      outer);
  fol_operators_end(folds, 3);
  an_end(&scope);
  return result;
}
