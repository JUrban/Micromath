static Theorem fan_similarity_zero(Symbol p, Symbol z) {
  Symbol pair = require_complex_pair(topology_state),
         mul = require_real_mul(topology_state),
         add = require_real_add(topology_state),
         h = require_plane_similarity(topology_state),
         geometry = term(boolean.Pair, p, boolean.False);
  Theorem def = topology_opened(h, geometry, z);
  Theorem axes[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol proj = i ? require_complex_imag_part(topology_state)
                    : require_complex_real_part(topology_state),
           pc = unary(proj, p), zc = unary(proj, z);
    Theorem zero = topology_chain(an_eq("real-mul-comm", boolean.False, zc),
                                  an_eq("real-mul-zero", zc, zc));
    axes[i] = topology_chain(proof_congruence(add, proof_refl(pc), zero),
                             an_eq("real-add-zero", pc, pc));
    axes[i] = topology_chain(
        axes[i], complex_coordinate_normalized(topology_state, i, p));
  }
  Theorem result =
      topology_chain(def, proof_congruence(pair, axes[0], axes[1]));
  result = topology_chain(
      result, complex_equation(topology_state, "cpx-pair-roundtrip", p, p));
  (void)mul;
  return result;
}
static Theorem spoke_value(void) {
  const char *deps[] = {"clamped-value", "scaled-curve-value",
                        "constant-value"};
  an_prepare(deps, 3);
  AnnulusScopes sc;
  an_begin(&sc);
  FolFold folds[5];
  FolOperator ops[] = {{require_square_spoke(topology_state), 0, 2},
                       {require_spoke_radius(topology_state), 0, 2},
                       {require_scaled_curve(topology_state), 0, 2},
                       {require_constant_curve(topology_state), 0, 1},
                       {require_to_cpx(topology_state), 0, 1}};
  fol_operators_begin(folds, 5, ops);
  Symbol g = set_in(Y, require_real_unit_interval(topology_state)),
         geometry = boolean.P0, u = boolean.P1, p = unary(boolean.P0, geometry),
         r = unary(boolean.P1, geometry),
         at = require_graph_apply(topology_state),
         b = term(at,
                  term(require_square_boundary_loop(topology_state),
                       boolean.False, boolean.True),
                  u),
         hom = require_plane_similarity(topology_state);
  Theorem def =
      topology_opened(require_square_spoke(topology_state), geometry, u);
  Symbol raw = topology_application(get_thm(def)->f,
                                    require_clamped_curve(topology_state))
                   .x;
  ThmBody scale =
      topology_application(raw, require_scaled_curve(topology_state));
  Theorem result =
      topology_exact_under(g, proof_congruence(at, def, proof_refl(Y)));
  result = topology_equal_chain(
      result, topology_implication("clamped-value", raw, Y, logic_assume(g)));
  result = topology_equal_chain(
      result, topology_implication("scaled-curve-value",
                                   term(boolean.Pair, scale.x, scale.y), Y,
                                   subarc_real(Y, logic_assume(g))));
  Theorem cv = topology_implication("constant-value", b, Y,
                                    subarc_real(Y, logic_assume(g)));
  Symbol rad = term(require_spoke_radius(topology_state), r, Y);
  Theorem rd = topology_opened(require_spoke_radius(topology_state), r, Y);
  Symbol oldRad = get_thm(rd)->f, data = term(boolean.Pair, p, oldRad);
  result = topology_equal_chain(result,
                                topology_guarded_argument(hom, cv, data, true));
  // Similarity already normalizes its complex argument through coordinates.
  Theorem norm =
      topology_opened(hom, data, unary(require_to_cpx(topology_state), b));
  ThmBody args = topology_application(get_thm(norm)->f,
                                      require_complex_pair(topology_state));
  Theorem axes[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol project = i ? require_complex_imag_part(topology_state)
                       : require_complex_real_part(topology_state);
    axes[i] = proof_congruence(
        require_real_add(topology_state), proof_refl(unary(project, p)),
        proof_congruence(require_real_mul(topology_state), proof_refl(oldRad),
                         complex_projection_normalized(topology_state, i, b)));
  }
  norm = topology_chain(
      norm,
      proof_congruence(require_complex_pair(topology_state), axes[0], axes[1]));
  norm = topology_chain(norm, proof_symm(topology_opened(hom, data, b)));
  result = topology_equal_chain(result, topology_exact_under(g, norm));
  result = topology_equal_chain(
      result,
      topology_exact_under(
          g, proof_congruence(
                 hom,
                 proof_congruence(boolean.Pair, proof_refl(p), proof_symm(rd)),
                 proof_refl(b))));
  (void)rad;
  (void)args;
  fol_operators_end(folds, 5);
  an_end(&sc);
  return result;
}
static Theorem fan_spoke_parts(Symbol geometry, Symbol u, Theorem valid) {
  return fol_rewrite(
      fol_rewrite(valid,
                  topology_opened(require_square_spoke_valid(topology_state),
                                  geometry, u)),
      topology_opened(require_annulus_connector_valid(topology_state), geometry,
                      term(boolean.Pair, u, u)));
}
static Theorem fan_spoke_range(Symbol r, Symbol t, Theorem real,
                               Theorem positive, Theorem unit) {
  Symbol g = get_thm(unit)->x,
         rh = term(require_real_mul(topology_state), r, an_half()),
         radius = term(require_spoke_radius(topology_state), r, t),
         min = require_real_min(topology_state),
         max = require_real_max(topology_state),
         le = require_real_le(topology_state);
  Theorem half = an_radius_interval(r, real, positive),
          nonnegative =
              topology_strict_to_weak(boolean.False, rh, logic_and_left(half)),
          lo =
              fol_rewrite(nonnegative, an_eq("real-le-min", boolean.False, rh));
  lo = topology_equal_chain(
      lo, topology_exact_under(g, topology_zero_normalized()));
  Theorem hi = fol_rewrite(nonnegative, topology_opened(le, boolean.False, rh));
  hi = topology_equal_chain(
      hi, topology_exact_under(
              g, real_operation_normalized(topology_state,
                                           require_real_mul(topology_state), r,
                                           an_half())));
  Theorem range =
      topology_implication("segment-parameter-range",
                           term(boolean.Pair, boolean.False, rh), t, unit);
  range = fol_rewrite(
      range,
      proof_congruence(sets.In,
                       proof_symm(topology_opened(
                           require_spoke_radius(topology_state), r, t)),
                       proof_refl(term(require_real_interval(topology_state),
                                       term(min, boolean.False, rh),
                                       term(max, boolean.False, rh)))));
  range = fol_rewrite(
      range, topology_interval_member(radius, term(min, boolean.False, rh),
                                      term(max, boolean.False, rh)));
  Theorem lower = fol_eq_rewrite_bounded(
              logic_and_left(logic_and_right(range)),
              topology_guarded_argument(le, lo, radius, false), NULL),
          upper = fol_eq_rewrite_bounded(
              logic_and_right(logic_and_right(range)),
              topology_guarded_argument(le, hi, radius, true), NULL);
  return bool_implications_conjoin(logic_and_left(range),
                                   bool_implications_conjoin(lower, upper));
}
static Theorem spoke_endpoints(void) {
  const char *deps[] = {"square-spoke-value", "segment-parameter-endpoints",
                        "half-unit-bounds"};
  an_prepare(deps, 3);
  AnnulusScopes scope;
  an_begin(&scope);
  FolFold folds[3];
  FolOperator ops[] = {{require_square_spoke(topology_state), 0, 2},
                       {require_square_spoke_valid(topology_state), 0, 2},
                       {require_spoke_radius(topology_state), 0, 2}};
  fol_operators_begin(folds, 3, ops);
  Symbol g = term(require_square_spoke_valid(topology_state), X, Y),
         p = boolean.P0, r = boolean.P1,
         hom = require_plane_similarity(topology_state),
         rh = term(require_real_mul(topology_state), r, an_half()),
         b = term(require_graph_apply(topology_state),
                  term(require_square_boundary_loop(topology_state),
                       boolean.False, boolean.True),
                  Y);
  Theorem valid = fan_spoke_parts(X, Y, logic_assume(g)),
          ends =
              logic_from_truth(g, topology_truth("segment-parameter-endpoints",
                                                 boolean.False, rh)),
          values[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol t = i ? boolean.True : boolean.False;
    Theorem value =
        topology_implication("square-spoke-value", term(boolean.Pair, X, Y), t,
                             subarc_unit_endpoint(t, g));
    Theorem rad = topology_equal_chain(
        topology_exact_under(
            g, topology_opened(require_spoke_radius(topology_state), r, t)),
        i ? logic_and_right(ends) : logic_and_left(ends));
    rad = topology_equal_chain(
        rad, topology_exact_under(g, i ? real_operation_normalized(
                                             topology_state,
                                             require_real_mul(topology_state),
                                             r, an_half())
                                       : topology_zero_normalized()));
    value = topology_equal_chain(
        value, topology_guarded_argument(
                   hom, topology_guarded_argument(boolean.Pair, rad, p, true),
                   b, false));
    if (!i) {
      value = topology_equal_chain(
          value, topology_exact_under(g, fan_similarity_zero(p, b)));
      value = topology_equal_chain(
          value, complex_fixed(p, logic_and_left(logic_and_left(valid))));
    }
    values[i] = value;
  }
  Theorem result = bool_implications_conjoin(values[0], values[1]);
  fol_operators_end(folds, 3);
  an_end(&scope);
  return result;
}
static Theorem spoke_distance(void) {
  const char *deps[] = {"square-spoke-value",
                        "plane-similarity-radius",
                        "square-boundary-value-radius",
                        "segment-parameter-range",
                        "unit-midpoint",
                        "half-unit-bounds"};
  an_prepare(deps, 6);
  AnnulusScopes sc;
  an_begin(&sc);
  FolFold folds[3];
  FolOperator ops[] = {{require_square_spoke(topology_state), 0, 2},
                       {require_square_spoke_valid(topology_state), 0, 2},
                       {require_spoke_radius(topology_state), 0, 2}};
  fol_operators_begin(folds, 3, ops);
  ThmBody law = an_law("square-spoke-radius");
  Symbol g = law.x, geometry = boolean.P0, u = boolean.P1,
         p = unary(boolean.P0, geometry), r = unary(boolean.P1, geometry),
         radius = term(require_spoke_radius(topology_state), r, Y),
         base = term(require_square_boundary_loop(topology_state),
                     boolean.False, boolean.True),
         b = term(require_graph_apply(topology_state), base, u),
         mul = require_real_mul(topology_state),
         d = require_plane_distance(topology_state);
  Theorem given = logic_assume(g),
          valid = fan_spoke_parts(geometry, u, logic_and_left(given)),
          rp = logic_and_right(logic_and_left(valid)),
          range = fan_spoke_range(r, Y, logic_and_left(rp), logic_and_right(rp),
                                  logic_and_right(given)),
          um = logic_and_left(
              topology_implication("half-unit-bounds", u, u,
                                   logic_and_left(logic_and_right(valid))));
  Theorem norm = topology_implication(
      "square-boundary-value-radius",
      term(boolean.Pair, boolean.False, boolean.True), u,
      bool_implications_conjoin(an_unit_square_valid(g), um));
  Theorem hom = topology_implication("plane-similarity-radius",
                                     term(boolean.Pair, p, radius), b,
                                     logic_and_left(logic_and_right(range)));
  hom = topology_equal_chain(
      hom, topology_guarded_argument(mul, norm, radius, true));
  hom = topology_equal_chain(
      hom, topology_exact_under(g, an_eq("real-mul-one", radius, radius)));
  hom = topology_equal_chain(hom, an_fixed(radius, logic_and_left(range)));
  Theorem value = topology_implication("square-spoke-value", X, Y,
                                       logic_and_right(given)),
          result = topology_equal_chain(
              topology_guarded_argument(d, value, p, false), hom);
  fol_operators_end(folds, 3);
  an_end(&sc);
  return result;
}
