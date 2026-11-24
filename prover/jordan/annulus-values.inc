typedef struct {
  Symbol geometry, ends, center, r, u, s, curve, raw, base;
  Theorem definition;
} Annulus;
static Annulus an_view(Symbol geometry, Symbol ends) {
  Annulus v = {.geometry = geometry,
               .ends = ends,
               .center = unary(boolean.P0, geometry),
               .r = unary(boolean.P1, geometry),
               .u = unary(boolean.P0, ends),
               .s = unary(boolean.P1, ends)};
  v.curve = term(require_annulus_connector(topology_state), geometry, ends);
  v.base = term(require_square_boundary_loop(topology_state), boolean.False,
                boolean.True);
  v.definition = topology_opened(require_annulus_connector(topology_state),
                                 geometry, ends);
  v.raw = topology_application(get_thm(v.definition)->f,
                               require_clamped_curve(topology_state))
              .x;
  return v;
}
static Symbol an_angle(Annulus *v, Symbol t) {
  return term(require_graph_apply(topology_state),
              term(require_segment_parameter(topology_state), v->u, v->s), t);
}
static Theorem an_value(Annulus *v, Symbol t, Theorem unit) {
  Symbol g = get_thm(unit)->x, at = require_graph_apply(topology_state),
         radius = term(require_annulus_radius(topology_state), v->r, t),
         value = term(require_plane_similarity(topology_state),
                      term(boolean.Pair, v->center, radius),
                      term(at, v->base, an_angle(v, t)));
  Theorem result = topology_exact_under(
      g, proof_congruence(at, v->definition, proof_refl(t)));
  result = topology_equal_chain(
      result, topology_implication("clamped-value", v->raw, t, unit));
  ThmBody scaled =
      topology_application(v->raw, require_scaled_curve(topology_state));
  Theorem real = subarc_real(t, unit),
          scaledValue = topology_implication(
              "scaled-curve-value", term(boolean.Pair, scaled.x, scaled.y), t,
              real);
  result = topology_equal_chain(result, scaledValue);
  Symbol parameter =
      term(require_segment_parameter(topology_state), v->u, v->s);
  Theorem composed = topology_implication(
      "compose-value", term(boolean.Pair, v->base, parameter), t, real);
  Symbol rawRadius =
             term(at,
                  term(require_segment_parameter(topology_state),
                       term(require_real_mul(topology_state), v->r, an_half()),
                       v->r),
                  t),
         rawData = term(boolean.Pair, v->center, rawRadius);
  result = topology_equal_chain(
      result,
      topology_guarded_argument(require_plane_similarity(topology_state),
                                composed, rawData, true));
  Theorem radiusData =
      proof_congruence(boolean.Pair, proof_refl(v->center),
                       proof_symm(topology_opened(
                           require_annulus_radius(topology_state), v->r, t)));
  result = topology_equal_chain(
      result, topology_exact_under(
                  g, proof_congruence(
                         require_plane_similarity(topology_state), radiusData,
                         proof_refl(term(at, v->base, an_angle(v, t))))));
  return topology_matched(result, eq_value(term(at, v->curve, t), value));
}
static Theorem an_unit_square_valid(Symbol g) {
  Theorem z =
      complex_truth(topology_state, "cpx-real", boolean.False, boolean.False);
  z = topology_chain(z,
                     proof_diagonal_congruence(require_complex(topology_state),
                                               topology_zero_normalized()));
  z = topology_chain(
      z, proof_symm(complex_equation(topology_state, "cpx-set-membership",
                                     boolean.False, boolean.False)));
  return bool_implications_conjoin(
      logic_from_truth(g, z),
      bool_implications_conjoin(
          subarc_real_constant(boolean.True, g),
          logic_from_truth(g, real_one_positive(topology_state))));
}
typedef struct {
  SubarcScopes base;
  FolFold operators[6];
} AnnulusScopes;
static void an_begin(AnnulusScopes *scope) {
  subarc_begin(&scope->base);
  FolOperator ops[] = {{require_plane_similarity(topology_state), 0, 2},
                       {require_annulus_radius(topology_state), 0, 2},
                       {require_annulus_connector(topology_state), 0, 2},
                       {require_annulus_connector_valid(topology_state), 0, 2},
                       {require_square_boundary_loop(topology_state), 0, 2},
                       {require_real_half_unit_interval(topology_state), 0, 0}};
  fol_operators_begin(scope->operators, 6, ops);
}
static void an_end(AnnulusScopes *scope) {
  fol_operators_end(scope->operators, 6);
  subarc_end(&scope->base);
}
static void an_geometry_prepare(void) {
  const char *deps[] = {"scaled-curve-value",
                        "compose-value",
                        "plane-similarity-radius",
                        "square-boundary-value-radius",
                        "square-boundary-loop",
                        "segment-half-range",
                        "segment-parameter-range",
                        "segment-parameter-value",
                        "clamped-value",
                        "unit-midpoint",
                        "segment-parameter-endpoints",
                        "half-unit-bounds"};
  an_prepare(deps, sizeof(deps) / sizeof(*deps));
  require_complex_theorem(topology_state, complex_challenge("cpx-real"));
  require_complex_theorem(topology_state,
                          complex_challenge("cpx-set-membership"));
}
static ThmBody an_law(const char *name) {
  Symbol c =
      definition_require(topology_state, &jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c, X, Y))->f,
                              boolean.Impl);
}
static Theorem connector_radius(void) {
  an_geometry_prepare();
  AnnulusScopes scope;
  an_begin(&scope);
  ThmBody law = an_law("annulus-connector-radius");
  Symbol g = law.x, at = require_graph_apply(topology_state),
         d = require_plane_distance(topology_state),
         mul = require_real_mul(topology_state), geometry = boolean.P0,
         ends = boolean.P1;
  Annulus v = an_view(geometry, ends);
  Theorem given = logic_assume(g), unit = logic_and_right(given),
          valid = fol_rewrite(
              logic_and_left(given),
              topology_opened(require_annulus_connector_valid(topology_state),
                              geometry, ends)),
          rp = logic_and_right(logic_and_left(valid));
  Theorem anglehalf = topology_implication(
      "segment-half-range", ends, Y,
      bool_implications_conjoin(logic_and_right(valid), unit));
  Symbol angle = an_angle(&v, Y),
         radius = term(require_annulus_radius(topology_state), v.r, Y),
         point = term(at, v.base, angle);
  Theorem angleunit = logic_and_left(
      topology_implication("half-unit-bounds", angle, angle, anglehalf));
  Theorem base = topology_implication(
      "square-boundary-value-radius",
      term(boolean.Pair, boolean.False, boolean.True), angle,
      bool_implications_conjoin(an_unit_square_valid(g), angleunit));
  Theorem rad = an_radius_range(v.r, Y, logic_and_left(rp), logic_and_right(rp),
                                unit),
          nonnegative = topology_strict_to_weak(
              boolean.False, radius, logic_and_left(logic_and_right(rad)));
  Theorem hom = topology_implication("plane-similarity-radius",
                                     term(boolean.Pair, v.center, radius),
                                     point, nonnegative);
  hom = topology_equal_chain(
      hom, topology_guarded_argument(mul, base, radius, true));
  hom = topology_equal_chain(
      hom, topology_exact_under(g, an_eq("real-mul-one", radius, radius)));
  hom = topology_equal_chain(hom, an_fixed(radius, logic_and_left(rad)));
  Theorem result = topology_equal_chain(
      topology_guarded_argument(d, an_value(&v, Y, unit), v.center, false),
      hom);
  an_end(&scope);
  return result;
}
static Theorem connector_endpoints(void) {
  /* Endpoint evaluation does not need square simplicity or metric geometry. */
  const char *deps[] = {"scaled-curve-value", "compose-value", "clamped-value",
                        "segment-parameter-endpoints", "half-unit-bounds"};
  an_prepare(deps, sizeof(deps) / sizeof(*deps));
  AnnulusScopes scope;
  an_begin(&scope);
  ThmBody law = an_law("annulus-connector-endpoints");
  Symbol g = law.x, at = require_graph_apply(topology_state),
         h = require_plane_similarity(topology_state),
         radius = require_annulus_radius(topology_state),
         seg = require_segment_parameter(topology_state);
  Annulus v = an_view(X, Y);
  Theorem valid = fol_rewrite(
              logic_assume(g),
              topology_opened(require_annulus_connector_valid(topology_state),
                              X, Y)),
          ends = logic_from_truth(
              g, topology_truth("segment-parameter-endpoints", v.u, v.s)),
          rends = logic_from_truth(
              g,
              topology_truth(
                  "segment-parameter-endpoints",
                  term(require_real_mul(topology_state), v.r, an_half()), v.r)),
          parts[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol t = i ? boolean.True : boolean.False, angle = i ? v.s : v.u;
    Theorem param = i ? logic_and_right(ends) : logic_and_left(ends),
            half = i ? logic_and_right(logic_and_right(valid))
                     : logic_and_left(logic_and_right(valid));
    param = topology_equal_chain(
        param, an_fixed(angle, logic_and_left(subarc_half_parts(angle, half))));
    Theorem value = an_value(&v, t, subarc_unit_endpoint(t, g));
    Symbol rad = term(radius, v.r, t), data = term(boolean.Pair, v.center, rad);
    Theorem selected = topology_guarded_argument(at, param, v.base, true);
    selected = topology_guarded_argument(h, selected, data, true);
    value = topology_equal_chain(value, selected);
    if (!i) {
      Theorem rr = topology_equal_chain(
          topology_exact_under(g, topology_opened(radius, v.r, t)),
          logic_and_left(rends));
      rr = topology_equal_chain(
          rr, topology_exact_under(
                  g, real_operation_normalized(topology_state,
                                               require_real_mul(topology_state),
                                               v.r, an_half())));
      Theorem pair =
          topology_guarded_argument(boolean.Pair, rr, v.center, true);
      value = topology_equal_chain(
          value,
          topology_guarded_argument(h, pair, term(at, v.base, angle), false));
    }
    if (i) {
      Theorem rr = topology_equal_chain(
          topology_exact_under(g, topology_opened(radius, v.r, t)),
          logic_and_right(rends));
      rr = topology_equal_chain(
          rr, an_fixed(v.r,
                       logic_and_left(logic_and_right(logic_and_left(valid)))));
      Theorem pair =
          topology_guarded_argument(boolean.Pair, rr, v.center, true);
      value = topology_equal_chain(
          value,
          topology_guarded_argument(h, pair, term(at, v.base, angle), false));
      // Only the projections of geometry are used; do not assume pair eta.
      Symbol rebuilt = term(h, term(boolean.Pair, v.center, v.r),
                            term(at, v.base, angle)),
             target = term(h, X, term(at, v.base, angle));
      FolFold unfold;
      fol_unfold_begin(&unfold, h);
      Theorem alias = fol_equal(rebuilt, target);
      fol_fold_end(&unfold);
      value = topology_equal_chain(value, topology_exact_under(g, alias));
    }
    parts[i] = value;
  }
  Theorem result = bool_implications_conjoin(parts[0], parts[1]);
  (void)seg;
  an_end(&scope);
  return result;
}
