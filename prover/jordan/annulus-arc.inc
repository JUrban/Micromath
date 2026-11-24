static Theorem unit_square_global_radius(void) {
  const char *deps[] = {"reparam-value", "clamped-value", "clamp-range",
                        "square-boundary-value-radius"};
  an_prepare(deps, 4);
  AnnulusScopes scope;
  an_begin(&scope);
  Symbol loop = require_square_boundary_loop(topology_state),
         base = term(loop, boolean.False, boolean.True),
         at = require_graph_apply(topology_state),
         clamp = require_unit_clamp(topology_state), v = unary(clamp, X),
         g = unary(require_real(topology_state), X),
         d = require_plane_distance(topology_state);
  Theorem def = topology_opened(loop, boolean.False, boolean.True);
  ThmBody rectangle = topology_application(
      get_thm(def)->f, require_rectangle_boundary_loop(topology_state));
  def = topology_chain(
      def, topology_opened(require_rectangle_boundary_loop(topology_state),
                           rectangle.x, rectangle.y));
  Symbol raw = topology_application(get_thm(def)->f,
                                    require_clamped_curve(topology_state))
                   .x;
  Theorem clamped =
      topology_opened(require_clamped_curve(topology_state), raw, raw);
  ThmBody parameter = topology_application(
      get_thm(clamped)->f, require_reparam_curve(topology_state));
  Theorem first = topology_exact_under(
      g, proof_congruence(at, topology_chain(def, clamped), proof_refl(X)));
  first = topology_equal_chain(
      first, topology_implication("reparam-value", term(boolean.Pair, raw, X),
                                  parameter.y, logic_assume(g)));
  first =
      topology_matched(first, eq_value(term(at, base, X), term(at, raw, v)));
  Theorem member = logic_from_truth(g, topology_truth("clamp-range", X, Y)),
          second = topology_implication("clamped-value", raw, v, member);
  second = fol_rewrite(
      second,
      proof_congruence(equality_axioms.Eq,
                       proof_congruence(at, proof_symm(def), proof_refl(v)),
                       proof_refl(term(at, raw, v))));
  Theorem values = topology_equal_chain(first, logic_eq_symmetry(second)),
          radius = topology_implication(
              "square-boundary-value-radius",
              term(boolean.Pair, boolean.False, boolean.True), v,
              bool_implications_conjoin(an_unit_square_valid(g), member));
  Theorem result = topology_equal_chain(
      topology_guarded_argument(d, values, boolean.False, false), radius);
  an_end(&scope);
  return result;
}
static Theorem connector_arc(void) {
  const char *deps[] = {
      "annulus-connector-injective", "continuous-scaled-unit-curve",
      "unit-square-global-radius",   "segment-parameter-continuous",
      "continuous-compose",          "compose-value",
      "continuous-clamped",          "square-boundary-loop"};
  an_prepare(deps, 8);
  AnnulusScopes scope;
  an_begin(&scope);
  FolFold sc;
  fol_fold_begin(&sc, require_scaled_curve(topology_state));
  ThmBody law = an_law("annulus-connector-arc");
  Symbol g = law.x,
         continuous = require_real_complex_continuous(topology_state),
         rr = require_real_continuous(topology_state),
         at = require_graph_apply(topology_state),
         real = require_real(topology_state),
         le = require_real_le(topology_state),
         distance = require_plane_distance(topology_state);
  Annulus v = an_view(X, Y);
  ThmBody raw =
              topology_application(v.raw, require_scaled_curve(topology_state)),
          data = topology_application(raw.x, boolean.Pair),
          q = topology_application(raw.y,
                                   require_compose_curve(topology_state)),
          r = topology_application(data.y,
                                   require_segment_parameter(topology_state)),
          uv = topology_application(q.y,
                                    require_segment_parameter(topology_state));
  Theorem radius = logic_from_truth(
              g, topology_truth("segment-parameter-continuous", r.x, r.y)),
          parameter = logic_from_truth(
              g, topology_truth("segment-parameter-continuous", uv.x, uv.y));
  Theorem loop = topology_implication("square-boundary-loop", boolean.False,
                                      boolean.True, an_unit_square_valid(g));
  Theorem base = logic_and_left(
      fol_rewrite(logic_and_left(loop),
                  topology_opened(require_simple_closed_curve(topology_state),
                                  v.base, v.base)));
  Theorem composed =
      topology_implication("continuous-compose", q.x, q.y,
                           bool_implications_conjoin(base, parameter));
  Theorem target = topology_truth("continuous-scaled-unit-curve", raw.x, raw.y);
  ThmBody arrow = topology_application(get_thm(target)->f, boolean.Impl);
  Symbol all = topology_application(arrow.x, boolean.And).y,
         t = fol_witness(all, false), h = term(boolean.And, g, unary(real, t));
  Theorem rrparts = fol_rewrite(logic_weaken(h, parameter),
                                topology_opened(rr, q.y, q.y)),
          pt = fol_apply_bounded(fol_all_eliminate(logic_and_right(rrparts), t),
                                 logic_and_right(logic_assume(h)), NULL);
  Symbol angle = term(at, q.y, t);
  Theorem norm =
      topology_implication("unit-square-global-radius", angle, angle, pt);
  Theorem bound = fol_eq_rewrite_bounded(
      logic_from_truth(h, le_reflexive(boolean.True)),
      topology_guarded_argument(le, logic_eq_symmetry(norm), boolean.True,
                                false),
      NULL);
  Theorem value =
      topology_implication("compose-value", term(boolean.Pair, q.x, q.y), t,
                           logic_and_right(logic_assume(h)));
  Theorem dist =
      topology_guarded_argument(distance, value, boolean.False, false);
  bound = fol_eq_rewrite_bounded(
      bound,
      topology_guarded_argument(le, logic_eq_symmetry(dist), boolean.True,
                                false),
      NULL);
  Theorem allBound = fol_all_intro(all, logic_curry(bound)),
          rawContinuous = fol_apply_bounded(
              logic_from_truth(g, target),
              bool_implications_conjoin(
                  bool_implications_conjoin(radius, composed), allBound),
              NULL);
  /* Saved substitution recipes may expose the function-graph definition of
   * the scale combinator. Align that one constructor at the clamp boundary. */
  FolFold scaleBody;
  fol_unfold_begin(&scaleBody, require_scaled_curve(topology_state));
  Theorem cont =
      topology_implication("continuous-clamped", v.raw, v.raw, rawContinuous);
  cont = topology_matched(cont, unary(continuous, unary(require_clamped_curve(topology_state), v.raw)));
  fol_fold_end(&scaleBody);
  cont = fol_rewrite(
      cont, proof_diagonal_congruence(continuous, proof_symm(v.definition)));
  Theorem inject = topology_implication("annulus-connector-injective", X, Y,
                                        logic_assume(g)),
          result = fol_rewrite_reverse(
              bool_implications_conjoin(cont, inject),
              topology_opened(require_plane_arc(topology_state), v.curve,
                              v.curve));
  fol_fold_end(&sc);
  an_end(&scope);
  return result;
}
