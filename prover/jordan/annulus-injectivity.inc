/* Equal connector points first give equal radii, hence equal times. This
 * recipe is shared by single-curve injectivity and full trace disjointness. */
static Theorem an_same_time(Annulus *a, Annulus *b, Symbol t, Symbol u,
                            Theorem validA, Theorem validB, Theorem tm,
                            Theorem um, Theorem equal) {
  Symbol g = get_thm(equal)->x, d = require_plane_distance(topology_state),
         rad = require_annulus_radius(topology_state),
         seg = require_segment_parameter(topology_state), r = a->r,
         rh = term(require_real_mul(topology_state), r, an_half()),
         reals = require_real_set(topology_state);
  Theorem ra = topology_implication("annulus-connector-radius",
                                    term(boolean.Pair, a->geometry, a->ends), t,
                                    bool_implications_conjoin(validA, tm)),
          rb = topology_implication("annulus-connector-radius",
                                    term(boolean.Pair, b->geometry, b->ends), u,
                                    bool_implications_conjoin(validB, um));
  Theorem eq = topology_guarded_argument(d, equal, a->center, false);
  eq =
      topology_equal_chain(logic_eq_symmetry(ra), topology_equal_chain(eq, rb));
  eq = fol_rewrite(eq, proof_congruence(equality_axioms.Eq,
                                        topology_opened(rad, r, t),
                                        topology_opened(rad, r, u)));
  Theorem v = fol_rewrite(
              validA,
              topology_opened(require_annulus_connector_valid(topology_state),
                              a->geometry, a->ends)),
          rp = logic_and_right(logic_and_left(v)),
          range =
              an_radius_interval(r, logic_and_left(rp), logic_and_right(rp));
  Theorem inject = topology_implication("segment-parameter-injective", rh, r,
                                        logic_and_right(range));
  Theorem tr = fol_rewrite_reverse(subarc_real(t, tm),
                                   an_eq("real-set-membership", t, t)),
          ur = fol_rewrite_reverse(subarc_real(u, um),
                                   an_eq("real-set-membership", u, u));
  (void)g;
  return subarc_inject(term(seg, rh, r), reals, t, u, inject, tr, ur, eq);
}
static Theorem connector_injective(void) {
  const char *deps[] = {"annulus-connector-radius",
                        "segment-parameter-injective"};
  an_prepare(deps, 2);
  AnnulusScopes scope;
  an_begin(&scope);
  ThmBody law = an_law("annulus-connector-injective");
  Symbol g = law.x, unit = require_real_unit_interval(topology_state);
  Annulus v = an_view(X, Y);
  Theorem def = topology_opened(require_graph_injective_on(topology_state),
                                v.curve, unit);
  Symbol all = get_thm(def)->f, w = fol_witness(all, false),
         t = unary(boolean.P0, w), u = unary(boolean.P1, w);
  ThmBody at = topology_application(
              get_thm(fol_evaluate(w, fol_body(all, false)))->f, boolean.Impl),
          arrow = topology_application(at.y, boolean.Impl);
  Symbol h = term(boolean.And, term(boolean.And, g, at.x), arrow.x);
  Theorem members = logic_and_right(logic_and_left(logic_assume(h))),
          valid = logic_extract(h, g),
          eq = an_same_time(&v, &v, t, u, valid, valid, logic_and_left(members),
                            logic_and_right(members),
                            logic_and_right(logic_assume(h)));
  Theorem result = fol_rewrite_reverse(
      fol_all_intro(all, logic_curry(logic_curry(eq))), def);
  an_end(&scope);
  return result;
}
