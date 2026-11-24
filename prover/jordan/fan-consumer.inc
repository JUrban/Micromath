static Theorem fan_arm_geometry(void) {
  const char *deps[] = {"square-spoke-trace-ray", "annulus-trace-radial",
                        "open-square-metric",     "spoke-connector-contact",
                        "continuous-curve-image", "continuous-curve-compact",
                        "curve-endpoints"};
  an_prepare(deps, 7);
  FanScopes sc;
  fan_begin(&sc);
  ThmBody law = an_law("square-fan-arm-geometry");
  Symbol g = law.x, p = boolean.P0, r = boolean.P1, u = unary(boolean.P0, Y),
         prefix = term(require_square_spoke(topology_state), X, u),
         connector = term(require_annulus_connector(topology_state), X, Y),
         im = require_curve_image(topology_state), ps = unary(im, prefix),
         cs = unary(im, connector),
         q = term(require_graph_apply(topology_state), prefix, boolean.True),
         open = term(require_open_square(topology_state), p, r),
         closed = term(require_closed_square(topology_state), p, r),
         le = require_real_le(topology_state),
         rh = term(require_real_mul(topology_state), r, an_half());
  Theorem parts = fol_rewrite(
              logic_assume(g),
              topology_opened(require_square_fan_arm(topology_state), X, Y)),
          valid = logic_and_left(parts),
          rest = logic_and_right(logic_and_right(parts)),
          arc = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem join = logic_and_left(rest),
          local = logic_and_left(logic_and_right(rest)),
          sv = fan_spoke_valid_from(X, Y, valid),
          geom = logic_and_left(fol_rewrite(
              valid,
              topology_opened(require_annulus_connector_valid(topology_state),
                              X, Y))),
          rp = logic_and_right(geom),
          half = an_radius_interval(r, logic_and_left(rp), logic_and_right(rp));
  Symbol z = set_subset_witness(ps, open),
         h = term(boolean.And, g, set_in(z, ps));
  Theorem ray = topology_implication(
              "square-spoke-trace-ray", term(boolean.Pair, X, u), z,
              bool_implications_conjoin(logic_weaken(h, sv),
                                        logic_and_right(logic_assume(h)))),
          upper = logic_and_right(logic_and_left(logic_and_right(ray))),
          strict = topology_weak_strict(
              term(require_plane_distance(topology_state), z, p), rh, r, upper,
              logic_weaken(h, logic_and_right(half))),
          inside = fol_rewrite_reverse(
              bool_implications_conjoin(logic_and_left(ray), strict),
              topology_exact_truth(topology_truth("open-square-metric", X, z))),
          subp = set_subset_intro(ps, open, logic_curry(inside));
  z = set_subset_witness(cs, closed);
  h = term(boolean.And, g, set_in(z, cs));
  Theorem member =
      fan_trace_include(z, X, Y, logic_and_right(logic_assume(h)), true);
  inside = logic_and_left(fol_apply_bounded(
      fol_all_eliminate(logic_weaken(h, local), z), member, NULL));
  Theorem subc = set_subset_intro(cs, closed, logic_curry(inside));
  h = term(boolean.And, g, set_in(p, cs));
  Theorem radial = topology_implication(
              "annulus-trace-radial", term(boolean.Pair, X, Y), p,
              bool_implications_conjoin(logic_weaken(h, valid),
                                        logic_and_right(logic_assume(h)))),
          low = logic_and_left(logic_and_right(logic_and_left(radial)));
  low = fol_rewrite(
      low, proof_congruence(le, proof_refl(rh), topology_distance_self(p)));
  Theorem positive =
              fol_rewrite(logic_weaken(h, logic_and_left(half)),
                          topology_opened(require_real_less(topology_state),
                                          boolean.False, rh)),
          absent = topology_negate_after_contradiction(
              logic_contradiction(low, positive, boolean.False));
  Theorem cont = logic_and_left(fol_rewrite(
              arc, topology_opened(require_plane_arc(topology_state), connector,
                                   connector))),
          compact = topology_implication("continuous-curve-compact", connector,
                                         connector, cont),
          connected = topology_implication("continuous-curve-image", connector,
                                           connector, cont),
          pm = logic_and_right(logic_from_truth(
              g, topology_truth("curve-endpoints", prefix, prefix))),
          cm = logic_and_left(logic_from_truth(
              g, topology_truth("curve-endpoints", connector, connector)));
  cm = fol_eq_rewrite_bounded(
      cm, topology_guarded_argument(sets.In, join, cs, false), NULL);
  Symbol meet = term(require_intersection(topology_state), ps, cs),
         single = set_singleton(q);
  z = set_subset_witness(meet, single);
  h = term(boolean.And, g, set_in(z, meet));
  Theorem both = fol_rewrite(logic_and_right(logic_assume(h)),
                             set_intersection_membership(z, ps, cs)),
          contact = topology_implication(
              "spoke-connector-contact",
              term(boolean.Pair, X, term(boolean.Pair, u, Y)), z,
              bool_implications_conjoin(
                  bool_implications_conjoin(logic_weaken(h, sv),
                                            logic_weaken(h, valid)),
                  both));
  contact =
      topology_equal_chain(logic_and_right(contact), logic_weaken(h, join));
  Theorem sub = set_subset_intro(meet, single,
                                 logic_curry(fol_rewrite_reverse(
                                     contact, set_singleton_membership(z, q))));
  Theorem result = bool_implications_conjoin(
      subp,
      bool_implications_conjoin(
          subc, bool_implications_conjoin(
                    absent, bool_implications_conjoin(
                                bool_implications_conjoin(compact, connected),
                                bool_implications_conjoin(
                                    bool_implications_conjoin(pm, cm), sub)))));
  fan_end(&sc);
  return result;
}
