static Theorem annulus_trace_radial(void) {
  const char *deps[] = {"annulus-connector-radius",
                        "segment-parameter-injective",
                        "segment-parameter-endpoints"};
  an_prepare(deps, 3);
  an_geometry_prepare();
  AnnulusScopes scope;
  an_begin(&scope);
  ThmBody law = an_law("annulus-trace-radial");
  Symbol g = law.x, z = Y, at = require_graph_apply(topology_state),
         d = require_plane_distance(topology_state),
         rad = require_annulus_radius(topology_state),
         le = require_real_le(topology_state),
         mul = require_real_mul(topology_state),
         seg = require_segment_parameter(topology_state),
         reals = require_real_set(topology_state);
  Annulus v = an_view(boolean.P0, boolean.P1);
  Symbol rh = term(mul, v.r, an_half()), distance = term(d, z, v.center);
  Theorem given = logic_assume(g), valid = logic_and_left(given),
          parts = fol_rewrite(
              valid,
              topology_opened(require_annulus_connector_valid(topology_state),
                              v.geometry, v.ends)),
          rp = logic_and_right(logic_and_left(parts)), rr = logic_and_left(rp),
          positive = logic_and_right(rp);
  Theorem ex = an_trace_witness(z, v.curve, logic_and_right(given));
  Symbol t = fol_witness(get_thm(ex)->y, true);
  Theorem witness = fol_exists_eliminate(ex), unit = logic_and_left(witness),
          point = logic_and_right(witness);
  Theorem value = topology_equal_chain(point, an_value(&v, t, unit));
  ThmBody hv = topology_application(
      topology_application(get_thm(value)->y, equality_axioms.Eq).y,
      require_plane_similarity(topology_state));
  Theorem typed =
      fan_pair_output(require_plane_similarity(topology_state), hv.x, hv.y, g);
  typed = fol_eq_rewrite_bounded(
      typed,
      topology_guarded_argument(sets.In, logic_eq_symmetry(value),
                                require_complex_set(topology_state), false),
      NULL);
  Theorem radius = topology_implication(
      "annulus-connector-radius", term(boolean.Pair, v.geometry, v.ends), t,
      bool_implications_conjoin(valid, unit));
  radius = topology_equal_chain(
      topology_guarded_argument(d, point, v.center, false), radius);
  Symbol rt = term(rad, v.r, t);
  Theorem range = an_radius_range(v.r, t, rr, positive, unit),
          bounds = logic_and_right(logic_and_right(range));
  Theorem lower = fol_eq_rewrite_bounded(
              logic_and_left(bounds),
              topology_guarded_argument(le, logic_eq_symmetry(radius), rh,
                                        true),
              NULL),
          upper = fol_eq_rewrite_bounded(
              logic_and_right(bounds),
              topology_guarded_argument(le, logic_eq_symmetry(radius), v.r,
                                        false),
              NULL);
  Theorem interval = an_radius_interval(v.r, rr, positive),
          inject = topology_implication("segment-parameter-injective", rh, v.r,
                                        logic_and_right(interval)),
          endpoints = logic_from_truth(
              g, topology_truth("segment-parameter-endpoints", rh, v.r)),
          hits[2];
  Symbol f = term(seg, rh, v.r);
  for (unsigned i = 0; i < 2; ++i) {
    Symbol endpoint = i ? boolean.True : boolean.False, rend = i ? v.r : rh,
           bad = term(boolean.And, g, eq_value(distance, rend));
    Theorem eq = topology_equal_chain(
                logic_eq_symmetry(logic_weaken(bad, radius)),
                logic_and_right(logic_assume(bad))),
            end = i ? logic_and_right(endpoints) : logic_and_left(endpoints);
    end = topology_equal_chain(
        end,
        i ? an_fixed(v.r, rr)
          : topology_exact_under(g, real_operation_normalized(
                                        topology_state, mul, v.r, an_half())));
    eq = topology_equal_chain(
        topology_exact_under(bad, proof_symm(topology_opened(rad, v.r, t))),
        eq);
    eq = topology_equal_chain(eq, logic_eq_symmetry(logic_weaken(bad, end)));
    Theorem tm = fol_rewrite_reverse(logic_weaken(bad, subarc_real(t, unit)),
                                     an_eq("real-set-membership", t, t)),
            em = fol_rewrite_reverse(
                subarc_real_constant(endpoint, bad),
                an_eq("real-set-membership", endpoint, endpoint));
    Theorem time = subarc_inject(f, reals, t, endpoint,
                                 logic_weaken(bad, inject), tm, em, eq);
    hits[i] = logic_curry(topology_equal_chain(
        logic_weaken(bad, point),
        topology_guarded_argument(at, time, v.curve, true)));
  }
  Theorem result = bool_implications_conjoin(
      bool_implications_conjoin(typed, bool_implications_conjoin(lower, upper)),
      bool_implications_conjoin(hits[0], hits[1]));
  (void)rt;
  an_end(&scope);
  return result;
}
