/* Endpoint equality would contradict injectivity of the radius segment. */
static Theorem connector_interior(void) {
  const char *deps[] = {"annulus-connector-radius",
                        "segment-parameter-injective",
                        "segment-parameter-endpoints"};
  an_prepare(deps, 3);
  AnnulusScopes scope;
  an_begin(&scope);
  ThmBody law = an_law("annulus-connector-interior");
  Symbol g = law.x, t = Y, rad = require_annulus_radius(topology_state),
         mul = require_real_mul(topology_state),
         seg = require_segment_parameter(topology_state),
         lt = require_real_less(topology_state),
         reals = require_real_set(topology_state);
  Annulus v = an_view(boolean.P0, boolean.P1);
  Symbol rh = term(mul, v.r, an_half()), r = term(rad, v.r, t),
         f = term(seg, rh, v.r);
  Theorem given = logic_assume(g), valid = logic_and_left(given),
          unit = logic_and_left(logic_and_right(given)),
          strict = logic_and_right(logic_and_right(given)),
          parts = fol_rewrite(
              valid,
              topology_opened(require_annulus_connector_valid(topology_state),
                              v.geometry, v.ends)),
          rp = logic_and_right(logic_and_left(parts)), rr = logic_and_left(rp),
          pos = logic_and_right(rp),
          range = an_radius_range(v.r, t, rr, pos, unit),
          increasing = an_radius_interval(v.r, rr, pos);
  Theorem inj = topology_implication("segment-parameter-injective", rh, v.r,
                                     logic_and_right(increasing)),
          ends = logic_from_truth(
              g, topology_truth("segment-parameter-endpoints", rh, v.r)),
          bounds = logic_and_right(logic_and_right(range)), answer[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol e = i ? boolean.True : boolean.False, value = i ? v.r : rh,
           left = i ? r : rh, right = i ? v.r : r,
           bad = term(boolean.And, g, eq_value(left, right));
    Theorem eq = logic_and_right(logic_assume(bad));
    if (!i)
      eq = logic_eq_symmetry(eq);
    Theorem endpoint = i ? logic_and_right(ends) : logic_and_left(ends);
    endpoint = topology_equal_chain(
        endpoint,
        i ? an_fixed(value, rr)
          : topology_exact_under(g, real_operation_normalized(
                                        topology_state, mul, v.r, an_half())));
    eq = topology_equal_chain(
        topology_exact_under(bad, proof_symm(topology_opened(rad, v.r, t))),
        eq);
    eq = topology_equal_chain(eq,
                              logic_eq_symmetry(logic_weaken(bad, endpoint)));
    Theorem tr = fol_rewrite_reverse(logic_weaken(bad, subarc_real(t, unit)),
                                     an_eq("real-set-membership", t, t)),
            er = fol_rewrite_reverse(subarc_real_constant(e, bad),
                                     an_eq("real-set-membership", e, e));
    Theorem time =
        subarc_inject(f, reals, t, e, logic_weaken(bad, inj), tr, er, eq);
    Theorem order =
        logic_weaken(bad, i ? logic_and_right(strict) : logic_and_left(strict));
    order = fol_eq_rewrite_bounded(
        order, topology_guarded_argument(lt, time, e, !i), NULL);
    order = fol_rewrite(order, topology_opened(lt, e, e));
    Theorem contradiction = logic_contradiction(
                logic_from_truth(bad, le_reflexive(e)), order, boolean.False),
            ne = topology_negate_after_contradiction(contradiction);
    Symbol back = term(boolean.And, g,
                       term(require_real_le(topology_state), right, left));
    Theorem weak = i ? logic_and_right(bounds) : logic_and_left(bounds);
    Theorem equality = fol_rewrite(
        bool_implications_conjoin(logic_weaken(back, weak),
                                  logic_and_right(logic_assume(back))),
        an_eq("real-le-antisymmetric", left, right));
    Theorem fixedRadius = an_fixed(r, logic_and_left(range)),
            fixedEnd = i ? an_fixed(v.r, rr)
                         : topology_exact_under(
                               g, real_operation_normalized(topology_state, mul,
                                                            v.r, an_half()));
    equality = topology_equal_chain(
        logic_eq_symmetry(logic_weaken(back, i ? fixedRadius : fixedEnd)),
        equality);
    equality = topology_equal_chain(
        equality, logic_weaken(back, i ? fixedEnd : fixedRadius));
    Theorem notBack = topology_negate_after_contradiction(
        logic_contradiction(equality, logic_weaken(back, ne), boolean.False));
    answer[i] = fol_rewrite_reverse(notBack, topology_opened(lt, left, right));
  }
  Theorem distance = topology_implication(
      "annulus-connector-radius", term(boolean.Pair, v.geometry, v.ends), t,
      bool_implications_conjoin(valid, unit));
  answer[0] = fol_eq_rewrite_bounded(
      answer[0],
      topology_guarded_argument(lt, logic_eq_symmetry(distance), rh, true),
      NULL);
  answer[1] = fol_eq_rewrite_bounded(
      answer[1],
      topology_guarded_argument(lt, logic_eq_symmetry(distance), v.r, false),
      NULL);
  Theorem result = bool_implications_conjoin(answer[0], answer[1]);
  an_end(&scope);
  return result;
}
