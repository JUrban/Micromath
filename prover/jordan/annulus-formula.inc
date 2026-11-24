static Theorem radius_formula(void) {
  const char *deps[] = {"unit-midpoint", "segment-parameter-value"};
  an_prepare(deps, 2);
  const char *laws[] = {"real-distributive", "real-mul-assoc",
                        "real-add-assoc",    "real-add-comm",
                        "real-add-inverse",  "real-add-zero"};
  for (unsigned i = 0; i < 6; ++i)
    require_real_theorem(topology_state, real_challenge(laws[i]));
  AnnulusScopes scope;
  an_begin(&scope);
  Symbol mul = require_real_mul(topology_state),
         add = require_real_add(topology_state),
         sub = require_real_sub(topology_state),
         inv = require_real_inv(topology_state),
         to = require_to_real(topology_state), h = an_half(),
         two = term(add, boolean.True, boolean.True), r = unary(to, X),
         t = unary(to, Y), rh = term(mul, r, h),
         g = term(boolean.And, unary(require_real(topology_state), X),
                  unary(require_real(topology_state), Y));
  Symbol atoms[] = {r, t, h, boolean.True};
  Theorem norm[] = {an_eq("real-normalize-idempotent", X, X),
                    an_eq("real-normalize-idempotent", Y, Y),
                    real_operation_normalized(topology_state, inv, two, two),
                    real_one_normalized(topology_state)};
  Theorem mid =
      logic_from_truth(boolean.True, topology_truth("unit-midpoint", X, Y));
  Theorem doubled = topology_exact_truth(
      logic_close(logic_and_right(logic_and_right(logic_and_right(mid)))));
  doubled =
      topology_chain(real_polynomial_equal(topology_state, term(add, h, h),
                                           term(mul, two, h), 4, atoms, norm),
                     doubled);
  Theorem sum =
      real_polynomial_equal(topology_state, term(add, rh, rh),
                            term(mul, r, term(add, h, h)), 4, atoms, norm);
  sum = topology_chain(sum, proof_congruence(mul, proof_refl(r), doubled));
  sum = topology_chain(sum, an_eq("real-mul-one", r, r));
  sum = topology_chain(sum, norm[0]);
  Theorem slope = proof_congruence(sub, proof_symm(sum), proof_refl(rh));
  slope = topology_chain(slope, real_polynomial_equal(topology_state,
                                                      get_thm(slope)->f, rh, 4,
                                                      atoms, norm));
  Theorem algebra = proof_congruence(
      add, proof_congruence(mul, slope, proof_refl(t)), proof_refl(rh));
  Symbol formula = term(mul, term(mul, r, term(add, boolean.True, t)), h);
  algebra = topology_chain(
      algebra, real_polynomial_equal(topology_state, get_thm(algebra)->f,
                                     formula, 4, atoms, norm));
  Theorem xr = an_fixed(X, logic_and_left(logic_assume(g))),
          yt = an_fixed(Y, logic_and_right(logic_assume(g)));
  /* Transport two normalized atoms once, then reuse a kernel algebra equality.
   */
  Theorem nrh = topology_guarded_argument(mul, xr, h, false),
          ns = topology_equal_chain(
              topology_guarded_argument(sub, xr, rh, false),
              topology_guarded_argument(sub, nrh, X, true));
  Theorem normalized = topology_equal_chain(
      topology_guarded_argument(mul, ns, t, false),
      topology_guarded_argument(mul, yt, term(sub, X, term(mul, X, h)), true));
  normalized = topology_equal_chain(
      topology_guarded_argument(add, normalized, rh, false),
      topology_guarded_argument(
          add, nrh, term(mul, term(sub, X, term(mul, X, h)), Y), true));
  Theorem right = topology_guarded_argument(add, yt, boolean.True, true);
  right = topology_equal_chain(
      topology_guarded_argument(mul, xr, term(add, boolean.True, t), false),
      topology_guarded_argument(mul, right, X, true));
  right = topology_guarded_argument(mul, right, h, false);
  Theorem value = topology_implication("segment-parameter-value",
                                       term(boolean.Pair, term(mul, X, h), X),
                                       Y, logic_and_right(logic_assume(g)));
  value = topology_equal_chain(
      topology_exact_under(
          g, topology_opened(require_annulus_radius(topology_state), X, Y)),
      value);
  value = topology_equal_chain(value, logic_eq_symmetry(normalized));
  value = topology_equal_chain(value, topology_exact_under(g, algebra));
  value = topology_equal_chain(value, right);
  an_end(&scope);
  return value;
}
