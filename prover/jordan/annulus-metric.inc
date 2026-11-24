static Theorem an_mul_first_normalized(Symbol a, Symbol b) {
  Symbol mul = require_real_mul(topology_state),
         to = require_to_real(topology_state);
  Theorem t =
      proof_symm(real_mul_inputs_normalized(topology_state, unary(to, a), b));
  t = topology_chain(
      t, proof_congruence(mul, an_eq("real-normalize-idempotent", a, a),
                          proof_refl(unary(to, b))));
  return topology_chain(t, real_mul_inputs_normalized(topology_state, a, b));
}
static Theorem an_similarity_coordinate(Symbol data, Symbol z, bool imaginary) {
  Symbol h = require_plane_similarity(topology_state),
         project = imaginary ? require_complex_imag_part(topology_state)
                             : require_complex_real_part(topology_state),
         add = require_real_add(topology_state);
  Theorem body = topology_opened(h, data, z);
  ThmBody pair = topology_application(get_thm(body)->f,
                                      require_complex_pair(topology_state));
  Theorem t = topology_chain(
      proof_diagonal_congruence(project, body),
      complex_equation(topology_state,
                       imaginary ? "cpx-pair-imag" : "cpx-pair-real", pair.x,
                       pair.y));
  ThmBody sum = topology_application(imaginary ? pair.y : pair.x, add);
  return topology_chain(
      t, real_operation_normalized(topology_state, add, sum.x, sum.y));
}
static Theorem an_scaled_difference(Symbol data, Symbol z, Symbol w,
                                    bool imaginary) {
  Symbol p = unary(boolean.P0, data), r = unary(boolean.P1, data);
  Symbol projection = imaginary ? require_complex_imag_part(topology_state)
                                : require_complex_real_part(topology_state),
         sub = require_real_sub(topology_state),
         add = require_real_add(topology_state),
         mul = require_real_mul(topology_state),
         to = require_to_real(topology_state);
  Symbol pc = unary(projection, p), zc = unary(projection, z),
         wc = unary(projection, w), nr = unary(to, r),
         atoms[] = {pc, zc, wc, nr};
  Theorem norms[] = {
      complex_coordinate_normalized(topology_state, imaginary, p),
      complex_coordinate_normalized(topology_state, imaginary, z),
      complex_coordinate_normalized(topology_state, imaginary, w),
      an_eq("real-normalize-idempotent", r, r)};
  Theorem t =
      proof_congruence(sub, an_similarity_coordinate(data, z, imaginary),
                       an_similarity_coordinate(data, w, imaginary));
  Theorem normalized = proof_congruence(
      sub,
      proof_congruence(add, proof_refl(pc),
                       proof_symm(an_mul_first_normalized(r, zc))),
      proof_congruence(add, proof_refl(pc),
                       proof_symm(an_mul_first_normalized(r, wc))));
  t = topology_chain(t, normalized);
  Symbol delta = term(sub, zc, wc);
  t = topology_chain(t, real_polynomial_equal(topology_state, get_thm(t)->f,
                                              term(mul, nr, delta), 4, atoms,
                                              norms));
  return topology_chain(t, an_mul_first_normalized(r, delta));
}
static Theorem similarity_distance(void) {
  const char *deps[] = {"absolute-nonnegative-scale",
                        "maximum-nonnegative-scale"};
  an_prepare(deps, 2);
  const char *arithmetic[] = {"real-distributive", "real-mul-assoc",
                              "real-add-assoc",    "real-add-comm",
                              "real-add-inverse",  "real-add-zero"};
  for (unsigned i = 0; i < 6; ++i)
    require_real_theorem(topology_state, real_challenge(arithmetic[i]));
  SubarcScopes scope;
  subarc_begin(&scope);
  FolFold hfold;
  fol_fold_begin(&hfold, require_plane_similarity(topology_state));
  Symbol r = boolean.P1, z = unary(boolean.P0, Y), w = unary(boolean.P1, Y),
         h = require_plane_similarity(topology_state), sz = term(h, X, z),
         sw = term(h, X, w),
         g = term(require_real_le(topology_state), boolean.False, r),
         max = require_real_max(topology_state),
         abs = require_real_abs(topology_state),
         mul = require_real_mul(topology_state),
         sub = require_real_sub(topology_state);
  Theorem axes[2];
  Symbol magnitude[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol proj = i ? require_complex_imag_part(topology_state)
                    : require_complex_real_part(topology_state),
           delta = term(sub, unary(proj, z), unary(proj, w));
    magnitude[i] = unary(abs, delta);
    Theorem a = an_scaled_difference(X, z, w, i);
    a = topology_chain(a, an_eq("real-mul-comm", r, delta));
    axes[i] = topology_equal_chain(
        topology_exact_under(g, proof_diagonal_congruence(abs, a)),
        topology_implication("absolute-nonnegative-scale", delta, r,
                             logic_assume(g)));
  }
  Theorem form = topology_distance_coordinates(sz, sw);
  ThmBody old = topology_application(get_thm(form)->f, max);
  Theorem both = topology_guarded_argument(max, axes[0], old.y, false);
  both = topology_equal_chain(
      both, topology_guarded_argument(max, axes[1], term(mul, magnitude[0], r),
                                      true));
  Theorem result = topology_equal_chain(topology_exact_under(g, form), both);
  result = topology_equal_chain(
      result,
      topology_implication("maximum-nonnegative-scale",
                           term(boolean.Pair, magnitude[0], magnitude[1]), r,
                           logic_assume(g)));
  Theorem finish = proof_congruence(
      mul, proof_symm(topology_distance_coordinates(z, w)), proof_refl(r));
  finish = topology_chain(
      finish, an_eq("real-mul-comm",
                    term(require_plane_distance(topology_state), z, w), r));
  result = topology_equal_chain(result, topology_exact_under(g, finish));
  fol_fold_end(&hfold);
  subarc_end(&scope);
  return result;
}
static Theorem an_origin_coordinate(bool imaginary) {
  Symbol projection = imaginary ? require_complex_imag_part(topology_state)
                                : require_complex_real_part(topology_state);
  Theorem t = proof_diagonal_congruence(projection,
                                        proof_symm(topology_zero_normalized()));
  t = topology_chain(t, complex_equation(topology_state,
                                         imaginary ? "cpx-real-imag-zero"
                                                   : "cpx-real-projection",
                                         boolean.False, boolean.False));
  return imaginary ? t : topology_chain(t, topology_zero_normalized());
}
static Theorem similarity_radius(void) {
  const char *deps[] = {"plane-similarity-distance"};
  an_prepare(deps, 1);
  require_complex_theorem(topology_state,
                          complex_challenge("cpx-real-imag-zero"));
  require_complex_theorem(topology_state,
                          complex_challenge("cpx-real-projection"));
  SubarcScopes scope;
  subarc_begin(&scope);
  FolFold hf;
  fol_fold_begin(&hf, require_plane_similarity(topology_state));
  Symbol p = boolean.P0, r = boolean.P1,
         h = require_plane_similarity(topology_state),
         d = require_plane_distance(topology_state),
         g = term(require_real_le(topology_state), boolean.False, r),
         sz = term(h, X, Y), s0 = term(h, X, boolean.False),
         pair = require_complex_pair(topology_state),
         add = require_real_add(topology_state),
         mul = require_real_mul(topology_state),
         to = require_to_cpx(topology_state);
  Theorem axes[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol proj = i ? require_complex_imag_part(topology_state)
                    : require_complex_real_part(topology_state),
           pc = unary(proj, p);
    axes[i] = topology_chain(
        an_similarity_coordinate(X, boolean.False, i),
        proof_congruence(
            add, proof_refl(pc),
            proof_congruence(mul, proof_refl(r), an_origin_coordinate(i))));
    axes[i] =
        topology_chain(axes[i], proof_congruence(add, proof_refl(pc),
                                                 an_eq("real-mul-zero", r, r)));
    axes[i] = topology_chain(axes[i], an_eq("real-add-zero", pc, pc));
    axes[i] = topology_chain(
        axes[i], complex_coordinate_normalized(topology_state, i, p));
  }
  Theorem reconstructed =
      topology_chain(proof_symm(complex_equation(topology_state,
                                                 "cpx-pair-roundtrip", s0, s0)),
                     proof_congruence(pair, axes[0], axes[1]));
  reconstructed = topology_chain(
      reconstructed,
      complex_equation(topology_state, "cpx-pair-roundtrip", p, p));
  // Similarity values are pairs, so normalization is removable directly.
  Theorem body = topology_opened(h, X, boolean.False);
  ThmBody raw = topology_application(get_thm(body)->f, pair);
  Theorem typed = complex_truth(topology_state, "cpx-pair-valid", raw.x, raw.y);
  typed = topology_chain(
      typed, proof_diagonal_congruence(require_complex(topology_state),
                                       proof_symm(body)));
  Theorem normal = fol_apply_bounded(
      logic_from_truth(boolean.True,
                       complex_truth(topology_state, "cpx-normalize", s0, s0)),
      logic_from_truth(boolean.True, typed), NULL);
  Theorem s0p = topology_chain(
      proof_symm(topology_exact_truth(logic_close(normal))), reconstructed);
  Theorem changed = proof_congruence(d, proof_refl(sz), s0p);
  Theorem normalized = topology_distance_coordinates(sz, unary(to, p));
  Symbol sub = require_real_sub(topology_state),
         abs = require_real_abs(topology_state),
         max = require_real_max(topology_state);
  Theorem coords[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol proj = i ? require_complex_imag_part(topology_state)
                    : require_complex_real_part(topology_state);
    coords[i] = proof_diagonal_congruence(
        abs,
        proof_congruence(sub, proof_refl(unary(proj, sz)),
                         complex_projection_normalized(topology_state, i, p)));
  }
  normalized =
      topology_chain(normalized, proof_congruence(max, coords[0], coords[1]));
  normalized = topology_chain(normalized,
                              proof_symm(topology_distance_coordinates(sz, p)));
  changed = topology_chain(changed, normalized);
  Theorem result = topology_implication("plane-similarity-distance", X,
                                        term(boolean.Pair, Y, boolean.False),
                                        logic_assume(g));
  result = fol_rewrite(
      result,
      proof_congruence(equality_axioms.Eq, changed,
                       proof_refl(term(mul, r, term(d, Y, boolean.False)))));
  fol_fold_end(&hf);
  subarc_end(&scope);
  return result;
}
static Theorem similarity_injective(void) {
  const char *deps[] = {"plane-similarity-distance", "distance-zero"};
  an_prepare(deps, 2);
  real_ordered_product_prepare(topology_state);
  (void)real_positive_inverse_product(
      topology_state, Y,
      logic_assume(term(require_real_less(topology_state), boolean.False, Y)));
  SubarcScopes scope;
  subarc_begin(&scope);
  FolFold hf, algebra[2];
  FolOperator ops[] = {{require_real_mul(topology_state), 0, 2},
                       {require_real_inv(topology_state), 0, 1}};
  fol_operators_begin(algebra, 2, ops);
  fol_fold_begin(&hf, require_plane_similarity(topology_state));
  Symbol r = boolean.P1, z = unary(boolean.P0, Y), w = unary(boolean.P1, Y),
         hom = require_plane_similarity(topology_state), a = term(hom, X, z),
         b = term(hom, X, w), d = require_plane_distance(topology_state),
         distance = term(d, z, w), mul = require_real_mul(topology_state),
         inv = unary(require_real_inv(topology_state), r),
         g = term(boolean.And,
                  term(require_real_less(topology_state), boolean.False, r),
                  eq_value(a, b));
  Theorem given = logic_assume(g), positive = logic_and_left(given);
  Theorem metric =
      topology_implication("plane-similarity-distance", X, Y,
                           topology_strict_to_weak(boolean.False, r, positive));
  Theorem zero = topology_guarded_argument(d, logic_and_right(given), b, false);
  zero = topology_equal_chain(
      zero, topology_exact_under(g, topology_distance_self(b)));
  zero = topology_equal_chain(logic_eq_symmetry(metric), zero);
  zero = topology_equal_chain(
      topology_exact_under(g, an_eq("real-mul-comm", distance, r)), zero);
  zero = topology_guarded_argument(mul, zero, inv, false);
  zero = topology_equal_chain(logic_eq_symmetry(real_positive_product_cancel(
                                  topology_state, distance, r, positive)),
                              zero);
  Theorem zeroProduct =
      topology_chain(an_eq("real-mul-comm", boolean.False, inv),
                     an_eq("real-mul-zero", inv, inv));
  zero = topology_equal_chain(zero, topology_exact_under(g, zeroProduct));
  Theorem form = topology_distance_coordinates(z, w);
  ThmBody maximum =
      topology_application(get_thm(form)->f, require_real_max(topology_state));
  Theorem normal = topology_chain(
      proof_diagonal_congruence(require_to_real(topology_state), form),
      real_operation_normalized(topology_state,
                                require_real_max(topology_state), maximum.x,
                                maximum.y));
  normal = topology_chain(normal, proof_symm(form));
  zero = fol_rewrite(zero, proof_congruence(equality_axioms.Eq, normal,
                                            proof_refl(boolean.False)));
  Theorem result =
      fol_rewrite(zero, topology_exact_truth(topology_truth(
                            "distance-zero", unary(boolean.P0, Y), w)));
  fol_fold_end(&hf);
  fol_operators_end(algebra, 2);
  subarc_end(&scope);
  return result;
}
