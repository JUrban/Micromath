static Theorem an_origin_distance(Symbol z) {
  Symbol abs = require_real_abs(topology_state),
         sub = require_real_sub(topology_state),
         max = require_real_max(topology_state);
  Theorem parts[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol op = i ? require_complex_imag_part(topology_state)
                  : require_complex_real_part(topology_state),
           x = unary(op, z);
    Theorem t = proof_congruence(sub, proof_refl(x), an_origin_coordinate(i));
    t = topology_chain(t, real_subtract_zero(topology_state, x));
    t = topology_chain(t, complex_coordinate_normalized(topology_state, i, z));
    parts[i] = proof_diagonal_congruence(abs, t);
  }
  return topology_chain(topology_distance_coordinates(z, boolean.False),
                        proof_congruence(max, parts[0], parts[1]));
}
static Theorem an_mixed_coordinate(Symbol geometry, Symbol b, Symbol z,
                                   Symbol w, bool imaginary) {
  Symbol p = unary(boolean.P0, geometry), a = unary(boolean.P1, geometry),
         project = imaginary ? require_complex_imag_part(topology_state)
                             : require_complex_real_part(topology_state),
         pc = unary(project, p), zc = unary(project, z), wc = unary(project, w),
         to = require_to_real(topology_state), na = unary(to, a),
         nb = unary(to, b), mul = require_real_mul(topology_state),
         add = require_real_add(topology_state),
         sub = require_real_sub(topology_state);
  Symbol atoms[] = {pc, zc, wc, na, nb};
  Theorem norm[] = {complex_coordinate_normalized(topology_state, imaginary, p),
                    complex_coordinate_normalized(topology_state, imaginary, z),
                    complex_coordinate_normalized(topology_state, imaginary, w),
                    an_eq("real-normalize-idempotent", a, a),
                    an_eq("real-normalize-idempotent", b, b)};
  Theorem t = proof_congruence(
      sub, an_similarity_coordinate(geometry, z, imaginary),
      an_similarity_coordinate(term(boolean.Pair, p, b), w, imaginary));
  t = topology_chain(
      t, proof_congruence(
             sub,
             proof_congruence(add, proof_refl(pc),
                              proof_symm(an_mul_first_normalized(a, zc))),
             proof_congruence(add, proof_refl(pc),
                              proof_symm(an_mul_first_normalized(b, wc)))));
  Symbol difference = term(sub, zc, wc),
         target = term(add, term(mul, term(sub, na, nb), zc),
                       term(mul, nb, difference));
  t = topology_chain(t, real_polynomial_equal(topology_state, get_thm(t)->f,
                                              target, 5, atoms, norm));
  return topology_chain(
      t, proof_congruence(
             add,
             proof_congruence(mul,
                              real_sub_inputs_normalized(topology_state, a, b),
                              proof_refl(zc)),
             an_mul_first_normalized(b, difference)));
}
static Theorem similarity_mixed_bound(void) {
  const char *deps[] = {"absolute-product-upper", "plane-similarity-distance"};
  an_prepare(deps, 2);
  real_ordered_product_prepare(topology_state);
  SubarcScopes scope;
  subarc_begin(&scope);
  FolFold folds[2];
  FolOperator ops[] = {{require_plane_similarity(topology_state), 0, 2},
                       {require_real_mul(topology_state), 0, 2}};
  fol_operators_begin(folds, 2, ops);
  Symbol geometry = boolean.P0, p = unary(boolean.P0, geometry),
         a = unary(boolean.P1, geometry), b = boolean.P1,
         z = unary(boolean.P0, Y), w = unary(boolean.P1, Y),
         hom = require_plane_similarity(topology_state),
         left = term(hom, geometry, z),
         right = term(hom, term(boolean.Pair, p, b), w),
         d = require_plane_distance(topology_state),
         abs = require_real_abs(topology_state),
         mul = require_real_mul(topology_state),
         add = require_real_add(topology_state),
         sub = require_real_sub(topology_state),
         le = require_real_le(topology_state), da = term(sub, a, b),
         ad = unary(abs, da), ab = unary(abs, b),
         nz = term(d, z, boolean.False), dz = term(d, z, w),
         upper = term(add, term(mul, ad, nz), term(mul, ab, dz));
  Theorem nzform = an_origin_distance(z),
          dzform = topology_distance_coordinates(z, w);
  ThmBody nx = topology_application(get_thm(nzform)->f,
                                    require_real_max(topology_state)),
          dx = topology_application(get_thm(dzform)->f,
                                    require_real_max(topology_state));
  Theorem bounds[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol project = i ? require_complex_imag_part(topology_state)
                       : require_complex_real_part(topology_state),
           zc = unary(project, z), wc = unary(project, w),
           delta = term(sub, zc, wc), first = term(mul, da, zc),
           second = term(mul, b, delta);
    Theorem coordinate = an_mixed_coordinate(geometry, b, z, w, i),
            bound = logic_from_truth(boolean.True,
                                     topology_absolute_triangle(first, second));
    Theorem products[2] = {
        logic_from_truth(boolean.True,
                         topology_truth("absolute-product-upper", da, zc)),
        logic_from_truth(boolean.True,
                         topology_truth("absolute-product-upper", b, delta))};
    Theorem small[] = {
        logic_from_truth(
            boolean.True,
            topology_chain(topology_maximum_bound(nx.x, nx.y, i),
                           proof_congruence(le, proof_refl(i ? nx.y : nx.x),
                                            proof_symm(nzform)))),
        logic_from_truth(
            boolean.True,
            topology_chain(topology_maximum_bound(dx.x, dx.y, i),
                           proof_congruence(le, proof_refl(i ? dx.y : dx.x),
                                            proof_symm(dzform))))};
    Symbol scales[] = {ad, ab},
           magnitudes[] = {unary(abs, zc), unary(abs, delta)},
           targets[] = {nz, dz}, factors[] = {da, b};
    for (unsigned j = 0; j < 2; ++j) {
      Theorem m = real_order_multiply(
          topology_state, magnitudes[j], targets[j], scales[j], small[j],
          logic_from_truth(boolean.True,
                           topology_absolute_nonnegative(factors[j])));
      m = fol_rewrite(
          m,
          proof_congruence(le, an_eq("real-mul-comm", magnitudes[j], scales[j]),
                           an_eq("real-mul-comm", targets[j], scales[j])));
      products[j] = topology_transitive(
          unary(abs, j ? second : first), term(mul, scales[j], magnitudes[j]),
          term(mul, scales[j], targets[j]), products[j], m);
    }
    Theorem sum = topology_sum_order(unary(abs, first), term(mul, ad, nz),
                                     unary(abs, second), term(mul, ab, dz),
                                     products[0], products[1]);
    bound = topology_transitive(
        unary(abs, term(add, first, second)),
        term(add, unary(abs, first), unary(abs, second)), upper, bound, sum);
    bounds[i] = fol_rewrite_reverse(
        bound, proof_congruence(le, proof_diagonal_congruence(abs, coordinate),
                                proof_refl(upper)));
  }
  Theorem form = topology_distance_coordinates(left, right);
  ThmBody m =
      topology_application(get_thm(form)->f, require_real_max(topology_state));
  Theorem result =
      topology_maximum_upper(m.x, m.y, upper, bounds[0], bounds[1]);
  result = fol_rewrite_reverse(result,
                               proof_congruence(le, form, proof_refl(upper)));
  fol_operators_end(folds, 2);
  subarc_end(&scope);
  return logic_close(result);
}
