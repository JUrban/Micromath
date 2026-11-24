static Theorem similarity_surjective(void) {
  real_ordered_product_prepare(topology_state);
  (void)real_positive_inverse_product(
      topology_state, Y,
      logic_assume(term(require_real_less(topology_state), boolean.False, Y)));
  const char *deps[] = {"plane-similarity-distance"};
  an_prepare(deps, 1);
  SubarcScopes sc;
  subarc_begin(&sc);
  FolFold folds[7];
  FolOperator ops[] = {{require_plane_similarity(topology_state), 0, 2},
                       {require_plane_unscale(topology_state), 0, 2},
                       {require_real_mul(topology_state), 0, 2},
                       {require_real_inv(topology_state), 0, 1},
                       {require_complex_pair(topology_state), 0, 2},
                       {require_complex_real_part(topology_state), 0, 1},
                       {require_complex_imag_part(topology_state), 0, 1}};
  fol_operators_begin(folds, 7, ops);
  Symbol p = boolean.P0, r = boolean.P1,
         unscale = require_plane_unscale(topology_state),
         h = require_plane_similarity(topology_state), v = term(unscale, X, Y),
         z = term(h, X, v), mul = require_real_mul(topology_state),
         add = require_real_add(topology_state),
         sub = require_real_sub(topology_state),
         pair = require_complex_pair(topology_state),
         g = term(require_real_less(topology_state), boolean.False, r);
  Theorem axes[2];
  Theorem ud = topology_opened(unscale, X, Y);
  ThmBody uv = topology_application(get_thm(ud)->f, pair);
  for (unsigned i = 0; i < 2; ++i) {
    Symbol project = i ? require_complex_imag_part(topology_state)
                       : require_complex_real_part(topology_state),
           pc = unary(project, p), yc = unary(project, Y),
           delta = term(sub, yc, pc),
           ir = unary(require_real_inv(topology_state), r);
    Theorem coordinate = topology_chain(
        proof_diagonal_congruence(project, ud),
        complex_equation(topology_state, i ? "cpx-pair-imag" : "cpx-pair-real",
                         uv.x, uv.y));
    coordinate = topology_chain(
        coordinate, real_operation_normalized(topology_state, mul, delta, ir));
    Theorem t = topology_chain(
        an_similarity_coordinate(X, v, i),
        proof_congruence(add, proof_refl(pc),
                         proof_congruence(mul, proof_refl(r), coordinate)));
    t = topology_chain(
        t, proof_congruence(
               add, proof_refl(pc),
               topology_chain(
                   an_eq("real-mul-comm", r, term(mul, delta, ir)),
                   an_eq("real-mul-assoc", term(boolean.Pair, delta, ir), r))));
    Theorem reciprocal =
        real_positive_inverse_product(topology_state, r, logic_assume(g));
    // Library inverse-product law is r*inv(r)=1; commute if needed.
    reciprocal = topology_equal_chain(
        topology_exact_under(g, an_eq("real-mul-comm", ir, r)), reciprocal);
    Theorem product = topology_guarded_argument(mul, reciprocal, delta, true);
    product = topology_equal_chain(
        product, topology_exact_under(
                     g, topology_chain(an_eq("real-mul-one", delta, delta),
                                       real_operation_normalized(
                                           topology_state, sub, yc, pc))));
    axes[i] =
        topology_equal_chain(topology_exact_under(g, t),
                             topology_guarded_argument(add, product, pc, true));
    Symbol atoms[] = {pc, yc};
    Theorem norms[] = {complex_coordinate_normalized(topology_state, i, p),
                       complex_coordinate_normalized(topology_state, i, Y)};
    axes[i] = topology_equal_chain(
        axes[i],
        topology_exact_under(g, real_polynomial_equal(topology_state,
                                                      term(add, pc, delta), yc,
                                                      2, atoms, norms)));
  }
  Theorem body = topology_opened(h, X, v);
  ThmBody raw = topology_application(get_thm(body)->f, pair);
  Theorem typed = complex_truth(topology_state, "cpx-pair-valid", raw.x, raw.y);
  typed = topology_chain(
      typed, proof_diagonal_congruence(require_complex(topology_state),
                                       proof_symm(body)));
  Theorem normal = topology_exact_truth(logic_close(fol_apply_bounded(
      logic_from_truth(boolean.True,
                       complex_truth(topology_state, "cpx-normalize", z, z)),
      logic_from_truth(boolean.True, typed), NULL)));
  Theorem result = topology_exact_under(
      g, topology_chain(proof_symm(normal),
                        proof_symm(complex_equation(
                            topology_state, "cpx-pair-roundtrip", z, z))));
  result = topology_equal_chain(
      result, topology_guarded_argument(
                  pair, axes[0],
                  unary(require_complex_imag_part(topology_state), z), false));
  result = topology_equal_chain(
      result, topology_guarded_argument(
                  pair, axes[1],
                  unary(require_complex_real_part(topology_state), Y), true));
  result = topology_equal_chain(
      result,
      topology_exact_under(
          g, complex_equation(topology_state, "cpx-pair-roundtrip", Y, Y)));
  fol_operators_end(folds, 7);
  subarc_end(&sc);
  return result;
}
static Theorem square_metric(bool closed) {
  const char *deps[] = {"open-rectangle-membership", "absolute-strict-upper",
                        "maximum-strict-upper"};
  an_prepare(deps, 3);
  const char *alg[] = {"real-add-assoc",    "real-add-comm", "real-add-inverse",
                       "real-add-zero",     "real-neg-add",  "real-neg-valid",
                       "real-le-transitive"};
  for (unsigned i = 0; i < 7; ++i)
    require_real_theorem(topology_state, real_challenge(alg[i]));
  /* Build the order-reversal recipe before installing geometric folds. */
  if (closed)
    (void)real_order_negated(
        topology_state, X, Y,
        logic_assume(term(require_real_le(topology_state), X, Y)));
  SubarcScopes sc;
  subarc_begin(&sc);
  FolFold sf;
  Symbol square = closed ? require_closed_square(topology_state)
                         : require_open_square(topology_state);
  fol_fold_begin(&sf, square);
  Symbol p = boolean.P0, r = boolean.P1, z = Y,
         op = closed ? require_real_le(topology_state)
                     : require_real_less(topology_state),
         distance = term(require_plane_distance(topology_state), z, p),
         squareNode = term(square, p, r), lhs = set_in(z, squareNode),
         rhs = term(boolean.And, set_in(z, require_complex_set(topology_state)),
                    term(op, distance, r));
  Theorem def = topology_opened(square, p, r);
  ThmBody box = topology_application(
      get_thm(def)->f, closed ? require_closed_rectangle(topology_state)
                              : require_open_rectangle(topology_state));
  Theorem membership =
      closed ? topology_closed_rectangle_member(box.x, box.y, z)
             : topology_exact_truth(
                   topology_truth("open-rectangle-membership",
                                  term(boolean.Pair, box.x, box.y), z));
  membership =
      topology_chain(proof_congruence(sets.In, proof_refl(z), def), membership);
  Theorem form = topology_distance_coordinates(z, p);
  ThmBody mx =
      topology_application(get_thm(form)->f, require_real_max(topology_state));
  Theorem forwardParts = fol_rewrite(logic_assume(lhs), membership), axes[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol proj = i ? require_complex_imag_part(topology_state)
                    : require_complex_real_part(topology_state),
           zc = unary(proj, z), pc = unary(proj, p);
    Theorem bounds = i ? logic_and_right(logic_and_right(forwardParts))
                       : logic_and_left(logic_and_right(forwardParts));
    axes[i] =
        closed
            ? topology_real_weak_ball_bound(zc, pc, r, logic_and_left(bounds),
                                            logic_and_right(bounds))
            : fol_rewrite_reverse(bounds, topology_real_ball_bounds(zc, pc, r));
  }
  Theorem upper =
      closed ? topology_maximum_upper(mx.x, mx.y, r, axes[0], axes[1])
             : fol_rewrite_reverse(bool_implications_conjoin(axes[0], axes[1]),
                                   topology_exact_truth(topology_truth(
                                       "maximum-strict-upper",
                                       term(boolean.Pair, mx.x, mx.y), r)));
  upper = fol_rewrite_reverse(upper, proof_congruence(op, form, proof_refl(r)));
  Theorem forward =
              bool_implications_conjoin(logic_and_left(forwardParts), upper),
          backParts = logic_assume(rhs),
          all = fol_rewrite(logic_and_right(backParts),
                            proof_congruence(op, form, proof_refl(r)));
  if (!closed)
    all = fol_rewrite(
        all, topology_exact_truth(topology_truth(
                 "maximum-strict-upper", term(boolean.Pair, mx.x, mx.y), r)));
  for (unsigned i = 0; i < 2; ++i) {
    Symbol proj = i ? require_complex_imag_part(topology_state)
                    : require_complex_real_part(topology_state);
    Theorem bound =
        closed
            ? topology_transitive(
                  i ? mx.y : mx.x,
                  term(require_real_max(topology_state), mx.x, mx.y), r,
                  logic_from_truth(rhs, topology_maximum_bound(mx.x, mx.y, i)),
                  all)
            : (i ? logic_and_right(all) : logic_and_left(all));
    axes[i] = closed
                  ? topology_real_weak_ball_bounds(unary(proj, z),
                                                   unary(proj, p), r, bound)
                  : fol_rewrite(bound, topology_real_ball_bounds(
                                           unary(proj, z), unary(proj, p), r));
  }
  Theorem back = fol_rewrite_reverse(
      bool_implications_conjoin(logic_and_left(backParts),
                                bool_implications_conjoin(axes[0], axes[1])),
      membership);
  Theorem result = eq_introduce(bool_implies_antisymm(forward, back));
  fol_fold_end(&sf);
  subarc_end(&sc);
  return result;
}
static Theorem closed_square_metric(void) { return square_metric(true); }
static Theorem open_square_metric(void) { return square_metric(false); }
static Theorem fan_pair_output(Symbol op, Symbol a, Symbol b, Symbol g) {
  Theorem def = topology_opened(op, a, b);
  ThmBody pair = topology_application(get_thm(def)->f,
                                      require_complex_pair(topology_state));
  Theorem typed = topology_chain(
      complex_truth(topology_state, "cpx-pair-valid", pair.x, pair.y),
      proof_diagonal_congruence(require_complex(topology_state),
                                proof_symm(def)));
  typed = topology_chain(
      typed, proof_symm(complex_equation(topology_state, "cpx-set-membership",
                                         term(op, a, b), term(op, a, b))));
  return logic_from_truth(g, typed);
}
static Theorem fan_boundary_member(Symbol geometry, Symbol z) {
  Symbol p = unary(boolean.P0, geometry), r = unary(boolean.P1, geometry),
         closed = term(require_closed_square(topology_state), p, r),
         open = term(require_open_square(topology_state), p, r);
  Theorem def = topology_opened(require_square_boundary(topology_state), p, r);
  return topology_chain(proof_congruence(sets.In, proof_refl(z), def),
                        set_difference_membership(z, closed, open));
}
static Theorem scaled_square_coordinates(void) {
  const char *deps[] = {
      "plane-similarity-surjective", "plane-similarity-radius",
      "closed-square-metric",        "open-square-metric",
      "square-boundary-coordinates", "square-boundary-radius"};
  an_prepare(deps, 6);
  AnnulusScopes scope;
  an_begin(&scope);
  FolFold folds[7];
  FolOperator ops[] = {
      {require_plane_unscale(topology_state), 0, 2},
      {require_scaled_square_parameter(topology_state), 0, 2},
      {require_square_boundary_parameter(topology_state), 0, 2},
      {require_square_boundary(topology_state), 0, 2},
      {require_real_mul(topology_state), 0, 2},
      {require_real_inv(topology_state), 0, 1},
      {require_complex_pair(topology_state), 0, 2}};
  fol_operators_begin(folds, 7, ops);
  ThmBody law = an_law("scaled-square-coordinates");
  Symbol g = law.x, p = boolean.P0, r = boolean.P1, z = Y,
         v = term(require_plane_unscale(topology_state), X, z),
         hom = require_plane_similarity(topology_state), sv = term(hom, X, v),
         distance = require_plane_distance(topology_state),
         norm = term(distance, v, boolean.False),
         mul = require_real_mul(topology_state),
         inv = unary(require_real_inv(topology_state), r),
         at = require_graph_apply(topology_state),
         base = term(require_square_boundary_loop(topology_state),
                     boolean.False, boolean.True),
         unitGeometry = term(boolean.Pair, boolean.False, boolean.True),
         le = require_real_le(topology_state),
         lt = require_real_less(topology_state);
  Theorem given = logic_assume(g), valid = logic_and_left(given),
          rp = logic_and_right(valid), positive = logic_and_right(rp),
          parts =
              fol_rewrite(logic_and_right(given), fan_boundary_member(X, z));
  Theorem closedMetric =
      topology_exact_truth(topology_truth("closed-square-metric", X, z));
  Theorem typed =
      logic_and_left(fol_rewrite(logic_and_left(parts), closedMetric));
  Theorem inverse =
      topology_implication("plane-similarity-surjective", X, z, positive);
  inverse = topology_equal_chain(inverse, complex_fixed(z, typed));
  Theorem radius = topology_implication("square-boundary-radius", X, z, given),
          homogeneous = topology_implication(
              "plane-similarity-radius", X, v,
              topology_strict_to_weak(boolean.False, r, positive));
  Theorem n = topology_equal_chain(
      logic_eq_symmetry(homogeneous),
      topology_equal_chain(
          topology_guarded_argument(distance, inverse, p, false), radius));
  n = topology_equal_chain(
      topology_exact_under(g, an_eq("real-mul-comm", norm, r)), n);
  n = topology_guarded_argument(mul, n, inv, false);
  n = topology_equal_chain(logic_eq_symmetry(real_positive_product_cancel(
                               topology_state, norm, r, positive)),
                           n);
  n = topology_equal_chain(
      n, real_positive_inverse_product(topology_state, r, positive));
  Theorem form = topology_distance_coordinates(v, boolean.False);
  ThmBody mx =
      topology_application(get_thm(form)->f, require_real_max(topology_state));
  Theorem nn = topology_chain(
      proof_diagonal_congruence(require_to_real(topology_state), form),
      real_operation_normalized(topology_state,
                                require_real_max(topology_state), mx.x, mx.y));
  nn = topology_chain(nn, proof_symm(form));
  n = topology_equal_chain(topology_exact_under(g, proof_symm(nn)), n);
  Theorem vc = fan_pair_output(require_plane_unscale(topology_state), X, z, g),
          upper = fol_eq_rewrite_bounded(
              logic_from_truth(g, le_reflexive(boolean.True)),
              topology_guarded_argument(le, logic_eq_symmetry(n), boolean.True,
                                        false),
              NULL);
  Theorem cm =
      fol_rewrite_reverse(bool_implications_conjoin(vc, upper),
                          topology_exact_truth(topology_truth(
                              "closed-square-metric", unitGeometry, v)));
  Symbol open = term(require_open_square(topology_state), boolean.False,
                     boolean.True),
         bad = term(boolean.And, g, set_in(v, open));
  Theorem om = fol_rewrite(logic_and_right(logic_assume(bad)),
                           topology_exact_truth(topology_truth(
                               "open-square-metric", unitGeometry, v)));
  Theorem less = fol_eq_rewrite_bounded(
      logic_and_right(om),
      topology_guarded_argument(lt, logic_weaken(bad, n), boolean.True, false),
      NULL);
  less = fol_rewrite(less, topology_opened(lt, boolean.True, boolean.True));
  Theorem no = topology_negate_after_contradiction(logic_contradiction(
      logic_from_truth(bad, le_reflexive(boolean.True)), less, boolean.False));
  Theorem member = fol_rewrite_reverse(bool_implications_conjoin(cm, no),
                                       fan_boundary_member(unitGeometry, v));
  Theorem coords = topology_implication(
      "square-boundary-coordinates", unitGeometry, v,
      bool_implications_conjoin(an_unit_square_valid(g), member));
  Symbol old = term(require_square_boundary_parameter(topology_state),
                    unitGeometry, v),
         t = term(require_scaled_square_parameter(topology_state), X, z);
  Theorem alias =
      topology_opened(require_scaled_square_parameter(topology_state), X, z);
  Theorem half = fol_rewrite(
      logic_and_left(coords),
      proof_congruence(
          sets.In, proof_symm(alias),
          proof_refl(require_real_half_unit_interval(topology_state))));
  Theorem value = topology_guarded_argument(
      hom, logic_and_left(logic_and_right(coords)), X, true);
  value = topology_equal_chain(value, inverse);
  value = fol_rewrite(
      value,
      proof_congruence(equality_axioms.Eq,
                       proof_congruence(hom, proof_refl(X),
                                        proof_congruence(at, proof_refl(base),
                                                         proof_symm(alias))),
                       proof_refl(z)));
  Theorem result = bool_implications_conjoin(half, value);
  (void)sv;
  (void)old;
  (void)t;
  fol_operators_end(folds, 7);
  an_end(&scope);
  return result;
}
