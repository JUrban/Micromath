static Theorem square_boundary_radius(void) {
  const char *deps[] = {"open-rectangle-membership", "absolute-strict-upper",
                        "maximum-strict-upper"};
  sb_prepare(deps, 3);
  const char *algebra[] = {"real-add-assoc", "real-add-comm", "real-add-inverse",
                           "real-add-zero", "real-neg-add", "real-neg-valid",
                           "real-le-transitive", "real-max-valid"};
  for (size_t i = 0; i < sizeof(algebra) / sizeof(*algebra); ++i)
    require_real_theorem(topology_state, real_challenge(algebra[i]));

  SubarcScopes scope;
  subarc_begin(&scope);
  FolFold folds[4];
  FolOperator ops[] = {{require_square_boundary(topology_state), 0, 2},
                       {require_closed_square(topology_state), 0, 2},
                       {require_open_square(topology_state), 0, 2},
                       {require_plane_distance(topology_state), 0, 2}};
  fol_operators_begin(folds, 4, ops);
  ThmBody law = sb_law("square-boundary-radius");
  Symbol g = law.x, center = boolean.P0, radius = boolean.P1, p = Y,
         closed = term(require_closed_square(topology_state), center, radius),
         open = term(require_open_square(topology_state), center, radius),
         distance = term(require_plane_distance(topology_state), p, center),
         lt = require_real_less(topology_state),
         le = require_real_le(topology_state);
  Theorem given = logic_assume(g),
          rr = logic_and_left(logic_and_right(logic_and_left(given)));
  Theorem bd =
      topology_opened(require_square_boundary(topology_state), center, radius);
  bd = topology_chain(bd,
                      fol_equal(get_thm(bd)->f, set_difference(closed, open)));
  Theorem parts =
      fol_rewrite(fol_rewrite(logic_and_right(given),
                              proof_congruence(sets.In, proof_refl(p), bd)),
                  set_difference_membership(p, closed, open));
  Theorem cd = topology_opened(require_closed_square(topology_state), center,
                               radius),
          od = topology_opened(require_open_square(topology_state), center,
                               radius);
  ThmBody box = topology_application(get_thm(cd)->f,
                                     require_closed_rectangle(topology_state));
  Theorem inside = fol_rewrite(logic_and_left(parts),
                               proof_congruence(sets.In, proof_refl(p), cd));
  inside =
      fol_rewrite(inside, topology_closed_rectangle_member(box.x, box.y, p));
  Theorem typed = logic_and_left(inside), bounds = logic_and_right(inside);
  Symbol pointCoords[] = {unary(require_complex_real_part(topology_state), p),
                          unary(require_complex_imag_part(topology_state), p)},
         centerCoords[] = {
             unary(require_complex_real_part(topology_state), center),
             unary(require_complex_imag_part(topology_state), center)};
  Theorem estimates[2];
  for (unsigned i = 0; i < 2; ++i) {
    Theorem b = i ? logic_and_right(bounds) : logic_and_left(bounds);
    estimates[i] =
        topology_real_weak_ball_bound(pointCoords[i], centerCoords[i], radius,
                                      logic_and_left(b), logic_and_right(b));
  }
  Theorem form = topology_distance_coordinates(p, center);
  ThmBody maximum =
      topology_application(get_thm(form)->f, require_real_max(topology_state));
  Theorem upper =
      fol_rewrite_reverse(topology_maximum_upper(maximum.x, maximum.y, radius,
                                                 estimates[0], estimates[1]),
                          proof_congruence(le, form, proof_refl(radius)));
  Symbol bad = term(boolean.And, g, term(lt, distance, radius));
  Theorem strict = fol_rewrite(logic_and_right(logic_assume(bad)),
                               proof_congruence(lt, form, proof_refl(radius)));
  strict = fol_rewrite(strict,
                       topology_exact_truth(topology_truth(
                           "maximum-strict-upper",
                           term(boolean.Pair, maximum.x, maximum.y), radius)));
  Theorem axes[2];
  for (unsigned i = 0; i < 2; ++i)
    axes[i] = fol_rewrite(
        i ? logic_and_right(strict) : logic_and_left(strict),
        topology_real_ball_bounds(pointCoords[i], centerCoords[i], radius));
  Theorem om = topology_exact_truth(topology_truth(
      "open-rectangle-membership", term(boolean.Pair, box.x, box.y), p));
  Theorem hit = fol_rewrite_reverse(
      bool_implications_conjoin(logic_weaken(bad, typed),
                                bool_implications_conjoin(axes[0], axes[1])),
      om);
  hit = fol_rewrite(hit,
                    proof_congruence(sets.In, proof_refl(p), proof_symm(od)));
  Theorem lower = topology_negate_after_contradiction(logic_contradiction(
      hit, logic_weaken(bad, logic_and_right(parts)), boolean.False));
  lower = fol_rewrite(
      lower, proof_diagonal_congruence(boolean.Not,
                                       topology_opened(lt, distance, radius)));
  lower = fol_rewrite(lower,
                      proof_equation_symm(proof_instantiate(
                          boolean.involution, term(le, radius, distance), Y)));
  Theorem valid = fol_rewrite_reverse(
      logic_from_truth(g, real_truth(topology_state, "real-max-valid",
                                     maximum.x, maximum.y)),
      proof_diagonal_congruence(require_real(topology_state), form));
  Theorem result =
      subarc_antisymmetric(distance, radius, valid, rr, upper, lower);
  fol_operators_end(folds, 4);
  subarc_end(&scope);
  return result;
}
static Theorem square_boundary_value_radius(void) {
  const char *deps[] = {"square-boundary-loop", "square-boundary-radius"};
  sb_prepare(deps, 2);
  SubarcScopes scope;
  subarc_begin(&scope);
  FolFold folds[2];
  FolOperator ops[] = {{require_square_boundary_loop(topology_state), 0, 2},
                       {require_square_boundary(topology_state), 0, 2}};
  fol_operators_begin(folds, 2, ops);
  ThmBody law = sb_law("square-boundary-value-radius");
  Symbol g = law.x, center = boolean.P0, radius = boolean.P1,
         f = term(require_square_boundary_loop(topology_state), center, radius),
         p = term(require_graph_apply(topology_state), f, Y),
         unit = require_real_unit_interval(topology_state);
  Theorem given = logic_assume(g),
          loop = topology_implication("square-boundary-loop", center, radius,
                                      logic_and_left(given)),
          memberEq = curve_image_member(p, f, unit);
  Theorem member = fol_rewrite_reverse(
      fol_exists_intro(
          get_thm(memberEq)->f, Y,
          bool_implications_conjoin(
              logic_and_right(given),
              logic_from_truth(g, proof_equation(eq_reflexive(p))))),
      memberEq);
  Theorem alias =
      topology_chain(topology_opened(require_curve_image(topology_state), f, f),
                     proof_symm(topology_opened(
                         require_curve_image_on(topology_state), f, unit)));
  member = fol_rewrite_reverse(member,
                               proof_congruence(sets.In, proof_refl(p), alias));
  member = sb_member_set(member, p, logic_and_right(loop));
  Theorem result = topology_implication(
      "square-boundary-radius", X, p,
      bool_implications_conjoin(logic_and_left(given), member));
  fol_operators_end(folds, 2);
  subarc_end(&scope);
  return result;
}
