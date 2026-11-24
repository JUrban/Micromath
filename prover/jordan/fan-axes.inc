static Theorem fan_trace_member(Symbol z, Symbol curve, Symbol t, Theorem unit,
                                Theorem equal) {
  Symbol domain = require_real_unit_interval(topology_state);
  Theorem character = curve_image_member(z, curve, domain),
          alias = topology_chain(
              topology_opened(require_curve_image(topology_state), curve,
                              curve),
              proof_symm(topology_opened(require_curve_image_on(topology_state),
                                         curve, domain)));
  Theorem member = fol_rewrite_reverse(
      fol_exists_intro(get_thm(character)->f, t,
                       bool_implications_conjoin(unit, equal)),
      character);
  return fol_rewrite_reverse(member,
                             proof_congruence(sets.In, proof_refl(z), alias));
}
static Theorem curve_image_extensionality(void) {
  FolFold folds[3];
  FolOperator ops[] = {{require_curve_image(topology_state), 0, 1},
                       {require_curve_image_on(topology_state), 0, 2},
                       {require_graph_apply(topology_state), 0, 2}};
  fol_operators_begin(folds, 3, ops);
  ThmBody law = an_law("curve-image-extensionality");
  Symbol g = law.x, curves[] = {X, Y},
         images[] = {unary(require_curve_image(topology_state), X),
                     unary(require_curve_image(topology_state), Y)};
  Theorem subsets[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol z = set_subset_witness(images[i], images[1 - i]),
           h = term(boolean.And, g, set_in(z, images[i]));
    Theorem ex =
        an_trace_witness(z, curves[i], logic_and_right(logic_assume(h)));
    Symbol t = fol_witness(get_thm(ex)->y, true);
    Theorem witness = fol_exists_eliminate(ex), unit = logic_and_left(witness),
            value = logic_and_right(witness),
            same = fol_apply_bounded(fol_all_eliminate(logic_extract(h, g), t),
                                     unit, NULL);
    if (i)
      same = logic_eq_symmetry(same);
    value = topology_equal_chain(value, same);
    Theorem member = fan_trace_member(z, curves[1 - i], t, unit, value);
    subsets[i] =
        set_subset_intro(images[i], images[1 - i], logic_curry(member));
  }
  Theorem result =
      fol_rewrite(bool_implications_conjoin(subsets[0], subsets[1]),
                  set_extensionality(images[0], images[1]));
  fol_operators_end(folds, 3);
  return result;
}
static Theorem fan_affine(Symbol lo, Symbol hi, Symbol t, Theorem real) {
  Theorem value = topology_implication("segment-parameter-value",
                                       term(boolean.Pair, lo, hi), t, real);
  Theorem n = topology_guarded_argument(
      require_real_mul(topology_state), logic_eq_symmetry(an_fixed(t, real)),
      term(require_real_sub(topology_state), hi, lo), true);
  return topology_equal_chain(
      value, topology_guarded_argument(require_real_add(topology_state), n, lo,
                                       false));
}
static Symbol fan_port(unsigned i) {
  Symbol ps = require_square_port_parameters(topology_state);
  return i ? unary(i == 1 ? boolean.P0 : boolean.P1, unary(boolean.P1, ps))
           : unary(boolean.P0, ps);
}
static Theorem fan_port_part(Theorem frame, unsigned i, bool value) {
  Theorem part =
      value ? logic_and_right(logic_and_right(frame)) : logic_and_left(frame);
  return i ? (i == 1 ? logic_and_left(logic_and_right(part))
                     : logic_and_right(logic_and_right(part)))
           : logic_and_left(part);
}
static Symbol fan_direction(unsigned i, unsigned coordinate) {
  if (coordinate == 0)
    return i == 1 ? boolean.True : boolean.False;
  return i == 0 ? unary(require_real_neg(topology_state), boolean.True)
                : (i == 2 ? boolean.True : boolean.False);
}
static Theorem fan_direction_normal(unsigned i, unsigned j) {
  Symbol x = fan_direction(i, j);
  return x == boolean.False ? topology_zero_normalized()
         : x == boolean.True
             ? real_one_normalized(topology_state)
             : real_operation_normalized(topology_state,
                                         require_real_neg(topology_state),
                                         boolean.True, boolean.True);
}
static Theorem fan_port_similarity(Symbol p, Symbol radius, unsigned i,
                                   Theorem frame) {
  Symbol hom = require_plane_similarity(topology_state),
         pair = require_complex_pair(topology_state),
         data = term(boolean.Pair, p, radius), g = get_thm(frame)->x;
  Theorem changed = topology_guarded_argument(
              hom, fan_port_part(frame, i, true), data, true),
          axes[2];
  Symbol dir = term(pair, fan_direction(i, 0), fan_direction(i, 1));
  for (unsigned j = 0; j < 2; ++j) {
    Theorem projection = topology_chain(
        complex_equation(topology_state, j ? "cpx-pair-imag" : "cpx-pair-real",
                         fan_direction(i, 0), fan_direction(i, 1)),
        fan_direction_normal(i, j));
    axes[j] = proof_congruence(
        require_real_add(topology_state),
        proof_refl(unary(j ? require_complex_imag_part(topology_state)
                           : require_complex_real_part(topology_state),
                         p)),
        proof_congruence(require_real_mul(topology_state), proof_refl(radius),
                         projection));
  }
  Theorem def = topology_chain(topology_opened(hom, data, dir),
                               proof_congruence(pair, axes[0], axes[1]));
  return topology_equal_chain(changed, topology_exact_under(g, def));
}
static Theorem square_spoke_axes(void) {
  const char *deps[] = {"square-port-frame",       "square-spoke-value",
                        "square-spoke-endpoints",  "curve-image-extensionality",
                        "segment-parameter-value", "horizontal-segment-value",
                        "vertical-segment-value"};
  an_prepare(deps, 7);
  AnnulusScopes sc;
  an_begin(&sc);
  FolFold folds[11];
  FolOperator ops[] = {{require_square_spoke(topology_state), 0, 2},
                       {require_square_spoke_valid(topology_state), 0, 2},
                       {require_spoke_radius(topology_state), 0, 2},
                       {require_axis_trace(topology_state), 0, 2},
                       {require_axis_curve(topology_state), 0, 2},
                       {require_horizontal_segment(topology_state), 0, 2},
                       {require_vertical_segment(topology_state), 0, 2},
                       {require_complex_pair(topology_state), 0, 2},
                       {require_complex_real_part(topology_state), 0, 1},
                       {require_complex_imag_part(topology_state), 0, 1},
                       {require_square_port_parameters(topology_state), 0, 0}};
  fol_operators_begin(folds, 11, ops);
  ThmBody law = an_law("square-spoke-axes");
  Symbol g = law.x, p = boolean.P0, r = boolean.P1,
         at = require_graph_apply(topology_state),
         add = require_real_add(topology_state),
         mul = require_real_mul(topology_state),
         sub = require_real_sub(topology_state),
         to = require_to_real(topology_state),
         cp = require_complex_pair(topology_state),
         rh = term(mul, r, an_half()),
         pc[] = {unary(require_complex_real_part(topology_state), p),
                 unary(require_complex_imag_part(topology_state), p)};
  Theorem frame =
              logic_from_truth(g, topology_truth("square-port-frame", X, Y)),
          facts[3];
  Theorem rhNorm = real_operation_normalized(topology_state, mul, r, an_half());
  for (unsigned i = 0; i < 3; ++i) {
    Symbol u = fan_port(i),
           curve = term(require_square_spoke(topology_state), X, u),
           q = term(at, curve, boolean.True),
           d[] = {fan_direction(i, 0), fan_direction(i, 1)},
           end[] = {term(add, pc[0], term(mul, rh, d[0])),
                    term(add, pc[1], term(mul, rh, d[1]))};
    Theorem valid = fol_rewrite_reverse(
        fol_rewrite_reverse(
            bool_implications_conjoin(
                logic_assume(g),
                bool_implications_conjoin(fan_port_part(frame, i, false),
                                          fan_port_part(frame, i, false))),
            topology_opened(require_annulus_connector_valid(topology_state), X,
                            term(boolean.Pair, u, u))),
        topology_opened(require_square_spoke_valid(topology_state), X, u));
    Theorem ends = topology_implication("square-spoke-endpoints", X, u, valid),
            endpoint = topology_equal_chain(
                logic_and_right(ends), fan_port_similarity(p, rh, i, frame)),
            coordinates[2];
    for (unsigned j = 0; j < 2; ++j) {
      Symbol proj = j ? require_complex_imag_part(topology_state)
                      : require_complex_real_part(topology_state);
      coordinates[j] =
          fol_object_congruence(endpoint, unary(proj, context.Bvar0));
      Theorem e =
          topology_chain(complex_equation(topology_state,
                                          j ? "cpx-pair-imag" : "cpx-pair-real",
                                          end[0], end[1]),
                         real_operation_normalized(topology_state, add, pc[j],
                                                   term(mul, rh, d[j])));
      coordinates[j] =
          topology_equal_chain(coordinates[j], topology_exact_under(g, e));
    }
    unsigned fixed = i == 1 ? 1 : 0, vary = 1 - fixed;
    Symbol atoms[] = {pc[0], pc[1], rh, boolean.True, d[1]};
    Theorem norms[] = {complex_coordinate_normalized(topology_state, 0, p),
                       complex_coordinate_normalized(topology_state, 1, p),
                       rhNorm, real_one_normalized(topology_state),
                       fan_direction_normal(i, 1)};
    Theorem fix = topology_equal_chain(
        coordinates[fixed],
        topology_exact_under(g, real_polynomial_equal(topology_state,
                                                      end[fixed], pc[fixed], 5,
                                                      atoms, norms)));
    Theorem align = logic_eq_symmetry(fix);
    align = logic_or_intro(
        align,
        eq_value(pc[vary],
                 unary(vary ? require_complex_imag_part(topology_state)
                            : require_complex_real_part(topology_state),
                       q)),
        fixed == 1);
    align = fol_rewrite_reverse(
        align, topology_opened(require_axis_aligned(topology_state), p, q));
    Theorem condition;
    if (fixed == 0)
      condition = logic_eq_symmetry(fix);
    else {
      Theorem positive = logic_and_left(an_radius_interval(
          r, logic_and_left(logic_and_right(logic_assume(g))),
          logic_and_right(logic_and_right(logic_assume(g)))));
      Theorem strict = topology_strict_add(boolean.False, rh, pc[0], positive);
      Symbol lt = require_real_less(topology_state);
      Theorem lo = real_polynomial_equal(topology_state,
                                         term(add, boolean.False, pc[0]), pc[0],
                                         5, atoms, norms),
              hi = real_polynomial_equal(topology_state, term(add, rh, pc[0]),
                                         end[0], 5, atoms, norms);
      strict = fol_rewrite(strict, proof_congruence(lt, lo, hi));
      strict = fol_eq_rewrite_bounded(
          strict,
          topology_guarded_argument(lt, logic_eq_symmetry(coordinates[0]),
                                    pc[0], true),
          NULL);
      condition = topology_strict_unequal(
          pc[0], unary(require_complex_real_part(topology_state), q), strict);
    }
    Symbol segment =
        term(fixed == 0 ? require_vertical_segment(topology_state)
                        : require_horizontal_segment(topology_state),
             term(boolean.Pair, pc[vary],
                  unary(vary ? require_complex_imag_part(topology_state)
                             : require_complex_real_part(topology_state),
                        q)),
             pc[fixed]);
    Theorem selection =
        topology_axis_trace_selected(p, q, fixed == 0, condition);
    Theorem imageLaw =
        topology_truth("curve-image-extensionality", curve, segment);
    Symbol all = topology_application(get_thm(imageLaw)->f, boolean.Impl).x,
           t = fol_witness(all, false),
           h = term(boolean.And, g,
                    set_in(t, require_real_unit_interval(topology_state)));
    Theorem unit = logic_and_right(logic_assume(h)),
            real = subarc_real(t, unit);
    Symbol nt = unary(to, t),
           radius = term(require_spoke_radius(topology_state), r, t),
           prod = term(mul, rh, nt);
    Theorem rad = topology_equal_chain(
        topology_exact_under(
            h, topology_opened(require_spoke_radius(topology_state), r, t)),
        fan_affine(boolean.False, rh, t, real));
    Symbol ra[] = {rh, nt};
    Theorem rn[] = {rhNorm, an_eq("real-normalize-idempotent", t, t)};
    rad = topology_equal_chain(
        rad, topology_exact_under(
                 h, real_polynomial_equal(
                        topology_state,
                        term(add, term(mul, term(sub, rh, boolean.False), nt),
                             boolean.False),
                        prod, 2, ra, rn)));
    Theorem value = topology_implication("square-spoke-value",
                                         term(boolean.Pair, X, u), t, unit);
    value = topology_equal_chain(
        value, fan_port_similarity(p, radius, i, logic_weaken(h, frame)));
    Theorem ax[2];
    for (unsigned j = 0; j < 2; ++j)
      ax[j] = topology_guarded_argument(
          add, topology_guarded_argument(mul, rad, d[j], false), pc[j], true);
    value = topology_equal_chain(
        value,
        topology_equal_chain(
            topology_guarded_argument(
                cp, ax[0], term(add, pc[1], term(mul, radius, d[1])), false),
            topology_guarded_argument(
                cp, ax[1], term(add, pc[0], term(mul, prod, d[0])), true)));
    Theorem sv = topology_implication(
        fixed == 0 ? "vertical-segment-value" : "horizontal-segment-value",
        term(boolean.Pair,
             term(boolean.Pair, pc[vary],
                  unary(vary ? require_complex_imag_part(topology_state)
                             : require_complex_real_part(topology_state),
                        q)),
             pc[fixed]),
        t, real);
    Theorem scalar =
        fan_affine(pc[vary],
                   unary(vary ? require_complex_imag_part(topology_state)
                              : require_complex_real_part(topology_state),
                         q),
                   t, real);
    Theorem ch = topology_guarded_argument(
        sub, logic_weaken(h, coordinates[vary]), pc[vary], false);
    ch = topology_guarded_argument(
        add, topology_guarded_argument(mul, ch, nt, false), pc[vary], false);
    scalar = topology_equal_chain(scalar, ch);
    Symbol aa[] = {pc[0], pc[1], rh, boolean.True, d[1], nt};
    Theorem nn[] = {norms[0], norms[1], norms[2], norms[3], norms[4], rn[1]};
    scalar = topology_equal_chain(
        scalar,
        topology_exact_under(
            h, real_polynomial_equal(
                   topology_state,
                   term(add, term(mul, term(sub, end[vary], pc[vary]), nt),
                        pc[vary]),
                   term(add, pc[vary], term(mul, prod, d[vary])), 6, aa, nn)));
    sv = topology_equal_chain(
        sv, topology_guarded_argument(cp, scalar, pc[fixed], fixed == 0));
    Theorem fixedZero = topology_exact_under(
        h, real_polynomial_equal(
               topology_state, term(add, pc[fixed], term(mul, prod, d[fixed])),
               pc[fixed], 6, aa, nn));
    value = topology_equal_chain(
        value, topology_guarded_argument(
                   cp, fixedZero, term(add, pc[vary], term(mul, prod, d[vary])),
                   fixed == 1));
    value = topology_equal_chain(value, logic_eq_symmetry(sv));
    Theorem images =
        fol_apply_bounded(logic_from_truth(g, imageLaw),
                          fol_all_intro(all, logic_curry(value)), NULL);
    facts[i] = bool_implications_conjoin(
        align, topology_equal_chain(images, logic_eq_symmetry(selection)));
  }
  Theorem result = bool_implications_conjoin(
      facts[0], bool_implications_conjoin(facts[1], facts[2]));
  fol_operators_end(folds, 11);
  an_end(&sc);
  return result;
}
