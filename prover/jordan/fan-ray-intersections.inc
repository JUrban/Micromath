static Theorem spoke_trace_ray(void) {
  const char *deps[] = {"square-spoke-value", "square-spoke-radius"};
  an_prepare(deps, 2);
  an_geometry_prepare();
  AnnulusScopes scope;
  an_begin(&scope);
  FolFold folds[3];
  FolOperator ops[] = {{require_square_spoke(topology_state), 0, 2},
                       {require_square_spoke_valid(topology_state), 0, 2},
                       {require_spoke_radius(topology_state), 0, 2}};
  fol_operators_begin(folds, 3, ops);
  ThmBody law = an_law("square-spoke-trace-ray");
  Symbol g = law.x, geometry = boolean.P0, u = boolean.P1,
         p = unary(boolean.P0, geometry), r = unary(boolean.P1, geometry),
         z = Y, curve = term(require_square_spoke(topology_state), geometry, u),
         d = require_plane_distance(topology_state),
         hom = require_plane_similarity(topology_state),
         distance = term(d, z, p), le = require_real_le(topology_state),
         rh = term(require_real_mul(topology_state), r, an_half());
  Theorem given = logic_assume(g), valid = logic_and_left(given),
          opened = fan_spoke_parts(geometry, u, valid),
          rp = logic_and_right(logic_and_left(opened)),
          ex = an_trace_witness(z, curve, logic_and_right(given));
  Symbol t = fol_witness(get_thm(ex)->y, true);
  Theorem parts = fol_exists_eliminate(ex), unit = logic_and_left(parts),
          point = logic_and_right(parts),
          value = topology_equal_chain(
              point, topology_implication("square-spoke-value", X, t, unit));
  ThmBody hv = topology_application(
      topology_application(get_thm(value)->y, equality_axioms.Eq).y, hom);
  Theorem typed = fan_pair_output(hom, hv.x, hv.y, g);
  typed = fol_eq_rewrite_bounded(
      typed,
      topology_guarded_argument(sets.In, logic_eq_symmetry(value),
                                require_complex_set(topology_state), false),
      NULL);
  Theorem radius = topology_equal_chain(
      topology_guarded_argument(d, point, p, false),
      topology_implication("square-spoke-radius", X, t,
                           bool_implications_conjoin(valid, unit)));
  Theorem range = fan_spoke_range(r, t, logic_and_left(rp), logic_and_right(rp),
                                  unit),
          low = fol_eq_rewrite_bounded(
              logic_and_left(logic_and_right(range)),
              topology_guarded_argument(le, logic_eq_symmetry(radius),
                                        boolean.False, true),
              NULL),
          high = fol_eq_rewrite_bounded(
              logic_and_right(logic_and_right(range)),
              topology_guarded_argument(le, logic_eq_symmetry(radius), rh,
                                        false),
              NULL);
  value = topology_equal_chain(
      value, topology_guarded_argument(
                 hom,
                 topology_guarded_argument(boolean.Pair,
                                           logic_eq_symmetry(radius), p, true),
                 hv.y, false));
  Theorem result = bool_implications_conjoin(
      typed,
      bool_implications_conjoin(bool_implications_conjoin(low, high), value));
  (void)distance;
  fol_operators_end(folds, 3);
  an_end(&scope);
  return result;
}
/* Recover a half-open direction from equality after a positive homothety. */
static Theorem fan_direction_equal(Symbol geometry, Symbol u, Symbol v,
                                   Theorem positive, Theorem uh, Theorem vh,
                                   Theorem equal) {
  Symbol g = get_thm(equal)->x, at = require_graph_apply(topology_state),
         base = term(require_square_boundary_loop(topology_state),
                     boolean.False, boolean.True),
         bu = term(at, base, u), bv = term(at, base, v);
  Theorem normalized = topology_implication(
      "plane-similarity-injective", geometry, term(boolean.Pair, bu, bv),
      bool_implications_conjoin(positive, equal));
  Theorem loop = topology_implication("square-boundary-loop", boolean.False,
                                      boolean.True, an_unit_square_valid(g)),
          simple = fol_rewrite(
              logic_and_left(loop),
              topology_opened(require_simple_closed_curve(topology_state), base,
                              base)),
          continuous = logic_and_left(simple),
          inject = logic_and_right(logic_and_right(simple)), half[] = {uh, vh},
          normal[2];
  Symbol args[] = {u, v}, points[] = {bu, bv};
  for (unsigned i = 0; i < 2; ++i) {
    Theorem real = logic_and_left(subarc_half_parts(args[i], half[i])),
            member = fol_rewrite_reverse(
                real, an_eq("real-set-membership", args[i], args[i]));
    normal[i] =
        complex_fixed(points[i], topology_curve_map_output(base, args[i],
                                                           continuous, member));
  }
  normalized =
      topology_equal_chain(logic_eq_symmetry(normal[0]),
                           topology_equal_chain(normalized, normal[1]));
  return fol_apply_bounded(
      fol_apply_bounded(fol_all_eliminate(inject, term(boolean.Pair, u, v)),
                        bool_implications_conjoin(uh, vh), NULL),
      normalized, NULL);
}
static Theorem fan_distance_real(Symbol z, Symbol p, Symbol g) {
  Theorem form = topology_distance_coordinates(z, p);
  ThmBody mx =
      topology_application(get_thm(form)->f, require_real_max(topology_state));
  return fol_rewrite_reverse(
      logic_from_truth(
          g, real_truth(topology_state, "real-max-valid", mx.x, mx.y)),
      proof_diagonal_congruence(require_real(topology_state), form));
}
static Theorem spokes_meet(void) {
  const char *deps[] = {"square-spoke-trace-ray", "plane-similarity-injective",
                        "square-boundary-loop"};
  an_prepare(deps, 3);
  AnnulusScopes scope;
  an_begin(&scope);
  FolFold folds[2];
  FolOperator ops[] = {{require_square_spoke(topology_state), 0, 2},
                       {require_square_spoke_valid(topology_state), 0, 2}};
  fol_operators_begin(folds, 2, ops);
  ThmBody law = an_law("square-spokes-meet");
  Symbol g = law.x, geometry = boolean.P0, u = unary(boolean.P0, boolean.P1),
         v = unary(boolean.P1, boolean.P1), p = unary(boolean.P0, geometry),
         distance = term(require_plane_distance(topology_state), Y, p),
         test = eq_value(distance, boolean.False),
         guards[] = {term(boolean.And, g, test),
                     term(boolean.And, g, unary(boolean.Not, test))},
         at = require_graph_apply(topology_state),
         bu = term(at,
                   term(require_square_boundary_loop(topology_state),
                        boolean.False, boolean.True),
                   u);
  Theorem branches[2];
  Theorem given = logic_assume(g), va = logic_and_left(logic_and_left(given)),
          vb = logic_and_left(logic_and_right(logic_and_left(given))),
          members = logic_and_right(given),
          a = topology_implication(
              "square-spoke-trace-ray", term(boolean.Pair, geometry, u), Y,
              bool_implications_conjoin(va, logic_and_left(members))),
          b = topology_implication(
              "square-spoke-trace-ray", term(boolean.Pair, geometry, v), Y,
              bool_implications_conjoin(vb, logic_and_right(members)));
  Theorem radial = logic_and_right(logic_and_right(a)),
          equal = logic_and_right(logic_assume(guards[0])),
          changed = topology_guarded_argument(
              require_plane_similarity(topology_state),
              topology_guarded_argument(boolean.Pair, equal, p, true), bu,
              false);
  branches[0] = topology_equal_chain(logic_weaken(guards[0], radial), changed);
  branches[0] = topology_equal_chain(
      branches[0], topology_exact_under(guards[0], fan_similarity_zero(p, bu)));
  Theorem parts = fan_spoke_parts(geometry, u, va);
  branches[0] = topology_equal_chain(
      branches[0],
      complex_fixed(
          p, logic_weaken(guards[0], logic_and_left(logic_and_left(parts)))));
  Theorem ne = fol_rewrite(
      logic_and_right(logic_assume(guards[1])),
      proof_diagonal_congruence(boolean.Not,
                                eq_symmetric_values(distance, boolean.False)));
  Theorem positive = subarc_strict_from_unequal(
      boolean.False, distance, subarc_real_constant(boolean.False, guards[1]),
      fan_distance_real(Y, p, guards[1]),
      logic_weaken(guards[1],
                   logic_and_left(logic_and_left(logic_and_right(a)))),
      ne);
  equal = topology_equal_chain(
      logic_eq_symmetry(logic_weaken(guards[1], radial)),
      logic_weaken(guards[1], logic_and_right(logic_and_right(b))));
  Theorem bp = fan_spoke_parts(geometry, v, vb);
  Theorem same = fan_direction_equal(
      term(boolean.Pair, p, distance), u, v, positive,
      logic_weaken(guards[1], logic_and_left(logic_and_right(parts))),
      logic_weaken(guards[1], logic_and_left(logic_and_right(bp))), equal);
  branches[1] = logic_contradiction(
      same,
      logic_weaken(guards[1],
                   logic_and_right(logic_and_right(logic_and_left(given)))),
      eq_value(Y, p));
  Theorem result =
      logic_or_cases(logic_from_truth(g, proof_symm(bool_or_complement(test))),
                     branches[0], branches[1]);
  fol_operators_end(folds, 2);
  an_end(&scope);
  return result;
}
static Theorem spoke_connector_contact(void) {
  const char *deps[] = {"square-spoke-trace-ray", "annulus-trace-radial",
                        "annulus-connector-endpoints",
                        "plane-similarity-injective", "square-boundary-loop"};
  an_prepare(deps, 5);
  AnnulusScopes scope;
  an_begin(&scope);
  FolFold folds[2];
  FolOperator ops[] = {{require_square_spoke(topology_state), 0, 2},
                       {require_square_spoke_valid(topology_state), 0, 2}};
  fol_operators_begin(folds, 2, ops);
  ThmBody law = an_law("spoke-connector-contact");
  Symbol g = law.x, geometry = boolean.P0, u = unary(boolean.P0, boolean.P1),
         ends = unary(boolean.P1, boolean.P1), v = unary(boolean.P0, ends),
         p = unary(boolean.P0, geometry), r = unary(boolean.P1, geometry),
         rh = term(require_real_mul(topology_state), r, an_half()),
         distance = term(require_plane_distance(topology_state), Y, p),
         hom = require_plane_similarity(topology_state),
         at = require_graph_apply(topology_state),
         bu = term(at,
                   term(require_square_boundary_loop(topology_state),
                        boolean.False, boolean.True),
                   u);
  Theorem given = logic_assume(g), va = logic_and_left(logic_and_left(given)),
          vb = logic_and_right(logic_and_left(given)),
          members = logic_and_right(given),
          a = topology_implication(
              "square-spoke-trace-ray", term(boolean.Pair, geometry, u), Y,
              bool_implications_conjoin(va, logic_and_left(members))),
          b = topology_implication(
              "annulus-trace-radial", term(boolean.Pair, geometry, ends), Y,
              bool_implications_conjoin(vb, logic_and_right(members)));
  Theorem weak = bool_implications_conjoin(
      logic_and_right(logic_and_left(logic_and_right(a))),
      logic_and_left(logic_and_right(logic_and_left(b))));
  Theorem eq = fol_rewrite(weak, an_eq("real-le-antisymmetric", distance, rh));
  eq = topology_equal_chain(
      logic_eq_symmetry(an_fixed(distance, fan_distance_real(Y, p, g))), eq);
  eq = topology_equal_chain(
      eq, topology_exact_under(
              g, real_operation_normalized(topology_state,
                                           require_real_mul(topology_state), r,
                                           an_half())));
  Theorem point =
              fol_apply_bounded(logic_and_left(logic_and_right(b)), eq, NULL),
          ev = topology_implication("annulus-connector-endpoints", geometry,
                                    ends, vb),
          right = topology_equal_chain(point, logic_and_left(ev));
  Theorem left = topology_equal_chain(
      logic_and_right(logic_and_right(a)),
      topology_guarded_argument(
          hom, topology_guarded_argument(boolean.Pair, eq, p, true), bu,
          false));
  Theorem ap = fan_spoke_parts(geometry, u, va),
          bp = fol_rewrite(vb, topology_opened(require_annulus_connector_valid(
                                                   topology_state),
                                               geometry, ends)),
          rp = logic_and_right(logic_and_left(ap)),
          positive = logic_and_left(
              an_radius_interval(r, logic_and_left(rp), logic_and_right(rp)));
  Theorem same = fan_direction_equal(
      term(boolean.Pair, p, rh), u, v, positive,
      logic_and_left(logic_and_right(ap)), logic_and_left(logic_and_right(bp)),
      topology_equal_chain(logic_eq_symmetry(left), right));
  Theorem result = bool_implications_conjoin(same, point);
  fol_operators_end(folds, 2);
  an_end(&scope);
  return result;
}
