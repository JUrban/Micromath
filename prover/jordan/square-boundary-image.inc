/* Coordinate characterization of each side, keeping reverse curves folded. */
static Theorem sb_coordinates(Rectangle *r, unsigned i, Symbol p,
                              Theorem member) {
  Symbol g = get_thm(member)->x,
         c = r->coords[i % 2 ? (i == 1 ? 1 : 0) : (i == 0 ? 2 : 3)],
         span = i % 2 ? Y : X;
  if (i >= 2)
    member = sb_member_set(member, p, logic_weaken(g, r->image[i]));
  Theorem data = topology_implication(i % 2 ? "vertical-segment-coordinates"
                                            : "horizontal-segment-coordinates",
                                      span, term(boolean.Pair, c, p), member);
  unsigned lo = i % 2 ? 2 : 0;
  Symbol a = r->coords[lo], b = r->coords[lo + 1],
         min = require_real_min(topology_state),
         max = require_real_max(topology_state);
  Theorem weak =
      topology_strict_to_weak(a, b, logic_weaken(g, r->strict[i % 2]));
  Theorem mineq =
      fol_rewrite(weak, real_equation(topology_state, "real-le-min", a, b));
  mineq = topology_equal_chain(mineq, logic_weaken(g, r->fixed[lo]));
  Theorem maxeq =
      fol_rewrite(weak, topology_opened(require_real_le(topology_state), a, b));
  maxeq = topology_equal_chain(maxeq, logic_weaken(g, r->fixed[lo + 1]));
  Theorem range = logic_and_right(data);
  range = fol_eq_rewrite_bounded(
      range,
      fol_predicate_congruence(
          mineq, set_in(ctx_lift(unary(
                            i % 2 ? require_complex_imag_part(topology_state)
                                  : require_complex_real_part(topology_state),
                            p)),
                        term(require_real_interval(topology_state),
                             context.Bvar0, ctx_lift(term(max, a, b))))),
      NULL);
  range = fol_eq_rewrite_bounded(
      range,
      fol_predicate_congruence(
          maxeq, set_in(ctx_lift(unary(
                            i % 2 ? require_complex_imag_part(topology_state)
                                  : require_complex_real_part(topology_state),
                            p)),
                        term(require_real_interval(topology_state), ctx_lift(a),
                             context.Bvar0))),
      NULL);
  (void)min;
  return bool_implications_conjoin(
      sb_stationary(r, i, p,
                    i >= 2 ? sb_member_set(member, p,
                                           logic_eq_symmetry(
                                               logic_weaken(g, r->image[i])))
                           : member),
      range);
}
static Theorem sb_typed(Rectangle *r, unsigned i, Symbol p, Theorem member) {
  Symbol g = get_thm(member)->x;
  Theorem cont = logic_and_left(
      fol_rewrite(logic_weaken(g, r->arc[i]),
                  topology_opened(require_plane_arc(topology_state), r->side[i],
                                  r->side[i])));
  Theorem conn = topology_implication("continuous-curve-image", r->side[i],
                                      r->side[i], cont);
  Theorem sub = logic_and_left(
      fol_rewrite(conn, topology_opened(require_plane_connected(topology_state),
                                        r->trace[i], r->trace[i])));
  return topology_subset_member(
      p, r->trace[i], require_complex_set(topology_state), sub, member);
}
static Theorem sb_image_union(Rectangle *r) {
  Symbol g = r->g, join = require_concat_curve(topology_state),
         image = require_curve_image(topology_state);
  Theorem eqs[2], ends[2];
  Symbol halves[2];
  for (unsigned k = 0; k < 2; ++k) {
    unsigned i = 2 * k, j = i + 1;
    halves[k] = term(join, r->side[i], r->side[j]);
    Theorem same =
        topology_equal_chain(logic_and_right(r->ends[i]),
                             logic_eq_symmetry(logic_and_left(r->ends[j])));
    eqs[k] = topology_implication("concat-image", r->side[i], r->side[j], same);
    Theorem e = logic_from_truth(
        g, topology_truth("concat-endpoints", r->side[i], r->side[j]));
    ends[k] = bool_implications_conjoin(
        topology_equal_chain(logic_and_left(e), logic_and_left(r->ends[i])),
        topology_equal_chain(logic_and_right(e), logic_and_right(r->ends[j])));
  }
  Theorem all = topology_implication(
      "concat-image", halves[0], halves[1],
      topology_equal_chain(logic_and_right(ends[0]),
                           logic_eq_symmetry(logic_and_left(ends[1]))));
  all = topology_equal_chain(
      all, topology_equal_chain(
               topology_guarded_argument(sets.Union2, eqs[0],
                                         unary(image, halves[1]), false),
               topology_guarded_argument(sets.Union2, eqs[1],
                                         set_union2(r->trace[0], r->trace[1]),
                                         true)));
  all = topology_equal_chain(
      logic_from_truth(g, topology_truth("clamped-image",
                                         term(join, halves[0], halves[1]), Y)),
      all);
  return topology_equal_chain(
      topology_exact_under(
          g, proof_diagonal_congruence(
                 image,
                 topology_opened(
                     require_rectangle_boundary_loop(topology_state), X, Y))),
      all);
}
static Theorem sb_open_member(Symbol p) {
  return topology_exact_truth(
      topology_truth("open-rectangle-membership", term(boolean.Pair, X, Y), p));
}
static Theorem sb_closed_from_side(Rectangle *r, unsigned i, Symbol p,
                                   Theorem member) {
  Symbol g = get_thm(member)->x,
         re = unary(require_complex_real_part(topology_state), p),
         im = unary(require_complex_imag_part(topology_state), p),
         le = require_real_le(topology_state),
         lt = require_real_less(topology_state),
         closed = term(require_closed_rectangle(topology_state), X, Y),
         open = term(require_open_rectangle(topology_state), X, Y);
  Theorem coords = sb_coordinates(r, i, p, member), eq = logic_and_left(coords),
          range = logic_and_right(coords);
  unsigned base = i % 2 ? 2 : 0, fixedBase = i % 2 ? 0 : 2,
           fixedIndex = i % 2 ? (i == 1 ? 1 : 0) : (i == 0 ? 2 : 3);
  Symbol varying = i % 2 ? im : re, fixed = i % 2 ? re : im,
         c = r->coords[fixedIndex];
  Theorem varyingBounds = logic_and_right(
      fol_rewrite(range, topology_interval_member(varying, r->coords[base],
                                                  r->coords[base + 1])));
  Theorem order = topology_strict_to_weak(
              r->coords[fixedBase], r->coords[fixedBase + 1],
              logic_weaken(g, r->strict[fixedBase / 2])),
          refl = logic_from_truth(g, le_reflexive(c));
  Theorem low = fixedIndex == fixedBase ? refl : order,
          high = fixedIndex == fixedBase ? order : refl;
  low = fol_eq_rewrite_bounded(
      low,
      topology_guarded_argument(le, logic_eq_symmetry(eq), r->coords[fixedBase],
                                true),
      NULL);
  high = fol_eq_rewrite_bounded(
      high,
      topology_guarded_argument(le, logic_eq_symmetry(eq),
                                r->coords[fixedBase + 1], false),
      NULL);
  Theorem stationaryBounds = bool_implications_conjoin(low, high),
          typed = sb_typed(r, i, p, member);
  Theorem cm = fol_rewrite_reverse(
      bool_implications_conjoin(
          typed,
          bool_implications_conjoin(i % 2 ? stationaryBounds : varyingBounds,
                                    i % 2 ? varyingBounds : stationaryBounds)),
      topology_closed_rectangle_member(X, Y, p));
  Symbol bad = term(boolean.And, g, set_in(p, open));
  Theorem om = fol_rewrite(logic_and_right(logic_assume(bad)),
                           sb_open_member(p)),
          axis = i % 2 ? logic_and_left(logic_and_right(om))
                       : logic_and_right(logic_and_right(om));
  Theorem strict =
      fixedIndex == fixedBase ? logic_and_left(axis) : logic_and_right(axis);
  strict = fol_eq_rewrite_bounded(
      strict,
      topology_guarded_argument(lt, logic_weaken(bad, eq), c,
                                fixedIndex == fixedBase),
      NULL);
  strict = fol_rewrite(strict, topology_opened(lt, c, c));
  Theorem no = topology_negate_after_contradiction(logic_contradiction(
      logic_from_truth(bad, le_reflexive(c)), strict, boolean.False));
  (void)fixed;
  return fol_rewrite_reverse(bool_implications_conjoin(cm, no),
                             set_difference_membership(p, closed, open));
}
static Theorem sb_union_intro(Rectangle *r, unsigned i, Symbol p,
                              Theorem member) {
  Theorem pair = fol_rewrite_reverse(
      logic_or_intro(member, set_in(p, r->trace[i ^ 1]), i % 2),
      set_union2_membership(p, r->trace[i & ~1u], r->trace[(i & ~1u) + 1]));
  Symbol a = set_union2(r->trace[0], r->trace[1]),
         b = set_union2(r->trace[2], r->trace[3]);
  return fol_rewrite_reverse(
      logic_or_intro(pair, set_in(p, i < 2 ? b : a), i >= 2),
      set_union2_membership(p, a, b));
}
static Theorem rectangle_boundary_image(void) {
  const char *deps[] = {"rectangle-boundary-simple",
                        "open-rectangle-membership",
                        "horizontal-segment-contains",
                        "vertical-segment-contains", "clamped-image"};
  sb_prepare(deps, 5);
  require_real_theorem(topology_state, real_challenge("real-le-min"));
  SubarcScopes scope;
  subarc_begin(&scope);
  FolFold folds[8];
  FolOperator ops[] = {{require_horizontal_segment(topology_state), 0, 2},
                       {require_vertical_segment(topology_state), 0, 2},
                       {require_concat_curve(topology_state), 0, 2},
                       {require_clamped_curve(topology_state), 0, 1},
                       {require_rectangle_boundary_loop(topology_state), 0, 2},
                       {require_open_rectangle(topology_state), 0, 2},
                       {require_closed_rectangle(topology_state), 0, 2},
                       {require_plane_connected(topology_state), 0, 1}};
  fol_operators_begin(folds, 8, ops);
  ThmBody law = sb_law("rectangle-boundary-image");
  Rectangle r;
  sb_rectangle(&r, logic_assume(law.x));
  Symbol g = r.g, closed = term(require_closed_rectangle(topology_state), X, Y),
         open = term(require_open_rectangle(topology_state), X, Y),
         boundary = set_difference(closed, open);
  Theorem imageEq = sb_image_union(&r);
  Symbol unioned =
      topology_application(get_thm(imageEq)->y, equality_axioms.Eq).y;
  Symbol p = set_subset_witness(unioned, boundary),
         h = term(boolean.And, g, set_in(p, unioned));
  Theorem outer = fol_rewrite(
              logic_and_right(logic_assume(h)),
              set_union2_membership(p, set_union2(r.trace[0], r.trace[1]),
                                    set_union2(r.trace[2], r.trace[3]))),
          branches[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol part = set_union2(r.trace[2 * k], r.trace[2 * k + 1]),
           hk = term(boolean.And, h, set_in(p, part));
    Theorem choice = fol_rewrite(
                logic_and_right(logic_assume(hk)),
                set_union2_membership(p, r.trace[2 * k], r.trace[2 * k + 1])),
            bs[2];
    for (unsigned j = 0; j < 2; ++j) {
      Symbol hj = term(boolean.And, hk, set_in(p, r.trace[2 * k + j]));
      bs[j] = sb_closed_from_side(&r, 2 * k + j, p,
                                  logic_and_right(logic_assume(hj)));
    }
    branches[k] = logic_or_cases(choice, bs[0], bs[1]);
  }
  Theorem forward = set_subset_intro(
      unioned, boundary,
      logic_curry(logic_or_cases(outer, branches[0], branches[1])));
  p = set_subset_witness(boundary, unioned);
  h = term(boolean.And, g, set_in(p, boundary));
  Theorem data = fol_rewrite(logic_and_right(logic_assume(h)),
                             set_difference_membership(p, closed, open)),
          cm = fol_rewrite(logic_and_left(data),
                           topology_closed_rectangle_member(X, Y, p)),
          typed = logic_and_left(cm), bounds = logic_and_right(cm);
  Symbol coords[] = {unary(require_complex_real_part(topology_state), p),
                     unary(require_complex_imag_part(topology_state), p)},
         lt = require_real_less(topology_state), tests[4], neg[4];
  Theorem weak[4] = {logic_and_left(logic_and_left(bounds)),
                     logic_and_right(logic_and_left(bounds)),
                     logic_and_left(logic_and_right(bounds)),
                     logic_and_right(logic_and_right(bounds))};
  for (unsigned i = 0; i < 4; ++i) {
    tests[i] = term(lt, i % 2 ? coords[i / 2] : r.coords[i],
                    i % 2 ? r.coords[i] : coords[i / 2]);
    neg[i] = unary(boolean.Not, tests[i]);
  }
  Theorem denied =
      fol_rewrite(logic_and_right(data),
                  proof_diagonal_congruence(boolean.Not, sb_open_member(p)));
  Symbol cases = term(boolean.Or, term(boolean.Or, neg[0], neg[1]),
                      term(boolean.Or, neg[2], neg[3]));
  Theorem together = bool_implications_conjoin(typed, denied);
  Symbol atoms[] = {get_thm(typed)->y, tests[0], tests[1], tests[2], tests[3]};
  Theorem choices = logic_apply(
              logic_from_truth(
                  h, boolean_tautology(
                         term(boolean.Impl, get_thm(together)->y, cases), 5,
                         atoms)),
              together),
          ends[2];
  for (unsigned axis = 0; axis < 2; ++axis) {
    Symbol hk = term(boolean.And, h,
                     term(boolean.Or, neg[2 * axis], neg[2 * axis + 1]));
    Theorem bs[2];
    for (unsigned j = 0; j < 2; ++j) {
      unsigned ix = 2 * axis + j, side = axis ? (j ? 2 : 0) : (j ? 1 : 3);
      Symbol hj = term(boolean.And, hk, neg[ix]), c = r.coords[ix],
             coordinate = coords[axis];
      Theorem reverse =
          fol_rewrite(logic_and_right(logic_assume(hj)),
                      proof_diagonal_congruence(
                          boolean.Not, topology_opened(lt, j ? coordinate : c,
                                                       j ? c : coordinate)));
      reverse =
          fol_rewrite(reverse, proof_equation_symm(proof_instantiate(
                                   boolean.involution,
                                   term(require_real_le(topology_state),
                                        j ? c : coordinate, j ? coordinate : c),
                                   Y)));
      Theorem cr = logic_from_truth(
          hj, complex_truth(topology_state,
                            axis ? "cpx-imag-valid" : "cpx-real-valid", p, p));
      Theorem eq =
          subarc_antisymmetric(coordinate, c, cr, logic_weaken(hj, r.typed[ix]),
                               j ? logic_weaken(hj, weak[ix]) : reverse,
                               j ? reverse : logic_weaken(hj, weak[ix]));
      Theorem varyingReal = logic_from_truth(
          hj, complex_truth(topology_state,
                            axis ? "cpx-real-valid" : "cpx-imag-valid", p, p));
      unsigned other = axis ? 0 : 2;
      Theorem interval = fol_rewrite_reverse(
          bool_implications_conjoin(
              varyingReal,
              bool_implications_conjoin(logic_weaken(hj, weak[other]),
                                        logic_weaken(hj, weak[other + 1]))),
          topology_interval_member(coords[1 - axis], r.coords[other],
                                   r.coords[other + 1]));
      Theorem fixed = topology_equal_chain(
          eq, logic_eq_symmetry(logic_weaken(hj, r.fixed[ix])));
      Theorem member = topology_implication(
          axis ? "horizontal-segment-contains" : "vertical-segment-contains",
          axis ? X : Y, term(boolean.Pair, c, p),
          bool_implications_conjoin(
              logic_weaken(hj, typed),
              bool_implications_conjoin(fixed, interval)));
      if (side >= 2)
        member = sb_member_set(
            member, p, logic_eq_symmetry(logic_weaken(hj, r.image[side])));
      bs[j] = sb_union_intro(&r, side, p, member);
    }
    ends[axis] =
        logic_or_cases(logic_and_right(logic_assume(hk)), bs[0], bs[1]);
  }
  Theorem backward =
      set_subset_intro(boundary, unioned,
                       logic_curry(logic_or_cases(choices, ends[0], ends[1])));
  Theorem result = topology_equal_chain(
      imageEq, fol_rewrite(bool_implications_conjoin(forward, backward),
                           set_extensionality(unioned, boundary)));
  fol_operators_end(folds, 8);
  subarc_end(&scope);
  return result;
}
