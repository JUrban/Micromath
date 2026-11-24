#include "definitions/jordan/access-splitting.h"
/* An interior point of the first-contact restriction gives an original
 * parameter by the exact subarc image. This avoids affine reparameterization.
 */
static Theorem arc_outside_after(void) {
  const char *deps[] = {"arc-subarc",      "subarc-endpoints",
                        "subarc-image",    "first-contact-restriction",
                        "curve-endpoints", "unit-midpoint"};
  fc_prepare(deps, 6);
  FCScopes scopes;
  fc_begin(&scopes);
  FolFold firstFold;
  FolOperator firstOp = {require_first_contact_arc(topology_state), 0, 2};
  fol_operators_begin(&firstFold, 1, &firstOp);
  ThmBody law = fc_law("arc-outside-after");
  Symbol g = law.x, f = X, t = unary(boolean.P0, Y), q = unary(boolean.P1, Y),
         unit = require_real_unit_interval(topology_state),
         interval =
             term(require_real_interval(topology_state), t, boolean.True),
         h = term(require_subarc(topology_state), f,
                  term(boolean.Pair, t, boolean.True)),
         hi = unary(require_curve_image(topology_state), h),
         j = term(require_first_contact_arc(topology_state), h, q),
         ji = unary(require_curve_image(topology_state), j),
         at = require_graph_apply(topology_state);
  Theorem given = logic_assume(g), arc = logic_and_left(given),
          rest = logic_and_right(given), tm = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem t1 = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem closed = logic_and_left(rest),
          avoid = logic_and_left(logic_and_right(rest)),
          endHit = logic_and_right(logic_and_right(rest));
  proof_profile_enter("outside suffix first contact");
  Theorem one = subarc_unit_endpoint(boolean.True, g), tr = subarc_real(t, tm);
  Theorem harc = topology_implication(
      "arc-subarc", f, term(boolean.Pair, t, boolean.True),
      bool_implications_conjoin(
          arc,
          bool_implications_conjoin(
              bool_implications_conjoin(tm, one),
              logic_or_intro(
                  t1, term(require_real_less(topology_state), boolean.True, t),
                  false))));
  Theorem ends = topology_implication(
      "subarc-endpoints", f, term(boolean.Pair, t, boolean.True),
      bool_implications_conjoin(tr, subarc_real_constant(boolean.True, g)));
  Theorem startNo = fol_eq_rewrite_bounded(
      avoid,
      fol_object_congruence(
          logic_eq_symmetry(logic_and_left(ends)),
          unary(boolean.Not, set_in(context.Bvar0, ctx_lift(q)))),
      NULL);
  Theorem endOn =
      fc_member_value(endHit, logic_eq_symmetry(logic_and_right(ends)), q);
  Theorem he = logic_from_truth(g, topology_truth("curve-endpoints", h, h));
  Symbol bad = term(boolean.And, g, set_disjoint(hi, q));
  Theorem absent = set_disjoint_member(hi, q, fc_value(h, boolean.True),
                                       logic_and_right(logic_assume(bad)),
                                       logic_weaken(bad, logic_and_right(he)));
  Theorem meets = topology_negate_after_contradiction(
      logic_contradiction(logic_weaken(bad, endOn), absent, boolean.False));
  Theorem first = topology_implication(
      "first-contact-restriction", h, q,
      bool_implications_conjoin(
          harc, bool_implications_conjoin(
                    closed, bool_implications_conjoin(startNo, meets))));
  Theorem jarc = logic_and_left(first);
  rest = logic_and_right(first);
  Theorem start = logic_and_left(rest);
  rest = logic_and_right(rest);
  rest = logic_and_right(rest);
  Theorem sub = logic_and_left(rest),
          earlier = logic_and_right(logic_and_right(rest));
  Theorem mid = logic_from_truth(g, topology_truth("unit-midpoint", X, Y)),
          mr = logic_and_left(mid), ml = logic_and_left(logic_and_right(mid)),
          mu = logic_and_left(logic_and_right(logic_and_right(mid)));
  Symbol m = topology_application(get_thm(mr)->y, require_real(topology_state))
                 .x,
         p = fc_value(j, m);
  Theorem mm =
      subarc_unit_intro(m, mr, topology_strict_to_weak(boolean.False, m, ml),
                        topology_strict_to_weak(m, boolean.True, mu));
  Theorem mh = subarc_half_intro(
      m, mr, topology_strict_to_weak(boolean.False, m, ml), mu);
  FolFold halfFold;
  FolOperator halfOp = {require_real_half_unit_interval(topology_state), 0, 0};
  fol_operators_begin(&halfFold, 1, &halfOp);
  Theorem outside = fol_apply_bounded(fol_all_eliminate(earlier, m), mh, NULL);
  Theorem memberDef = curve_image_member(p, j, unit);
  Theorem pOn = fol_rewrite_reverse(
      fol_exists_intro(get_thm(memberDef)->f, m,
                       bool_implications_conjoin(
                           mm, topology_exact_under(g, proof_refl(p)))),
      memberDef);
  pOn = fol_rewrite(pOn, proof_congruence(sets.In, proof_refl(p),
                                          proof_symm(fc_image_unit(j))));
  pOn = topology_subset_member(p, ji, hi, sub, pOn);
  /* The midpoint cannot be the first point: use injectivity only once. */
  bad = term(boolean.And, g, eq_value(p, fc_value(f, t)));
  Theorem origin = topology_equal_chain(start, logic_and_left(ends));
  Theorem same =
      topology_equal_chain(logic_and_right(logic_assume(bad)),
                           logic_eq_symmetry(logic_weaken(bad, origin)));
  Theorem inject = logic_and_right(fol_rewrite(
      jarc, topology_opened(require_plane_arc(topology_state), j, j)));
  same = subarc_inject(j, unit, m, boolean.False, logic_weaken(bad, inject),
                       logic_weaken(bad, mm),
                       subarc_unit_endpoint(boolean.False, bad), same);
  Theorem mne =
      fol_rewrite(topology_strict_unequal(boolean.False, m, ml),
                  proof_diagonal_congruence(
                      boolean.Not, eq_symmetric_values(boolean.False, m)));
  Theorem pneq = topology_negate_after_contradiction(
      logic_contradiction(same, logic_weaken(bad, mne), boolean.False));
  proof_profile_leave();
  proof_profile_enter("outside point original parameter");
  Theorem image = subarc_ordered_image(f, t, boolean.True, t1);
  Theorem pm = fc_member_set(pOn, p, image);
  Theorem ex = fol_rewrite(pm, curve_image_member(p, f, interval));
  Symbol v = fol_witness(get_thm(ex)->y, true);
  Theorem data = fol_exists_eliminate(ex), vm = logic_and_left(data),
          pv = logic_and_right(data),
          bounds =
              fol_rewrite(vm, topology_interval_member(v, t, boolean.True));
  Theorem vr = logic_and_left(bounds), weak = logic_and_right(bounds);
  Theorem vu = topology_subset_member(
      v, interval, unit, subarc_interval_unit_subset(t, boolean.True, tm, one),
      vm);
  Theorem no = fol_eq_rewrite_bounded(
      outside,
      fol_object_congruence(
          pv, unary(boolean.Not, set_in(context.Bvar0, ctx_lift(q)))),
      NULL);
  bad = term(boolean.And, g, eq_value(t, v));
  same = topology_equal_chain(
      logic_weaken(bad, pv),
      topology_guarded_argument(
          at, logic_eq_symmetry(logic_and_right(logic_assume(bad))), f, true));
  Theorem tvne = topology_negate_after_contradiction(
      logic_contradiction(same, logic_weaken(bad, pneq), boolean.False));
  Theorem tv =
      subarc_strict_from_unequal(t, v, tr, vr, logic_and_left(weak), tvne);
  bad = term(boolean.And, g, eq_value(v, boolean.True));
  Theorem value = topology_guarded_argument(
      at, logic_eq_symmetry(logic_and_right(logic_assume(bad))), f, true);
  Theorem hit = fc_member_value(logic_weaken(bad, endHit), value, q);
  Theorem vne = topology_negate_after_contradiction(
      logic_contradiction(hit, logic_weaken(bad, no), boolean.False));
  Theorem v1 = subarc_strict_from_unequal(v, boolean.True, vr,
                                          subarc_real_constant(boolean.True, g),
                                          logic_and_right(weak), vne);
  FolFold unitFold;
  FolOperator unitOp = {unit, 0, 0};
  fol_operators_begin(&unitFold, 1, &unitOp);
  Theorem result = fol_exists_intro(
      law.y, v,
      bool_implications_conjoin(
          vu,
          bool_implications_conjoin(bool_implications_conjoin(tv, v1), no)));
  proof_profile_leave();
  fol_operators_end(&unitFold, 1);
  fol_operators_end(&halfFold, 1);
  fol_operators_end(&firstFold, 1);
  fc_end(&scopes);
  return result;
}
