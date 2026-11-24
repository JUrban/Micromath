#include "definitions/jordan/terminal-tails.h"
/* Reversal reverses weak or strict order. All arithmetic is totalized; the
 * normalization of individual real parameters is used only at the caller. */
static Theorem lc_reverse_order(Symbol a, Symbol b, Theorem order,
                                bool strict) {
  Symbol neg = require_real_neg(topology_state),
         sub = require_real_sub(topology_state),
         rev = require_unit_reverse(topology_state),
         op = strict ? require_real_less(topology_state)
                     : require_real_le(topology_state),
         na = unary(neg, a), nb = unary(neg, b);
  Theorem reversed = strict ? topology_strict_negation(a, b, order)
                            : real_order_negated(topology_state, a, b, order);
  reversed =
      strict ? topology_strict_add(nb, na, boolean.True, reversed)
             : real_order_add(topology_state, nb, na, boolean.True, reversed);
  Symbol args[] = {b, a};
  Theorem sides[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol v = args[i];
    sides[i] =
        topology_chain(real_equation(topology_state, "real-add-comm",
                                     unary(neg, v), boolean.True),
                       proof_symm(topology_opened(sub, boolean.True, v)));
    sides[i] = topology_chain(sides[i], proof_symm(topology_opened(rev, v, v)));
  }
  return fol_rewrite(reversed, proof_congruence(op, sides[0], sides[1]));
}
static Theorem lc_fixed(Symbol t, Theorem real) {
  return fol_apply_bounded(
      logic_from_truth(get_thm(real)->x,
                       real_truth(topology_state, "real-normalize", t, t)),
      real, NULL);
}
static Theorem last_contact_restriction(void) {
  const char *deps[] = {"closed-real-first-contact",
                        "continuous-reversed",
                        "reversed-endpoints",
                        "reversed-image",
                        "reversed-value",
                        "reverse-range",
                        "reverse-valid",
                        "reverse-involution",
                        "arc-subarc",
                        "subarc-endpoints",
                        "subarc-image",
                        "subarc-contained",
                        "curve-endpoints"};
  fc_prepare(deps, sizeof deps / sizeof *deps);
  require_real_theorem(topology_state, real_challenge("real-le-antisymmetric"));
  FCScopes scopes;
  fc_begin(&scopes);
  FolOperator ops[] = {{require_last_contact_parameter(topology_state), 0, 2},
                       {require_last_contact_arc(topology_state), 0, 2},
                       {require_terminal_contact(topology_state), 0, 2},
                       {require_unit_reverse(topology_state), 0, 1},
                       {sets.Disjoint, 0, 2}};
  FolFold folds[5];
  fol_operators_begin(folds, 5, ops);
  ThmBody law = fc_law("last-contact-restriction");
  Symbol g = law.x, f = X, k = Y, rev = require_unit_reverse(topology_state),
         r = unary(require_reversed_curve(topology_state), f),
         s = fc_parameter(r, k),
         t = term(require_last_contact_parameter(topology_state), f, k),
         h = term(require_last_contact_arc(topology_state), f, k),
         hi = unary(require_curve_image(topology_state), h),
         unit = require_real_unit_interval(topology_state),
         point = fc_value(f, t),
         domain = term(require_real_interval(topology_state), t, boolean.True),
         at = require_graph_apply(topology_state);
  Theorem given = logic_assume(g), arc = logic_and_left(given),
          rest = logic_and_right(given), closed = logic_and_left(rest),
          conditions = logic_and_right(rest);
  Theorem cont = logic_and_left(fol_rewrite(
              arc, topology_opened(require_plane_arc(topology_state), f, f))),
          rc = topology_implication("continuous-reversed", f, f, cont);
  Theorem rend =
      logic_from_truth(g, topology_truth("reversed-endpoints", f, f));
  Theorem outside = fol_eq_rewrite_bounded(
      logic_and_left(conditions),
      fol_object_congruence(
          logic_eq_symmetry(logic_and_left(rend)),
          unary(boolean.Not, set_in(context.Bvar0, ctx_lift(k)))),
      NULL);
  Theorem ri = topology_exact_truth(topology_truth("reversed-image", f, f));
  Theorem meets = fol_rewrite_reverse(
      logic_and_right(conditions),
      proof_diagonal_congruence(
          boolean.Not, proof_congruence(sets.Disjoint, ri, proof_refl(k))));
  proof_profile_enter("last contact parameter reflection");
  Theorem first = topology_implication(
      "closed-real-first-contact", r, k,
      bool_implications_conjoin(
          rc, bool_implications_conjoin(
                  closed, bool_implications_conjoin(outside, meets))));
  Theorem least = logic_and_left(first), data = logic_and_right(first),
          sm = logic_and_left(data),
          positive = logic_and_left(logic_and_right(data)),
          hit = logic_and_right(logic_and_right(data));
  Theorem td =
      topology_opened(require_last_contact_parameter(topology_state), f, k);
  /* The definition may retain the raw unary application reversedCurve(X,X).
   * Its defining equation, unlike the normalized unary law, still names that
   * application. Prove the alias equality once instead of unfolding reversal.
   */
  ThmBody reverseBody = topology_application(get_thm(td)->f, rev);
  ThmBody parameterBody = topology_application(
      reverseBody.x, require_first_contact_parameter(topology_state));
  Theorem unaryReverse =
      proof_equation(theory_node(parameterBody.x).definition);
  Theorem firstAlias =
      proof_congruence(require_first_contact_parameter(topology_state),
                       unaryReverse, proof_refl(k));
  td = topology_chain(td, proof_diagonal_congruence(rev, firstAlias));
  Theorem tm = topology_implication("reverse-range", s, s, sm);
  tm = fol_rewrite(tm,
                   proof_congruence(sets.In, proof_symm(td), proof_refl(unit)));
  Theorem tr = subarc_real(t, tm), sr = subarc_real(s, sm);
  Theorem below = lc_reverse_order(boolean.False, s, positive, true);
  Theorem zero =
      topology_chain(topology_opened(rev, boolean.False, boolean.False),
                     real_subtract_zero(topology_state, boolean.True));
  zero = topology_chain(zero, real_one_normalized(topology_state));
  below = fol_rewrite(below, proof_congruence(require_real_less(topology_state),
                                              proof_symm(td), zero));
  Theorem value = topology_implication("reversed-value", f, s, sr);
  value = topology_equal_chain(
      value, topology_exact_under(
                 g, proof_congruence(at, proof_refl(f), proof_symm(td))));
  hit = fc_member_value(hit, value, k);
  Theorem lower = logic_and_right(logic_and_right(
      fol_rewrite(least, topology_opened(require_real_least(topology_state), s,
                                         fc_parameters(r, k)))));
  proof_profile_leave();
  proof_profile_enter("last contact terminal restriction");
  Symbol env = term(boolean.Pair, t, boolean.True);
  Theorem hd = topology_opened(require_last_contact_arc(topology_state), f, k),
          one = subarc_unit_endpoint(boolean.True, g);
  Theorem harc = topology_implication(
      "arc-subarc", f, env,
      bool_implications_conjoin(
          arc, bool_implications_conjoin(
                   bool_implications_conjoin(tm, one),
                   logic_or_intro(
                       below,
                       term(require_real_less(topology_state), boolean.True, t),
                       false))));
  harc =
      fol_rewrite(harc, proof_diagonal_congruence(
                            require_plane_arc(topology_state), proof_symm(hd)));
  Theorem ends = topology_implication(
              "subarc-endpoints", f, env,
              bool_implications_conjoin(tr,
                                        subarc_real_constant(boolean.True, g))),
          endpoint[2];
  for (unsigned i = 0; i < 2; ++i)
    endpoint[i] = topology_equal_chain(
        topology_exact_under(
            g, proof_congruence(at, hd,
                                proof_refl(i ? boolean.True : boolean.False))),
        i ? logic_and_right(ends) : logic_and_left(ends));
  Theorem contained = topology_implication("subarc-contained", f, env,
                                           bool_implications_conjoin(tm, one));
  contained = fol_rewrite(
      contained,
      proof_congruence(
          sets.Subset,
          proof_diagonal_congruence(require_curve_image(topology_state),
                                    proof_symm(hd)),
          proof_refl(unary(require_curve_image(topology_state), f))));
  Theorem image = topology_equal_chain(
      topology_exact_under(g, proof_diagonal_congruence(
                                  require_curve_image(topology_state), hd)),
      subarc_ordered_image(f, t, boolean.True, below));
  Theorem domainSub = subarc_interval_unit_subset(t, boolean.True, tm, one);
  Symbol meet = set_intersect2(hi, k), single = set_singleton(point),
         p = set_subset_witness(meet, single),
         local = term(boolean.And, g, set_in(p, meet));
  Theorem both = fol_rewrite(logic_and_right(logic_assume(local)),
                             set_intersection_membership(p, hi, k));
  Theorem im =
      fc_member_set(logic_and_left(both), p, logic_weaken(local, image));
  Theorem ex = fol_rewrite(im, curve_image_member(p, f, domain));
  Symbol u = fol_witness(get_thm(ex)->y, true), ru = unary(rev, u);
  Theorem pre = fol_exists_eliminate(ex), um = logic_and_left(pre),
          pv = logic_and_right(pre),
          ub = fol_rewrite(um, topology_interval_member(u, t, boolean.True));
  Theorem ur = logic_and_left(ub),
          uunit = topology_subset_member(u, domain, unit,
                                         logic_weaken(local, domainSub), um),
          uhit = fc_member_value(logic_and_right(both), pv, k);
  Theorem rum = topology_implication("reverse-range", u, u, uunit);
  Theorem rr = logic_from_truth(local, topology_truth("reverse-valid", u, u));
  Theorem invol = topology_equal_chain(
      logic_from_truth(local, topology_truth("reverse-involution", u, u)),
      lc_fixed(u, ur));
  Theorem reverseValue = topology_implication("reversed-value", f, ru, rr);
  reverseValue = topology_equal_chain(
      reverseValue, topology_guarded_argument(at, invol, f, true));
  Theorem rhit = fc_member_value(uhit, logic_eq_symmetry(reverseValue), k);
  Theorem contact = fol_rewrite_reverse(bool_implications_conjoin(rum, rhit),
                                        fc_member(ru, r, k));
  Theorem order = fol_apply_bounded(
      fol_all_eliminate(logic_weaken(local, lower), ru), contact, NULL);
  order = lc_reverse_order(s, ru, order, false);
  order = fol_eq_rewrite_bounded(
      order,
      topology_guarded_argument(require_real_le(topology_state), invol,
                                unary(rev, s), false),
      NULL);
  order = fol_rewrite(order, proof_congruence(require_real_le(topology_state),
                                              proof_refl(u), proof_symm(td)));
  Theorem equal = subarc_antisymmetric(u, t, ur, logic_weaken(local, tr), order,
                                       logic_and_left(logic_and_right(ub)));
  equal =
      topology_equal_chain(pv, topology_guarded_argument(at, equal, f, true));
  Theorem bound =
      set_subset_intro(meet, single,
                       logic_curry(fol_rewrite_reverse(
                           equal, set_singleton_membership(p, point))));
  Theorem ep = logic_from_truth(g, topology_truth("curve-endpoints", h, h));
  Theorem pointOn = fc_member_value(logic_and_left(ep), endpoint[0], hi);
  Theorem pointMeet =
      fol_rewrite_reverse(bool_implications_conjoin(pointOn, hit),
                          set_intersection_membership(point, hi, k));
  Theorem exact =
      bool_implication_transitive(bool_implications_conjoin(bound, pointMeet),
                                  set_singleton_upper_equal(meet, point));
  Theorem result = bool_implications_conjoin(
      bool_implications_conjoin(tm, below),
      bool_implications_conjoin(
          harc, bool_implications_conjoin(
                    bool_implications_conjoin(endpoint[0], endpoint[1]),
                    bool_implications_conjoin(
                        hit, bool_implications_conjoin(contained, exact)))));
  result = fol_rewrite_reverse(
      result, topology_opened(require_terminal_contact(topology_state), f, k));
  proof_profile_leave();
  fol_operators_end(folds, 5);
  fc_end(&scopes);
  return result;
}
