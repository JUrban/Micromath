#include "definitions/jordan/access-splitting.h"
#include "definitions/jordan/arc-surgery.h"
/* Named geometric operations stay folded; scalar interval calculations opt out
 * of the constant fold, restoring it before quantified prefix elimination. */
static Theorem ps_private_split(void) {
  const char *deps[] = {"arc-outside-after", "arc-split-interior",
                        "arc-reversed",      "reversed-endpoints",
                        "reversed-image",    "subarc-image"};
  ac_prepare(deps, 6);
  ACScopes scopes;
  ac_begin(&scopes);
  FolOperator ops[] = {{require_private_terminal_tail(topology_state), 0, 2},
                       {require_terminal_contact(topology_state), 0, 2},
                       {require_last_contact_parameter(topology_state), 0, 2},
                       {require_last_contact_arc(topology_state), 0, 2},
                       {require_private_access_split(topology_state), 0, 2},
                       {require_plane_closed(topology_state), 0, 1},
                       {sets.Disjoint, 0, 2}};
  FolFold folds[7];
  fol_operators_begin(folds, 7, ops);
  FolFold unitFold;
  ThmBody law = ac_law("private-access-split");
  Symbol g = law.x, e = boolean.P0, k = boolean.P1, q = Y,
         unit = require_real_unit_interval(topology_state),
         t = term(require_last_contact_parameter(topology_state), e, k),
         tail = term(require_last_contact_arc(topology_state), e, k),
         ti = ac_image(tail), ei = ac_image(e), u = ac_value(e, t);
  Theorem given = logic_assume(g), arc = logic_and_left(given),
          rest = logic_and_right(given), prefix = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem closed = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem endHit = logic_and_left(rest), priv = logic_and_right(rest);
  priv = fol_rewrite(
      priv,
      topology_opened(require_private_terminal_tail(topology_state), X, q));
  Theorem data = fol_rewrite(
      logic_and_left(priv),
      topology_opened(require_terminal_contact(topology_state), e, k));
  Theorem tm = logic_and_left(logic_and_left(data)),
          t1 = logic_and_right(logic_and_left(data));
  rest = logic_and_right(logic_and_right(logic_and_right(data)));
  Theorem exact = logic_and_right(logic_and_right(rest));
  Theorem outside = logic_and_right(
      fol_rewrite(logic_and_right(priv), topology_complement_member(u, q)));
  proof_profile_enter("private split interior parameter");
  Theorem ex = topology_implication(
      "arc-outside-after", e, ac_pair(t, q),
      af_both(arc, af_both(tm, af_both(t1, af_both(closed, af_both(outside,
                                                                   endHit))))));
  Symbol v = fol_witness(get_thm(ex)->y, true);
  data = fol_exists_eliminate(ex);
  Theorem vm = logic_and_left(data),
          orders = logic_and_left(logic_and_right(data)),
          noQ = logic_and_right(logic_and_right(data)),
          tv = logic_and_left(orders), v1 = logic_and_right(orders);
  fol_unfold_begin(&unitFold, unit);
  Theorem tb = logic_and_right(fol_rewrite(tm, subarc_unit_member(t))),
          v0 =
              topology_weak_strict(boolean.False, t, v, logic_and_left(tb), tv);
  Theorem vn0 = fol_rewrite(
              topology_strict_unequal(boolean.False, v, v0),
              proof_diagonal_congruence(boolean.Not,
                                        eq_symmetric_values(boolean.False, v))),
          vn1 = topology_strict_unequal(v, boolean.True, v1);
  Theorem split = topology_implication(
      "arc-split-interior", e, v, af_both(arc, af_both(vm, af_both(vn0, vn1))));
  Theorem oldArcs = logic_and_left(split);
  rest = logic_and_right(split);
  Theorem oldEnds = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem oldSub = logic_and_left(rest),
          oldExact = logic_and_right(logic_and_right(rest));
  Symbol old[2] = {term(require_subarc(topology_state), e,
                        ac_pair(v, boolean.False)),
                   term(require_subarc(topology_state), e,
                        ac_pair(v, boolean.True))},
         c[2], im[2],
         domain[2] = {
             term(require_real_interval(topology_state), boolean.False, v),
             term(require_real_interval(topology_state), v, boolean.True)};
  Theorem arcs[2], ends[2], sub[2], image[2], aliases[2], units[2];
  Theorem low = topology_strict_to_weak(boolean.False, v, v0),
          notBelow = fol_rewrite(
              low, proof_symm(proof_equation_symm(proof_instantiate(
                       boolean.involution,
                       term(require_real_le(topology_state), boolean.False, v),
                       Y))));
  notBelow = fol_rewrite_reverse(
      notBelow,
      proof_diagonal_congruence(
          boolean.Not, topology_opened(require_real_less(topology_state), v,
                                       boolean.False)));
  for (unsigned i = 0; i < 2; ++i) {
    c[i] = unary(require_reversed_curve(topology_state), old[i]);
    im[i] = ac_image(c[i]);
    arcs[i] = topology_implication("arc-reversed", old[i], old[i],
                                   i ? logic_and_right(oldArcs)
                                     : logic_and_left(oldArcs));
    Theorem reversed = logic_from_truth(
                g, topology_truth("reversed-endpoints", old[i], old[i])),
            prior = i ? logic_and_right(oldEnds) : logic_and_left(oldEnds);
    ends[i] = af_both(
        topology_equal_chain(logic_and_left(reversed), logic_and_right(prior)),
        topology_equal_chain(logic_and_right(reversed), logic_and_left(prior)));
    aliases[i] =
        topology_exact_truth(topology_truth("reversed-image", old[i], old[i]));
    sub[i] = fol_rewrite(
        i ? logic_and_right(oldSub) : logic_and_left(oldSub),
        proof_congruence(sets.Subset, proof_symm(aliases[i]), proof_refl(ei)));
    image[i] = topology_equal_chain(
        topology_exact_under(g, aliases[i]),
        subarc_selected_image(e, v, i ? boolean.True : boolean.False,
                              i ? v1 : notBelow, i));
    units[i] = subarc_interval_unit_subset(
        i ? v : boolean.False, i ? boolean.True : v,
        i ? vm : subarc_unit_endpoint(boolean.False, g),
        i ? subarc_unit_endpoint(boolean.True, g) : vm);
  }
  Theorem same = fol_rewrite(
      oldExact,
      proof_congruence(equality_axioms.Eq,
                       proof_congruence(require_intersection(topology_state),
                                        proof_symm(aliases[0]),
                                        proof_symm(aliases[1])),
                       proof_refl(set_singleton(ac_value(e, v)))));
  proof_profile_leave();
  proof_profile_enter("private suffix avoids the old contact");
  Symbol interval =
             term(require_real_interval(topology_state), t, boolean.True),
         z = set_subset_witness(domain[1], interval),
         local = term(boolean.And, g, set_in(z, domain[1]));
  Theorem zb = fol_rewrite(logic_and_right(logic_assume(local)),
                           topology_interval_member(z, v, boolean.True)),
          zrest = logic_and_right(zb);
  Theorem tz = topology_transitive(
      t, v, z, topology_strict_to_weak(t, v, logic_weaken(local, tv)),
      logic_and_left(zrest));
  Theorem target = fol_rewrite_reverse(
      af_both(logic_and_left(zb), af_both(tz, logic_and_right(zrest))),
      topology_interval_member(z, t, boolean.True));
  Theorem intervalSub =
      set_subset_intro(domain[1], interval, logic_curry(target));
  Theorem hImage = topology_equal_chain(
      topology_exact_under(
          g,
          proof_diagonal_congruence(
              require_curve_image(topology_state),
              topology_opened(require_last_contact_arc(topology_state), e, k))),
      subarc_ordered_image(e, t, boolean.True, t1));
  Theorem suffixSub =
      topology_curve_image_monotone(e, domain[1], interval, intervalSub);
  suffixSub = fol_eq_rewrite_bounded(
      suffixSub,
      topology_guarded_argument(
          sets.Subset, logic_eq_symmetry(image[1]),
          term(require_curve_image_on(topology_state), e, interval), false),
      NULL);
  suffixSub = fol_eq_rewrite_bounded(
      suffixSub,
      topology_guarded_argument(sets.Subset, logic_eq_symmetry(hImage), im[1],
                                true),
      NULL);
  local = term(boolean.And, g, set_in(u, im[1]));
  Theorem inImage = ac_member_set(logic_and_right(logic_assume(local)), u,
                                  logic_weaken(local, image[1]));
  ex = fol_rewrite(inImage, curve_image_member(u, e, domain[1]));
  z = fol_witness(get_thm(ex)->y, true);
  data = fol_exists_eliminate(ex);
  Theorem zm = logic_and_left(data), value = logic_and_right(data),
          zu = topology_subset_member(z, domain[1], unit,
                                      logic_weaken(local, units[1]), zm);
  Theorem inject = logic_and_right(fol_rewrite(
      arc, topology_opened(require_plane_arc(topology_state), e, e)));
  Theorem equal = subarc_inject(e, unit, t, z, logic_weaken(local, inject),
                                logic_weaken(local, tm), zu, value);
  Theorem bound = logic_and_left(logic_and_right(
      fol_rewrite(zm, topology_interval_member(z, v, boolean.True))));
  bound = fol_eq_rewrite_bounded(
      bound,
      topology_guarded_argument(require_real_le(topology_state),
                                logic_eq_symmetry(equal), v, true),
      NULL);
  Theorem noBack =
      fol_rewrite(logic_weaken(local, tv),
                  topology_opened(require_real_less(topology_state), t, v));
  Theorem absent = topology_negate_after_contradiction(
      logic_contradiction(bound, noBack, boolean.False));
  Theorem meetSub = bool_implication_transitive(
      af_both(logic_from_truth(g, set_subset_reflexive(k)), suffixSub),
      set_intersection_monotone(k, im[1], k, ti));
  Theorem exactSwap = topology_equal_chain(
      topology_exact_under(g, set_lattice_commutative(false, k, ti)), exact);
  meetSub = fol_eq_rewrite_bounded(
      meetSub,
      topology_guarded_argument(sets.Subset, exactSwap,
                                set_intersect2(k, im[1]), true),
      NULL);
  Theorem suffixDis = bool_implication_transitive(
      af_both(meetSub, absent), set_disjoint_point(k, im[1], u));
  suffixDis = fol_rewrite(suffixDis, set_disjoint_symmetric(k, im[1]));
  /* Prefix elimination has a quantified unit-interval premise: keep its
   * constant interface folded after scalar calculations are finished. */
  fol_fold_end(&unitFold);
  proof_profile_leave();
  proof_profile_enter("outside prefix and split record");
  Theorem disDef = set_disjoint_definition(im[0], q);
  Symbol all = get_thm(disDef)->f, p = fol_witness(all, false);
  local = term(boolean.And, g, set_in(p, im[0]));
  Theorem member = ac_member_set(logic_and_right(logic_assume(local)), p,
                                 logic_weaken(local, image[0]));
  ex = fol_rewrite(member, curve_image_member(p, e, domain[0]));
  z = fol_witness(get_thm(ex)->y, true);
  data = fol_exists_eliminate(ex);
  zm = logic_and_left(data);
  value = logic_and_right(data);
  zu = topology_subset_member(z, domain[0], unit, logic_weaken(local, units[0]),
                              zm);
  bound = logic_and_right(logic_and_right(
      fol_rewrite(zm, topology_interval_member(z, boolean.False, v))));
  Theorem prefixAll = fol_rewrite(
      logic_weaken(local, prefix),
      topology_opened(require_curve_outside_prefix(topology_state), e, q));
  Theorem no =
      fol_apply_bounded(fol_all_eliminate(prefixAll, ac_pair(z, v)),
                        af_both(af_both(zu, logic_weaken(local, vm)),
                                af_both(bound, logic_weaken(local, noQ))),
                        NULL);
  no = fol_eq_rewrite_bounded(
      no,
      fol_predicate_congruence(
          logic_eq_symmetry(value),
          unary(boolean.Not, set_in(context.Bvar0, ctx_lift(q)))),
      NULL);
  Theorem prefixDis =
      fol_rewrite_reverse(fol_all_intro(all, logic_curry(no)), disDef);
  Theorem record = fol_rewrite_reverse(
      af_both(af_both(arcs[0], arcs[1]),
              af_both(af_both(ends[0], ends[1]),
                      af_both(af_both(sub[0], sub[1]),
                              af_both(af_both(prefixDis, suffixDis), same)))),
      topology_opened(require_private_access_split(topology_state),
                      ac_pair(e, v), ac_pair(k, q)));
  Theorem result =
      fol_exists_intro(law.y, v, af_both(vm, af_both(orders, record)));
  proof_profile_leave();
  fol_operators_end(folds, 7);
  ac_end(&scopes);
  return result;
}
