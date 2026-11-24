/* Repeated finite incidence uses cached leaf facts and library union recipes.
 */
static Theorem nw_sub_disjoint(Symbol a, Symbol b, Symbol x, Symbol y,
                               Theorem disjoint, Theorem ax, Theorem by) {
  Theorem t = bool_implication_transitive(
      bool_implications_conjoin(disjoint, by), set_disjoint_subset(a, b, y));
  t = fol_rewrite(t, set_disjoint_symmetric(a, y));
  t = bool_implication_transitive(bool_implications_conjoin(t, ax),
                                  set_disjoint_subset(y, a, x));
  return fol_rewrite(t, set_disjoint_symmetric(y, x));
}
static Theorem nw_union_disjoint(Symbol a, Symbol b, Symbol c, Theorem ac,
                                 Theorem bc) {
  return bool_implication_transitive(bool_implications_conjoin(ac, bc),
                                     set_disjoint_union(a, b, c));
}
static Theorem nw_union_absent(Symbol z, Symbol a, Symbol b, Theorem na,
                               Theorem nb) {
  Symbol atoms[] = {set_in(z, a), set_in(z, b)};
  Theorem demorgan = boolean_equation(
      term(boolean.And, unary(boolean.Not, atoms[0]),
           unary(boolean.Not, atoms[1])),
      unary(boolean.Not, term(boolean.Or, atoms[0], atoms[1])), 2, atoms);
  return fol_rewrite_reverse(
      fol_rewrite(bool_implications_conjoin(na, nb), demorgan),
      proof_diagonal_congruence(boolean.Not, set_union2_membership(z, a, b)));
}
static Theorem nw_union_connected(Symbol a, Symbol b, Symbol z, Theorem ca,
                                  Theorem cb, Theorem ma, Theorem mb) {
  Symbol meet = term(require_intersection(topology_state), a, b);
  Theorem common = fol_rewrite_reverse(bool_implications_conjoin(ma, mb),
                                       set_intersection_membership(z, a, b)),
          nonempty = set_member_nonempty(meet, z, common);
  return topology_implication(
      "connected-union", a, b,
      bool_implications_conjoin(bool_implications_conjoin(ca, cb), nonempty));
}
static Theorem nw_exact_meet(Symbol a, Symbol b, Symbol p, Theorem bound,
                             Theorem ma, Theorem mb) {
  Symbol meet = term(require_intersection(topology_state), a, b);
  Theorem common = fol_rewrite_reverse(bool_implications_conjoin(ma, mb),
                                       set_intersection_membership(p, a, b));
  return bool_implication_transitive(bool_implications_conjoin(bound, common),
                                     set_singleton_upper_equal(meet, p));
}
static Theorem nw_disjoint_excluding_point(Symbol a, Symbol b, Symbol p,
                                            Theorem bound, Theorem absent) {
  return bool_implication_transitive(bool_implications_conjoin(bound, absent),
                                    set_disjoint_point(a, b, p));
}
/* Transport a full-fan intersection bound to any two contained pieces. */
static Theorem nw_fan_bound(Symbol geometry, Symbol a, Symbol b, Symbol x,
                            Symbol y, Theorem separated, Theorem ax,
                            Theorem by) {
  Symbol fullA = term(require_square_fan_trace(topology_state), geometry, a),
         fullB = term(require_square_fan_trace(topology_state), geometry, b),
         p = unary(boolean.P0, geometry),
         meet = term(require_intersection(topology_state), x, y),
         single = set_singleton(p), z = set_subset_witness(meet, single),
         g = get_thm(separated)->x, h = term(boolean.And, g, set_in(z, meet));
  Theorem all = fol_rewrite(
              separated,
              topology_opened(require_square_fan_separated(topology_state),
                              geometry, term(boolean.Pair, a, b))),
          parts = fol_rewrite(logic_and_right(logic_assume(h)),
                              set_intersection_membership(z, x, y)),
          ma = topology_subset_member(z, x, fullA, logic_weaken(h, ax),
                                      logic_and_left(parts)),
          mb = topology_subset_member(z, y, fullB, logic_weaken(h, by),
                                      logic_and_right(parts)),
          equal = fol_apply_bounded(fol_all_eliminate(logic_weaken(h, all), z),
                                    bool_implications_conjoin(ma, mb), NULL);
  return set_subset_intro(
      meet, single,
      logic_curry(fol_rewrite_reverse(equal, set_singleton_membership(z, p))));
}
