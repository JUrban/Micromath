/* Strict finite inclusion, without rebuilding a bijection or counting the
 * whole difference. One missing point and ordinal inclusion suffice. */
static Theorem finite_order_member(Symbol p, Symbol a, Symbol b, Theorem sub, Theorem member) {
  Theorem law = logic_from_truth(get_thm(sub)->x, proof_equation(set_subset_eliminate(p, a, b)));
  return fol_apply_bounded(fol_apply_bounded(law, sub, NULL), member, NULL);
}
PROFILE_STATIC_PROOF(finite_proper_subset_cardinality, (void), ()) {
  FolFold fold;
  fol_fold_begin(&fold, require_cardinality(state));
  Symbol g = and(is_finite(Y), and(set_subset(X, Y), not(eq_value(X, Y)))),
         h = and(g, set_subset(Y, X));
  Theorem given = logic_assume(g), finite = logic_and_left(given), rest = logic_and_right(given),
          sub = logic_and_left(rest), different = logic_and_right(rest),
          same = fol_rewrite(
              bool_implications_conjoin(logic_weaken(h, sub), logic_and_right(logic_assume(h))),
              set_extensionality(X, Y)),
          noSub = refute_last(same, logic_weaken(h, different));
  Symbol p = set_subset_witness(Y, X);
  Theorem counter = set_subset_counterexample(Y, X);
  Theorem failure = fol_rewrite(noSub, proof_diagonal_congruence(boolean.Not, counter));
  Symbol atoms[] = {set_in(p, Y), set_in(p, X)};
  failure = fol_rewrite(
      failure, boolean_equation(get_thm(failure)->y, and(atoms[0], not(atoms[1])), 2, atoms));
  Theorem member = logic_and_left(failure), absent = logic_and_right(failure);
  Symbol d = set_difference(Y, set_singleton(p)), z = set_subset_witness(X, d);
  h = and(g, set_in(z, X));
  Theorem zy = finite_order_member(z, X, Y, logic_weaken(h, sub), logic_and_right(logic_assume(h)));
  Symbol bad = and(h, set_in(z, set_singleton(p)));
  Theorem eq = fol_rewrite(logic_and_right(logic_assume(bad)), set_singleton_membership(z, p)),
          px = fol_eq_rewrite_bounded(logic_weaken(bad, logic_and_right(logic_assume(h))),
                                      logic_eq_argument(sets.In, eq, X, false), NULL),
          off = refute_last(px, logic_weaken(bad, absent));
  Theorem ad = set_subset_intro(
      X, d,
      logic_curry(fol_rewrite_reverse(bool_implications_conjoin(zy, off),
                                      set_difference_membership(z, Y, set_singleton(p)))));
  Symbol fdPrem = and(is_finite(Y), set_subset(d, Y));
  Theorem fd = cardinal_fact("finite-subset", d, Y, term(boolean.Impl, fdPrem, is_finite(d)));
  fd = fol_apply_bounded(
      logic_from_truth(g, fd),
      bool_implications_conjoin(finite,
                                logic_from_truth(g, set_difference_subset(Y, set_singleton(p)))),
      NULL);
  Symbol ca = cardinality(X), cd = cardinality(d), cb = cardinality(Y),
         subPrem = and(is_finite(d), set_subset(X, d));
  Theorem fa = fol_apply_bounded(
              logic_from_truth(g, cardinal_fact("finite-subset", X, d,
                                                term(boolean.Impl, subPrem, is_finite(X)))),
              bool_implications_conjoin(fd, ad), NULL),
          sizes = fol_apply_bounded(
              logic_from_truth(g, cardinal_fact("finite-subset-cardinality", X, d,
                                                term(boolean.Impl, subPrem, set_subset(ca, cd)))),
              bool_implications_conjoin(fd, ad), NULL),
          removed = fol_apply_bounded(
              logic_from_truth(g, cardinal_fact("finite-remove-cardinality", Y, p,
                                                term(boolean.Impl, and(is_finite(Y), set_in(p, Y)),
                                                     set_in(cd, cb)))),
              bool_implications_conjoin(finite, member), NULL);
  Theorem oa = natural_ordinal(ca, fa), od = natural_ordinal(cd, fd),
          ob = natural_ordinal(cb, finite);
  Symbol order = term(boolean.Or, set_in(ca, cd), eq_value(ca, cd));
  Theorem compare =
      fol_apply_bounded(logic_from_truth(g, set_fact("ordinal-subset-order", ca, cd,
                                                     term(boolean.Impl, and(O(ca), O(cd)),
                                                          eq_value(set_subset(ca, cd), order)))),
                        bool_implications_conjoin(oa, od), NULL);
  compare = fol_eq_rewrite_bounded(sizes, compare, NULL);
  Symbol left = and(g, set_in(ca, cd)), right = and(g, eq_value(ca, cd));
  Theorem first = set_theory_transitive_member(cb, cd, ca, logic_weaken(left, logic_and_left(ob)),
                                               logic_weaken(left, removed),
                                               logic_and_right(logic_assume(left))),
          second = fol_eq_rewrite_bounded(
              logic_weaken(right, removed),
              logic_eq_argument(sets.In, logic_eq_symmetry(logic_and_right(logic_assume(right))),
                                cb, false),
              NULL),
          result = logic_or_cases(compare, first, second);
  fol_fold_end(&fold);
  return result;
}

PROFILE_STATIC_PROOF(finite_difference_decrease, (void), ()) {
  FolFold fold;fol_fold_begin(&fold,require_cardinality(state));
  Symbol f=boolean.P0,r=boolean.P1,b=unary(boolean.P0,Y),e=unary(boolean.P1,Y),
    fd=set_difference(f,b),rd=set_difference(r,b),u=set_union2(f,b),
    g=and(is_finite(f),and(set_subset(r,u),and(set_in(e,fd),not(set_in(e,r)))));
  Theorem given=logic_assume(g),finite=logic_and_left(given),rest=logic_and_right(given),sub=logic_and_left(rest);
  rest=logic_and_right(rest);Theorem member=logic_and_left(rest),absent=logic_and_right(rest);
  Symbol z=set_subset_witness(rd,fd),h=and(g,set_in(z,rd));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),set_difference_membership(z,r,b)),
    united=finite_order_member(z,r,u,logic_weaken(h,sub),logic_and_left(parts)),
    cases=fol_rewrite(united,set_union2_membership(z,f,b));
  Symbol left=and(h,set_in(z,f)),right=and(h,set_in(z,b));
  Theorem first=logic_and_right(logic_assume(left)),
    second=logic_contradiction(logic_and_right(logic_assume(right)),logic_weaken(right,logic_and_right(parts)),set_in(z,f)),
    inF=logic_or_cases(cases,first,second),
    included=set_subset_intro(rd,fd,logic_curry(fol_rewrite_reverse(bool_implications_conjoin(inF,logic_and_right(parts)),set_difference_membership(z,f,b))));
  h=and(g,eq_value(rd,fd));
  Theorem erd=fol_eq_rewrite_bounded(logic_weaken(h,member),logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(logic_assume(h))),e,true),NULL),
    er=logic_and_left(fol_rewrite(erd,set_difference_membership(e,r,b))),
    distinct=refute_last(er,logic_weaken(h,absent));
  Symbol pre=and(is_finite(f),set_subset(fd,f));
  Theorem fdFinite=fol_apply_bounded(logic_from_truth(g,cardinal_fact("finite-subset",fd,f,term(boolean.Impl,pre,is_finite(fd)))),
    bool_implications_conjoin(finite,logic_from_truth(g,set_difference_subset(f,b))),NULL);
  pre=and(is_finite(fd),and(set_subset(rd,fd),not(eq_value(rd,fd))));
  Theorem result=fol_apply_bounded(logic_from_truth(g,cardinal_fact("finite-proper-subset-cardinality",rd,fd,term(boolean.Impl,pre,set_in(cardinality(rd),cardinality(fd))))),
    bool_implications_conjoin(fdFinite,bool_implications_conjoin(included,distinct)),NULL);
  fol_fold_end(&fold);return result;
}
