#include "internal.h"

static Theorem cc_infer(Theorem evidence, Symbol target, size_t n,
                        const Symbol *atoms) {
  Symbol g = get_thm(evidence)->x, p = get_thm(evidence)->y;
  Theorem law = boolean_tautology(term(boolean.Impl, p, target), n, atoms);
  return logic_apply(logic_from_truth(g, law), evidence);
}
static Theorem cc_member(Symbol z, Symbol a, Symbol s) {
  Symbol comp = unary(require_plane_complement(topology_state), a);
  Theorem t = set_intersection_membership(z, comp, s);
  return topology_chain(t, proof_congruence(boolean.And,
                                            topology_complement_member(z, a),
                                            proof_refl(set_in(z, s))));
}
static Theorem cc_relative(Symbol a, Symbol s, Theorem open) {
  Symbol comp = unary(require_plane_complement(topology_state), a),
         part = set_intersect2(comp, s), g = get_thm(open)->x;
  Symbol z = set_subset_witness(part, s),
         h = term(boolean.And, g, set_in(z, part));
  Theorem sub =
      set_subset_intro(part, s,
                       logic_curry(logic_and_right(fol_rewrite(
                           logic_and_right(logic_assume(h)),
                           set_intersection_membership(z, comp, s)))));
  Theorem def = topology_opened(require_plane_open_in(topology_state), part, s);
  Symbol ex = topology_application(get_thm(def)->f, boolean.And).y;
  Theorem body = bool_implications_conjoin(
      open, topology_exact_under(g, proof_refl(part)));
  return fol_rewrite_reverse(
      bool_implications_conjoin(sub, fol_exists_intro(ex, comp, body)), def);
}
Theorem topology_connected_closed_cover(void) {
  Symbol connected = require_plane_connected(topology_state),
         closed = require_plane_closed(topology_state),
         comp = require_plane_complement(topology_state),
         relative = require_plane_open_in(topology_state),
         complexes = require_complex_set(topology_state),
         a = unary(boolean.P0, Y), b = unary(boolean.P1, Y);
  fol_prove_constant(require_real_set(topology_state));
  fol_prove_constant(complexes);
  fol_prove_unary(require_to_real(topology_state));
  FolOperator ops[] = {{connected, 0, 1},
                       {closed, 0, 1},
                       {comp, 0, 1},
                       {relative, 0, 2},
                       {sets.Disjoint, 0, 2},
                       {require_plane_open(topology_state), 0, 1},
                       {require_intersection(topology_state), 0, 2},
                       {require_select(topology_state), 2, 2}};
  FolFold folds[8];
  fol_operators_begin(folds, 8, ops);
  Symbol key = definition_require(
      topology_state, &jordan_challenge("connected-closed-cover")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(key, X, Y))->f,
                                     boolean.Impl);
  Symbol g = law.x, sa = set_intersect2(unary(comp, b), X),
         sb = set_intersect2(unary(comp, a), X), join = set_union2(sa, sb);
  Theorem conn = fol_rewrite(logic_and_left(logic_assume(g)),
                             topology_opened(connected, X, X));
  Theorem typed = logic_and_left(conn),
          cover = logic_extract(g, set_subset(X, set_union2(a, b))),
          apart = logic_extract(g, set_disjoint(X, set_intersect2(a, b)));
  Theorem opens[2];
  Symbol sides[] = {b, a};
  for (unsigned i = 0; i < 2; ++i) {
    Theorem c =
        fol_rewrite((i ? logic_and_left : logic_and_right)(
                        logic_and_left(logic_and_right(logic_assume(g)))),
                    topology_opened(closed, sides[i], sides[i]));
    opens[i] = cc_relative(sides[i], X, logic_and_right(c));
  }
  /* The two relatively open pieces cover X. */
  Symbol z = set_subset_witness(X, join),
         h = term(boolean.And, g, set_in(z, X));
  Theorem zm = logic_and_right(logic_assume(h));
  Theorem cm =
      topology_subset_member(z, X, complexes, logic_weaken(h, typed), zm);
  Theorem either =
      fol_rewrite(topology_subset_member(z, X, set_union2(a, b),
                                         logic_weaken(h, cover), zm),
                  set_union2_membership(z, a, b));
  Theorem no = set_disjoint_member(X, set_intersect2(a, b), z,
                                   logic_weaken(h, apart), zm);
  no = fol_rewrite(no, proof_diagonal_congruence(
                           boolean.Not, set_intersection_membership(z, a, b)));
  Symbol atoms[] = {set_in(z, X), set_in(z, complexes), set_in(z, a),
                    set_in(z, b)};
  Theorem target = topology_chain(
      set_union2_membership(z, sa, sb),
      proof_congruence(boolean.Or, cc_member(z, b, X), cc_member(z, a, X)));
  Theorem at =
      cc_infer(bool_implications_conjoin(bool_implications_conjoin(cm, zm),
                                         bool_implications_conjoin(either, no)),
               get_thm(target)->f, 4, atoms);
  Theorem forward =
      set_subset_intro(X, join, logic_curry(fol_rewrite_reverse(at, target)));
  z = set_subset_witness(join, X);
  h = term(boolean.And, g, set_in(z, join));
  target = topology_chain(
      set_union2_membership(z, sa, sb),
      proof_congruence(boolean.Or, cc_member(z, b, X), cc_member(z, a, X)));
  Symbol atoms2[] = {set_in(z, X), set_in(z, complexes), set_in(z, a),
                     set_in(z, b)};
  at = cc_infer(fol_rewrite(logic_and_right(logic_assume(h)), target),
                set_in(z, X), 4, atoms2);
  Theorem backward = set_subset_intro(join, X, logic_curry(at));
  Theorem unionEq = fol_rewrite(bool_implications_conjoin(backward, forward),
                                set_extensionality(join, X));
  /* The overlap would belong to neither member of the original cover. */
  Theorem ddef = set_disjoint_definition(sa, sb);
  Symbol all = get_thm(ddef)->f;
  z = fol_witness(all, false);
  h = term(boolean.And, g, set_in(z, sa));
  Symbol k = term(boolean.And, h, set_in(z, sb));
  Theorem left = fol_rewrite(logic_weaken(k, logic_and_right(logic_assume(h))),
                             cc_member(z, b, X)),
          right =
              fol_rewrite(logic_and_right(logic_assume(k)), cc_member(z, a, X));
  zm = logic_and_right(left);
  either = fol_rewrite(topology_subset_member(z, X, set_union2(a, b),
                                              logic_weaken(k, cover), zm),
                       set_union2_membership(z, a, b));
  Symbol atoms3[] = {set_in(z, X), set_in(z, complexes), set_in(z, a),
                     set_in(z, b)};
  Theorem impossible = cc_infer(
      bool_implications_conjoin(either, bool_implications_conjoin(left, right)),
      boolean.False, 4, atoms3);
  Theorem disjoint = fol_rewrite_reverse(
      fol_all_intro(
          all, logic_curry(topology_negate_after_contradiction(impossible))),
      ddef);
  Theorem sep =
      bool_implications_conjoin(bool_implications_conjoin(opens[0], opens[1]),
                                bool_implications_conjoin(disjoint, unionEq));
  Theorem choices =
      fol_all_eliminate(logic_and_right(conn), term(boolean.Pair, sa, sb));
  ThmBody arrow = topology_application(get_thm(choices)->y, boolean.Impl);
  choices = fol_apply_bounded(choices, topology_matched(sep, arrow.x), NULL);
  Theorem answers[2];
  Symbol pieces[] = {sa, sb};
  for (unsigned i = 0; i < 2; ++i) {
    Symbol eq = eq_value(pieces[i], boolean.False),
           branch = term(boolean.And, g, eq), dest = sides[i];
    z = set_subset_witness(X, dest);
    h = term(boolean.And, branch, set_in(z, X));
    cm = topology_subset_member(z, X, complexes, logic_weaken(h, typed),
                                logic_and_right(logic_assume(h)));
    Theorem memberEq =
        topology_guarded_argument(sets.In, logic_extract(h, eq), z, true);
    memberEq =
        topology_equal_chain(memberEq, topology_exact_under(h, set_empty(z)));
    Symbol bad = term(boolean.And, h, set_in(z, pieces[i]));
    Theorem absent = topology_negate_after_contradiction(logic_eq_rewrite(
        logic_and_right(logic_assume(bad)), logic_weaken(bad, memberEq)));
    absent = fol_rewrite(
        absent, proof_diagonal_congruence(boolean.Not, cc_member(z, dest, X)));
    Symbol aa[] = {set_in(z, X), set_in(z, complexes), set_in(z, dest)};
    at = cc_infer(
        bool_implications_conjoin(
            bool_implications_conjoin(cm, logic_and_right(logic_assume(h))),
            absent),
        set_in(z, dest), 3, aa);
    Theorem sub = set_subset_intro(X, dest, logic_curry(at));
    answers[i] = logic_or_intro(sub, set_subset(X, sides[1 - i]), i == 0);
  }
  Theorem result = logic_or_cases(choices, answers[0], answers[1]);
  fol_operators_end(folds, 8);
  return result;
}
