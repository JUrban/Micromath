#include "definitions/jordan/accessibility.h"
#include "definitions/jordan/complementary-arcs.h"
#include "definitions/jordan/first-contact.h"
#include "definitions/jordan/subarcs.h"
#include "subarc-internal.h"

static Symbol ac_pair(Symbol a, Symbol b) { return term(boolean.Pair, a, b); }
static Symbol ac_value(Symbol f, Symbol t) {
  return term(require_graph_apply(topology_state), f, t);
}
static Symbol ac_image(Symbol f) {
  return unary(require_curve_image(topology_state), f);
}
static ThmBody ac_law(const char *name) {
  Symbol c =
      definition_require(topology_state, &jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c, X, Y))->f,
                              boolean.Impl);
}
static void ac_prepare(const char **deps, size_t n) {
  for (size_t i = 0; i < n; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
}
typedef struct {
  SubarcScopes subarc;
  FolFold extra[10];
} ACScopes;
static void ac_begin(ACScopes *s) {
  subarc_begin(&s->subarc);
  FolOperator ops[] = {{require_curve_outside_prefix(topology_state), 0, 2},
                       {require_intersection(topology_state), 0, 2},
                       {require_concat_curve(topology_state), 0, 2},
                       {require_real_unit_interval(topology_state), 0, 0},
                       {require_real_half_unit_interval(topology_state), 0, 0},
                       {require_plane_complement(topology_state), 0, 1},
                       {require_plane_open(topology_state), 0, 1},
                       {require_plane_connected(topology_state), 0, 1},
                       {require_path_in(topology_state), 0, 2},
                       {require_arc_joined(topology_state), 0, 2}};
  fol_operators_begin(s->extra, 10, ops);
}
static void ac_end(ACScopes *s) {
  fol_operators_end(s->extra, 10);
  subarc_end(&s->subarc);
}
static Theorem ac_image_unit(Symbol f) {
  return topology_chain(
      topology_opened(require_curve_image(topology_state), f, f),
      proof_symm(topology_opened(require_curve_image_on(topology_state), f,
                                 require_real_unit_interval(topology_state))));
}
static Theorem ac_image_member(Symbol f, Symbol t, Theorem member) {
  Symbol g = get_thm(member)->x, p = ac_value(f, t);
  Theorem eq =
      curve_image_member(p, f, require_real_unit_interval(topology_state));
  Theorem hit = fol_rewrite_reverse(
      fol_exists_intro(get_thm(eq)->f, t,
                       bool_implications_conjoin(
                           member, topology_exact_under(g, proof_refl(p)))),
      eq);
  return fol_rewrite(hit, proof_congruence(sets.In, proof_refl(p),
                                           proof_symm(ac_image_unit(f))));
}
static Theorem ac_member_value(Theorem member, Theorem value, Symbol set) {
  return fol_eq_rewrite_bounded(
      member, topology_guarded_argument(sets.In, value, set, false), NULL);
}
static Theorem ac_member_set(Theorem member, Symbol point, Theorem eq) {
  return fol_eq_rewrite_bounded(
      member, topology_guarded_argument(sets.In, eq, point, true), NULL);
}
static Theorem ac_refl(Symbol g, Symbol x) {
  return topology_exact_under(g, proof_refl(x));
}
static Theorem ac_union_part(Symbol a, Symbol b, bool right, Symbol g) {
  Symbol from = right ? b : a, to = set_union2(a, b),
         p = set_subset_witness(from, to),
         h = term(boolean.And, g, set_in(p, from));
  Theorem at =
      fol_rewrite_reverse(logic_or_intro(logic_and_right(logic_assume(h)),
                                         set_in(p, right ? a : b), right),
                          set_union2_membership(p, a, b));
  return set_subset_intro(from, to, logic_curry(at));
}
static Theorem arc_terminal_prefix(void) {
  require_real_theorem(topology_state, real_challenge("real-le-antisymmetric"));
  require_real_theorem(topology_state, real_challenge("real-normalize"));
  ACScopes scopes;
  ac_begin(&scopes);
  ThmBody law = ac_law("arc-terminal-prefix");
  Symbol g = law.x, f = X, c = Y,
         unit = require_real_unit_interval(topology_state),
         end = ac_value(f, boolean.True),
         intersection = set_intersect2(ac_image(f), c);
  Theorem given = logic_assume(g), arc = logic_and_left(given),
          contact = logic_and_right(given),
          inj = logic_and_right(fol_rewrite(
              arc, topology_opened(require_plane_arc(topology_state), f, f)));
  Theorem def =
      topology_opened(require_curve_outside_prefix(topology_state), f, c);
  Symbol all = get_thm(def)->f, w = fol_witness(all, false),
         u = unary(boolean.P0, w), v = unary(boolean.P1, w);
  ThmBody at = topology_application(
      get_thm(fol_evaluate(w, fol_body(all, false)))->f, boolean.Impl);
  Symbol h = term(boolean.And, g, at.x),
         bad = term(boolean.And, h, set_in(ac_value(f, u), c));
  Theorem givenAt = logic_weaken(bad, logic_and_right(logic_assume(h))),
          members = logic_and_left(givenAt), rest = logic_and_right(givenAt),
          um = logic_and_left(members), vm = logic_and_right(members);
  Theorem hit = fol_rewrite_reverse(
      bool_implications_conjoin(ac_image_member(f, u, um),
                                logic_and_right(logic_assume(bad))),
      set_intersection_membership(ac_value(f, u), ac_image(f), c));
  hit = topology_subset_member(ac_value(f, u), intersection, set_singleton(end),
                               logic_weaken(bad, contact), hit);
  Theorem value =
      fol_rewrite(hit, set_singleton_membership(ac_value(f, u), end));
  FolFold unfoldUnit;
  fol_unfold_begin(&unfoldUnit, unit);
  Theorem uone =
      subarc_inject(f, unit, u, boolean.True, logic_weaken(bad, inj), um,
                    subarc_unit_endpoint(boolean.True, bad), value);
  Theorem onev = fol_eq_rewrite_bounded(
      logic_and_left(rest),
      topology_guarded_argument(require_real_le(topology_state), uone, v,
                                false),
      NULL);
  Theorem vone = subarc_antisymmetric(
      v, boolean.True, subarc_real(v, vm),
      subarc_real_constant(boolean.True, bad),
      logic_and_right(logic_and_right(fol_rewrite(vm, subarc_unit_member(v)))),
      onev);
  Theorem uv = topology_equal_chain(
      value, logic_eq_symmetry(topology_guarded_argument(
                 require_graph_apply(topology_state), vone, f, true)));
  Theorem vhit = ac_member_value(logic_and_right(logic_assume(bad)), uv, c);
  Theorem absent = topology_negate_after_contradiction(
      logic_contradiction(vhit, logic_and_right(rest), boolean.False));
  fol_fold_end(&unfoldUnit);
  Theorem result =
      fol_rewrite_reverse(fol_all_intro(all, logic_curry(absent)), def);
  ac_end(&scopes);
  return result;
}
static Theorem concat_boundary_prefix(void) {
  const char *deps[] = {"concat-value", "concat-parameters", "unit-midpoint"};
  ac_prepare(deps, 3);
  real_ordered_product_prepare(topology_state);
  require_real_theorem(topology_state, real_challenge("real-le-transitive"));
  require_real_theorem(topology_state, real_challenge("real-le-linear"));
  ACScopes scopes;
  ac_begin(&scopes);
  ThmBody law = ac_law("concat-boundary-prefix");
  Symbol g = law.x, f = boolean.P0, k = boolean.P1, c = Y,
         cat = term(require_concat_curve(topology_state), f, k),
         two =
             term(require_real_add(topology_state), boolean.True, boolean.True),
         half = unary(require_real_inv(topology_state), two),
         le = require_real_le(topology_state),
         mul = require_real_mul(topology_state),
         unit = require_real_unit_interval(topology_state);
  Theorem given = logic_assume(g),
          prefix = fol_rewrite(
              logic_and_left(given),
              topology_opened(require_curve_outside_prefix(topology_state), f,
                              c)),
          sub = topology_matched(logic_and_right(given),
                                 set_subset(ac_image(k), c));
  Theorem def =
      topology_opened(require_curve_outside_prefix(topology_state), cat, c);
  Symbol all = get_thm(def)->f, w = fol_witness(all, false),
         u = unary(boolean.P0, w), v = unary(boolean.P1, w);
  ThmBody at = topology_application(
      get_thm(fol_evaluate(w, fol_body(all, false)))->f, boolean.Impl);
  Symbol h = term(boolean.And, g, at.x), test = term(le, v, half);
  Theorem input = logic_and_right(logic_assume(h)),
          members = logic_and_left(input), rest = logic_and_right(input),
          um = logic_and_left(members), vm = logic_and_right(members),
          order = logic_and_left(rest), absent = logic_and_right(rest),
          branches[2];
  Symbol yes = term(boolean.And, h, test),
         no = term(boolean.And, h, unary(boolean.Not, test));
  Theorem vh = logic_and_right(logic_assume(yes)),
          uh = topology_transitive(u, v, half, logic_weaken(yes, order), vh);
  FolFold oldUnit;
  fol_unfold_begin(&oldUnit, unit);
  Theorem ranges[2] = {
      topology_implication("concat-parameters", u, u, logic_weaken(yes, um)),
      topology_implication("concat-parameters", v, v, logic_weaken(yes, vm))};
  Theorem leftMembers = bool_implications_conjoin(
      fol_apply_bounded(logic_and_left(ranges[0]), uh, NULL),
      fol_apply_bounded(logic_and_left(ranges[1]), vh, NULL));
  fol_fold_end(&oldUnit);
  Symbol a = term(mul, two, u), b = term(mul, two, v);
  Theorem scaled = real_order_multiply(
      topology_state, u, v, two, logic_weaken(yes, order),
      topology_strict_to_weak(boolean.False, two,
                              topology_concat_two_positive(yes)));
  scaled = fol_rewrite(
      scaled, proof_congruence(
                  le, real_equation(topology_state, "real-mul-comm", u, two),
                  real_equation(topology_state, "real-mul-comm", v, two)));
  fol_unfold_begin(&oldUnit, unit);
  Theorem veq = topology_concat_selected(ac_pair(f, k), v,
                                         subarc_real(v, logic_weaken(yes, vm)),
                                         vh, false),
          ueq = topology_concat_selected(ac_pair(f, k), u,
                                         subarc_real(u, logic_weaken(yes, um)),
                                         uh, false);
  fol_fold_end(&oldUnit);
  Theorem notIn = fol_eq_rewrite_bounded(
      logic_weaken(yes, absent),
      topology_guarded_argument(
          boolean.Not, topology_guarded_argument(sets.In, veq, c, false),
          boolean.False, false),
      NULL);
  Theorem earlier = fol_apply_bounded(
      fol_all_eliminate(logic_weaken(yes, prefix), ac_pair(a, b)),
      bool_implications_conjoin(leftMembers,
                                bool_implications_conjoin(scaled, notIn)),
      NULL);
  branches[0] = fol_eq_rewrite_bounded(
      earlier,
      topology_guarded_argument(
          boolean.Not,
          topology_guarded_argument(sets.In, logic_eq_symmetry(ueq), c, false),
          boolean.False, false),
      NULL);
  /* On the right half the appended curve is already in the boundary. */
  Theorem hv = topology_strict_to_weak(
      half, v,
      fol_rewrite_reverse(
          logic_and_right(logic_assume(no)),
          topology_opened(require_real_less(topology_state), half, v)));
  fol_unfold_begin(&oldUnit, unit);
  Theorem range =
      fol_apply_bounded(logic_and_right(topology_implication(
                            "concat-parameters", v, v, logic_weaken(no, vm))),
                        hv, NULL);
  fol_fold_end(&oldUnit);
  Symbol q =
      term(require_real_sub(topology_state), term(mul, two, v), boolean.True);
  Theorem inside = topology_subset_member(ac_value(k, q), ac_image(k), c,
                                          logic_weaken(no, sub),
                                          ac_image_member(k, q, range));
  fol_unfold_begin(&oldUnit, unit);
  Theorem eq = topology_concat_selected(
      ac_pair(f, k), v, subarc_real(v, logic_weaken(no, vm)),
      logic_and_right(logic_assume(no)), true);
  fol_fold_end(&oldUnit);
  inside = ac_member_value(inside, logic_eq_symmetry(eq), c);
  branches[1] = logic_contradiction(inside, logic_weaken(no, absent), at.y);
  Theorem result = fol_rewrite_reverse(
      fol_all_intro(
          all, logic_curry(logic_or_cases(
                   logic_from_truth(h, proof_symm(bool_or_complement(test))),
                   branches[0], branches[1]))),
      def);
  ac_end(&scopes);
  return result;
}
static Theorem subarc_contained(void) {
  const char *deps[] = {"subarc-image", "interval-between-members"};
  ac_prepare(deps, 2);
  ACScopes scopes;
  ac_begin(&scopes);
  FolFold uf;
  fol_unfold_begin(&uf, require_real_unit_interval(topology_state));
  ThmBody law = ac_law("subarc-contained");
  Symbol g = law.x, a = unary(boolean.P0, Y), b = unary(boolean.P1, Y),
         span = term(require_parameter_span(topology_state), a, b),
         unit = require_real_unit_interval(topology_state),
         test = term(require_real_less(topology_state), a, b),
         sub = term(require_subarc(topology_state), X, Y);
  Theorem intervalAlias = topology_chain(
      topology_opened(unit, X, Y),
      proof_symm(topology_opened(require_real_interval(topology_state),
                                 boolean.False, boolean.True)));
  Theorem members[2] = {logic_and_left(logic_assume(g)),
                        logic_and_right(logic_assume(g))},
          cases[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = term(boolean.And, g, i ? unary(boolean.Not, test) : test),
           first = i ? b : a, last = i ? a : b,
           domain = term(require_real_interval(topology_state), first, last);
    Theorem endpoints = bool_implications_conjoin(
        fol_rewrite(
            logic_weaken(h, members[i]),
            proof_congruence(sets.In, proof_refl(first), intervalAlias)),
        fol_rewrite(
            logic_weaken(h, members[1 - i]),
            proof_congruence(sets.In, proof_refl(last), intervalAlias)));
    Theorem contained =
        topology_implication("interval-between-members", ac_pair(first, last),
                             ac_pair(boolean.False, boolean.True), endpoints);
    contained =
        fol_rewrite(contained, proof_congruence(sets.Subset, proof_refl(domain),
                                                proof_symm(intervalAlias)));
    Theorem choice = topology_equal_chain(
        topology_exact_under(
            h, topology_opened(require_parameter_span(topology_state), a, b)),
        bool_implication_transitive(
            logic_and_right(logic_assume(h)),
            topology_paste_selection(
                test, term(require_real_interval(topology_state), a, b),
                term(require_real_interval(topology_state), b, a), !i)));
    cases[i] = fol_eq_rewrite_bounded(
        contained,
        topology_guarded_argument(sets.Subset, logic_eq_symmetry(choice), unit,
                                  false),
        NULL);
  }
  Theorem subset =
      logic_or_cases(logic_from_truth(g, proof_symm(bool_or_complement(test))),
                     cases[0], cases[1]);
  Theorem image = topology_curve_image_monotone(X, span, unit, subset),
          eq = logic_from_truth(g, topology_truth("subarc-image", X, Y));
  image = fol_eq_rewrite_bounded(
      image,
      topology_guarded_argument(
          sets.Subset, logic_eq_symmetry(eq),
          term(require_curve_image_on(topology_state), X, unit), false),
      NULL);
  image = fol_rewrite(image,
                      proof_congruence(sets.Subset, proof_refl(ac_image(sub)),
                                       proof_symm(ac_image_unit(X))));
  fol_fold_end(&uf);
  ac_end(&scopes);
  return image;
}
/* Restrict the right side of an intersection, then use an existing bound. */
static Theorem ac_intersection_bound(Symbol e, Symbol d, Symbol c, Symbol out,
                                     Theorem dc, Theorem bound) {
  Symbol g = get_thm(dc)->x, from = set_intersect2(e, d),
         p = set_subset_witness(from, out),
         h = term(boolean.And, g, set_in(p, from));
  Theorem members = fol_rewrite(logic_and_right(logic_assume(h)),
                                set_intersection_membership(p, e, d));
  Theorem cm = topology_subset_member(p, d, c, logic_weaken(h, dc),
                                      logic_and_right(members));
  Theorem meet = fol_rewrite_reverse(
      bool_implications_conjoin(logic_and_left(members), cm),
      set_intersection_membership(p, e, c));
  return set_subset_intro(
      from, out,
      logic_curry(topology_subset_member(p, set_intersect2(e, c), out,
                                         logic_weaken(h, bound), meet)));
}
static Theorem ac_contact_in(Symbol e, Symbol c, Symbol a, Symbol end,
                             Theorem contact, Theorem endpoint) {
  Symbol g = get_thm(contact)->x, from = set_intersect2(e, c),
         p = set_subset_witness(from, a),
         h = term(boolean.And, g, set_in(p, from));
  Theorem same =
      fol_rewrite(topology_subset_member(p, from, set_singleton(end),
                                         logic_weaken(h, contact),
                                         logic_and_right(logic_assume(h))),
                  set_singleton_membership(p, end));
  Theorem member =
      ac_member_value(logic_weaken(h, endpoint), logic_eq_symmetry(same), a);
  return set_subset_intro(from, a, logic_curry(member));
}
static Theorem ac_union_contact(Symbol e, Symbol d, Symbol c, Symbol a,
                                Theorem ec, Theorem da) {
  Symbol g = get_thm(ec)->x, from = set_intersect2(set_union2(e, d), c),
         p = set_subset_witness(from, a),
         h = term(boolean.And, g, set_in(p, from));
  Theorem members =
      fol_rewrite(logic_and_right(logic_assume(h)),
                  set_intersection_membership(p, set_union2(e, d), c));
  Theorem alternatives =
      fol_rewrite(logic_and_left(members), set_union2_membership(p, e, d));
  Symbol left = term(boolean.And, h, set_in(p, e)),
         right = term(boolean.And, h, set_in(p, d));
  Theorem meet = fol_rewrite_reverse(
      bool_implications_conjoin(logic_and_right(logic_assume(left)),
                                logic_weaken(left, logic_and_right(members))),
      set_intersection_membership(p, e, c));
  Theorem l = topology_subset_member(p, set_intersect2(e, c), a,
                                     logic_weaken(left, ec), meet),
          r = topology_subset_member(p, d, a, logic_weaken(right, da),
                                     logic_and_right(logic_assume(right)));
  return set_subset_intro(from, a,
                          logic_curry(logic_or_cases(alternatives, l, r)));
}
static Theorem ac_unit_preimage(Symbol f, Symbol p, Theorem member) {
  member = ac_member_set(
      member, p, topology_exact_under(get_thm(member)->x, ac_image_unit(f)));
  return fol_rewrite(
      member,
      curve_image_member(p, f, require_real_unit_interval(topology_state)));
}
static Theorem ac_finish(Symbol ex, Symbol witness, Theorem arc, Theorem start,
                         Theorem end, Theorem contact, Theorem prefix) {
  return fol_exists_intro(
      ex, witness,
      bool_implications_conjoin(
          arc, bool_implications_conjoin(
                   bool_implications_conjoin(start, end),
                   bool_implications_conjoin(contact, prefix))));
}
static Theorem ac_finish_contained(Symbol ex, Symbol witness, Theorem arc,
                                   Theorem start, Theorem end, Theorem contact,
                                   Theorem prefix, Theorem subset) {
  Theorem body = bool_implications_conjoin(
      arc,
      bool_implications_conjoin(bool_implications_conjoin(start, end),
                                bool_implications_conjoin(contact, prefix)));
  return fol_exists_intro(ex, witness, bool_implications_conjoin(body, subset));
}
static Theorem arc_follow_boundary_contained(void) {
  const char *deps[] = {"arc-terminal-prefix", "concat-boundary-prefix",
                        "subarc-contained",    "arc-subarc",
                        "subarc-endpoints",    "concat-endpoints",
                        "concat-image",        "arc-concat"};
  ac_prepare(deps, 8);
  require_real_theorem(topology_state, real_challenge("real-le-linear"));
  require_real_theorem(topology_state, real_challenge("real-le-antisymmetric"));
  ACScopes scopes;
  ac_begin(&scopes);
  FolFold uf;
  fol_unfold_begin(&uf, require_real_unit_interval(topology_state));
  ThmBody law = ac_law("arc-follow-boundary-contained");
  Symbol g = law.x, e = boolean.P0, a = boolean.P1, c = unary(boolean.P0, Y),
         x = unary(boolean.P1, Y), ei = ac_image(e), ai = ac_image(a),
         end = ac_value(e, boolean.True), test = eq_value(end, x),
         yes = term(boolean.And, g, test),
         no = term(boolean.And, g, unary(boolean.Not, test));
  Theorem given = logic_assume(g), arcs = logic_and_left(given),
          rest = logic_and_right(given),
          asub = topology_matched(logic_and_left(rest), set_subset(ai, c));
  rest = logic_and_right(rest);
  Theorem endMember = topology_matched(logic_and_left(rest), set_in(end, ai));
  rest = logic_and_right(rest);
  Theorem xMember = topology_matched(logic_and_left(rest), set_in(x, ai)),
          contact = topology_matched(
              logic_and_right(rest),
              set_subset(set_intersect2(ei, c), set_singleton(end)));
  Theorem earc = topology_matched(logic_and_left(arcs),
                                  unary(require_plane_arc(topology_state), e)),
          aarc = topology_matched(logic_and_right(arcs),
                                  unary(require_plane_arc(topology_state), a));
  Theorem prefix =
              topology_implication("arc-terminal-prefix", e, c,
                                   bool_implications_conjoin(earc, contact)),
          inside = ac_contact_in(ei, c, ai, end, contact, endMember);
  Theorem branches[2];
  branches[0] = ac_finish_contained(
      law.y, e, logic_weaken(yes, earc),
      ac_refl(yes, ac_value(e, boolean.False)),
      logic_and_right(logic_assume(yes)), logic_weaken(yes, inside),
      logic_weaken(yes, prefix), ac_union_part(ei, ai, false, yes));
  Theorem ue = ac_unit_preimage(a, end, logic_weaken(no, endMember)),
          ve = ac_unit_preimage(a, x, logic_weaken(no, xMember));
  Symbol u = fol_witness(get_thm(ue)->y, true),
         v = fol_witness(get_thm(ve)->y, true);
  Theorem ub = fol_exists_eliminate(ue), vb = fol_exists_eliminate(ve),
          um = logic_and_left(ub), vm = logic_and_left(vb),
          ueq = logic_and_right(ub), veq = logic_and_right(vb);
  Symbol equal = term(boolean.And, no, eq_value(u, v));
  Theorem same =
      topology_guarded_argument(require_graph_apply(topology_state),
                                logic_and_right(logic_assume(equal)), a, true);
  same = topology_equal_chain(
      logic_weaken(equal, ueq),
      topology_equal_chain(same, logic_eq_symmetry(logic_weaken(equal, veq))));
  Theorem ne = topology_negate_after_contradiction(logic_contradiction(
      same, logic_weaken(equal, logic_and_right(logic_assume(no))),
      boolean.False));
  Symbol le = require_real_le(topology_state),
         lt = require_real_less(topology_state), uv = term(le, u, v),
         vu = term(le, v, u),
         gh[2] = {term(boolean.And, no, uv), term(boolean.And, no, vu)};
  Theorem strict[2];
  strict[0] = subarc_strict_from_unequal(
      u, v, subarc_real(u, logic_weaken(gh[0], um)),
      subarc_real(v, logic_weaken(gh[0], vm)),
      logic_and_right(logic_assume(gh[0])), logic_weaken(gh[0], ne));
  Theorem reversedNe =
      fol_rewrite(logic_weaken(gh[1], ne),
                  proof_congruence(boolean.Not, eq_symmetric_values(u, v),
                                   eq_symmetric_values(u, v)));
  strict[1] = subarc_strict_from_unequal(
      v, u, subarc_real(v, logic_weaken(gh[1], vm)),
      subarc_real(u, logic_weaken(gh[1], um)),
      logic_and_right(logic_assume(gh[1])), reversedNe);
  Theorem distinct = logic_or_cases(
      logic_from_truth(no, real_truth(topology_state, "real-le-linear", u, v)),
      logic_or_intro(strict[0], term(lt, v, u), false),
      logic_or_intro(strict[1], term(lt, u, v), true));
  Symbol parameters = ac_pair(u, v),
         d = term(require_subarc(topology_state), a, parameters),
         di = ac_image(d),
         cat = term(require_concat_curve(topology_state), e, d);
  Theorem units = bool_implications_conjoin(um, vm),
          darc = topology_implication(
              "arc-subarc", a, parameters,
              bool_implications_conjoin(
                  logic_weaken(no, aarc),
                  bool_implications_conjoin(units, distinct)));
  Theorem endpoints = topology_implication(
      "subarc-endpoints", a, parameters,
      bool_implications_conjoin(subarc_real(u, um), subarc_real(v, vm)));
  Theorem join = topology_equal_chain(
              ueq, logic_eq_symmetry(logic_and_left(endpoints))),
          final = topology_equal_chain(logic_and_right(endpoints),
                                       logic_eq_symmetry(veq));
  Theorem da = topology_implication("subarc-contained", a, parameters, units),
          dc = topology_subset_chain(di, ai, c, da, logic_weaken(no, asub));
  Theorem meet = ac_intersection_bound(ei, di, c, set_singleton(end), dc,
                                       logic_weaken(no, contact));
  Theorem catArc = topology_implication(
      "arc-concat", e, d,
      bool_implications_conjoin(
          bool_implications_conjoin(logic_weaken(no, earc), darc),
          bool_implications_conjoin(join, meet)));
  Theorem catEnds =
              logic_from_truth(no, topology_truth("concat-endpoints", e, d)),
          catImage = topology_implication("concat-image", e, d, join);
  Theorem catContact =
      ac_union_contact(ei, di, c, ai, logic_weaken(no, inside), da);
  catContact = fol_eq_rewrite_bounded(
      catContact,
      topology_guarded_argument(
          sets.Subset,
          topology_guarded_argument(require_intersection(topology_state),
                                    logic_eq_symmetry(catImage), c, false),
          ai, false),
      NULL);
  Theorem catPrefix = topology_implication(
      "concat-boundary-prefix", ac_pair(e, d), c,
      bool_implications_conjoin(logic_weaken(no, prefix), dc));
  Symbol unionImages = set_union2(ei, ai);
  Theorem eUnion = ac_union_part(ei, ai, false, no),
          aUnion = ac_union_part(ei, ai, true, no),
          dUnion = topology_subset_chain(di, ai, unionImages, da, aUnion),
          unionSub = logic_apply(
              logic_from_truth(
                  no, proof_equation(set_union_subset(ei, di, unionImages))),
              bool_implications_conjoin(eUnion, dUnion));
  Theorem catSub = fol_eq_rewrite_bounded(
      unionSub,
      topology_guarded_argument(sets.Subset, logic_eq_symmetry(catImage),
                                unionImages, false),
      NULL);
  branches[1] =
      ac_finish_contained(law.y, cat, catArc, logic_and_left(catEnds),
                          topology_equal_chain(logic_and_right(catEnds), final),
                          catContact, catPrefix, catSub);
  Theorem result =
      logic_or_cases(logic_from_truth(g, proof_symm(bool_or_complement(test))),
                     branches[0], branches[1]);
  fol_fold_end(&uf);
  ac_end(&scopes);
  return result;
}
static Theorem arc_follow_boundary(void) {
  require_topology_theorem(topology_state,
                           jordan_challenge("arc-follow-boundary-contained"));
  ACScopes scopes;
  ac_begin(&scopes);
  ThmBody law = ac_law("arc-follow-boundary");
  Theorem ex = topology_implication("arc-follow-boundary-contained", X, Y,
                                    logic_assume(law.x));
  Symbol f = fol_witness(get_thm(ex)->y, true);
  Theorem result =
      fol_exists_intro(law.y, f, logic_and_left(fol_exists_eliminate(ex)));
  ac_end(&scopes);
  return result;
}
/* Complement membership is contravariant in the removed set. */
static Theorem ac_outside_subset(Symbol p, Symbol small, Symbol big,
                                 Theorem subset, Theorem outside) {
  Symbol g = get_thm(outside)->x, bad = term(boolean.And, g, set_in(p, small));
  Theorem parts = fol_rewrite(outside, topology_complement_member(p, big));
  Theorem hit = topology_subset_member(p, small, big, logic_weaken(bad, subset),
                                       logic_and_right(logic_assume(bad)));
  Theorem absent = topology_negate_after_contradiction(logic_contradiction(
      hit, logic_weaken(bad, logic_and_right(parts)), boolean.False));
  return fol_rewrite_reverse(
      bool_implications_conjoin(logic_and_left(parts), absent),
      topology_complement_member(p, small));
}
/* A curve avoiding both pieces of a boundary avoids their union. */
static Theorem ac_avoid_union(Symbol j, Symbol a, Symbol b, Symbol c,
                              Theorem outsideB, Theorem disjointA,
                              Theorem unionC) {
  Symbol g = get_thm(outsideB)->x, ji = ac_image(j),
         out = unary(require_plane_complement(topology_state), c),
         p = set_subset_witness(ji, out),
         h = term(boolean.And, g, set_in(p, ji));
  Theorem member = logic_and_right(logic_assume(h)),
          bm = topology_subset_member(
              p, ji, unary(require_plane_complement(topology_state), b),
              logic_weaken(h, outsideB), member);
  Theorem bp = fol_rewrite(bm, topology_complement_member(p, b)),
          na =
              set_disjoint_member(ji, a, p, logic_weaken(h, disjointA), member);
  Symbol bad = term(boolean.And, h, set_in(p, c));
  Theorem cm = ac_member_set(logic_and_right(logic_assume(bad)), p,
                             logic_eq_symmetry(logic_weaken(bad, unionC)));
  Theorem alternatives = fol_rewrite(cm, set_union2_membership(p, a, b));
  Symbol ha = term(boolean.And, bad, set_in(p, a)),
         hb = term(boolean.And, bad, set_in(p, b));
  Theorem ca = logic_contradiction(logic_and_right(logic_assume(ha)),
                                   logic_weaken(ha, na), boolean.False),
          cb = logic_contradiction(logic_and_right(logic_assume(hb)),
                                   logic_weaken(hb, logic_and_right(bp)),
                                   boolean.False);
  Theorem nc =
      topology_negate_after_contradiction(logic_or_cases(alternatives, ca, cb));
  Theorem result =
      fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(bp), nc),
                          topology_complement_member(p, c));
  return set_subset_intro(ji, out, logic_curry(result));
}
static Theorem ac_single_contact(Symbol e, Symbol a, Symbol b, Symbol c,
                                 Theorem outsideB, Theorem contactA,
                                 Theorem unionC) {
  Symbol g = get_thm(outsideB)->x, ei = ac_image(e),
         end = ac_value(e, boolean.True), single = set_singleton(end),
         from = set_intersect2(ei, c), p = set_subset_witness(from, single),
         h = term(boolean.And, g, set_in(p, from));
  Theorem members = fol_rewrite(logic_and_right(logic_assume(h)),
                                set_intersection_membership(p, ei, c));
  Theorem bm = topology_subset_member(
              p, ei, unary(require_plane_complement(topology_state), b),
              logic_weaken(h, outsideB), logic_and_left(members)),
          nb = logic_and_right(
              fol_rewrite(bm, topology_complement_member(p, b)));
  Theorem cm = ac_member_set(logic_and_right(members), p,
                             logic_eq_symmetry(logic_weaken(h, unionC))),
          alternatives = fol_rewrite(cm, set_union2_membership(p, a, b));
  Symbol ha = term(boolean.And, h, set_in(p, a)),
         hb = term(boolean.And, h, set_in(p, b));
  Theorem meet = fol_rewrite_reverse(
      bool_implications_conjoin(logic_weaken(ha, logic_and_left(members)),
                                logic_and_right(logic_assume(ha))),
      set_intersection_membership(p, ei, a));
  Theorem left = ac_member_set(meet, p, logic_weaken(ha, contactA)),
          right = logic_contradiction(logic_and_right(logic_assume(hb)),
                                      logic_weaken(hb, nb), set_in(p, single));
  return set_subset_intro(
      from, single, logic_curry(logic_or_cases(alternatives, left, right)));
}
static Theorem jordan_curve_access(void) {
  const char *deps[] = {"complementary-boundary-subarc",
                        "arc-complement-connected",
                        "arc-compact",
                        "compact-closed",
                        "open-connected-arc-joined",
                        "first-contact-restriction",
                        "arc-follow-boundary"};
  ac_prepare(deps, 7);
  ACScopes scopes;
  ac_begin(&scopes);
  FolFold more[5];
  FolOperator ops[] = {{require_arc_decomposition(topology_state), 0, 2},
                       {require_first_contact_arc(topology_state), 0, 2},
                       {require_plane_compact(topology_state), 0, 1},
                       {require_plane_closed(topology_state), 0, 1},
                       {require_real_unit_interval(topology_state), 0, 0}};
  fol_operators_begin(more, 5, ops);
  FolFold uf;
  fol_unfold_begin(&uf, require_real_unit_interval(topology_state));
  ThmBody law = ac_law("jordan-curve-access");
  Symbol g = law.x, f = boolean.P0, a = boolean.P1, t = unary(boolean.P0, Y),
         p = unary(boolean.P1, Y), c = ac_image(f), ai = ac_image(a),
         x = ac_value(a, t), comp = require_plane_complement(topology_state),
         out = unary(comp, c);
  Theorem given = logic_assume(g), closed = logic_and_left(given),
          rest = logic_and_right(given), aarc = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem asub = topology_matched(logic_and_left(rest), set_subset(ai, c));
  rest = logic_and_right(rest);
  Theorem interior = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem pOutside = topology_matched(logic_and_left(rest), set_in(p, out)),
          separated = logic_and_right(rest);
  Symbol q = fol_witness(get_thm(separated)->y, true);
  Theorem qbody = fol_exists_eliminate(separated),
          qOutside = logic_and_left(qbody), qrest = logic_and_right(qbody),
          qp = logic_and_left(qrest), notJoined = logic_and_right(qrest);
  Theorem pq =
      fol_rewrite(qp, proof_congruence(boolean.Not, eq_symmetric_values(q, p),
                                       eq_symmetric_values(q, p)));
  Theorem decompEx = topology_implication(
      "complementary-boundary-subarc", f, a,
      bool_implications_conjoin(closed, bool_implications_conjoin(aarc, asub)));
  Symbol b = fol_witness(get_thm(decompEx)->y, true), bi = ac_image(b),
         outB = unary(comp, bi);
  Theorem decomp =
      fol_rewrite(fol_exists_eliminate(decompEx),
                  topology_opened(require_arc_decomposition(topology_state), c,
                                  ac_pair(a, b)));
  Theorem barc = logic_and_right(logic_and_left(decomp)),
          unionC = logic_and_left(logic_and_right(logic_and_right(decomp)));
  Theorem bsub = ac_union_part(ai, bi, true, g);
  bsub = fol_eq_rewrite_bounded(
      bsub, topology_guarded_argument(sets.Subset, unionC, bi, true), NULL);
  Theorem pb = ac_outside_subset(p, bi, c, bsub, pOutside),
          qb = ac_outside_subset(q, bi, c, bsub, qOutside);
  Theorem bcompact = topology_implication("arc-compact", b, b, barc),
          bclosed = topology_implication("compact-closed", bi, bi, bcompact);
  Theorem bopen = logic_and_right(fol_rewrite(
              bclosed,
              topology_opened(require_plane_closed(topology_state), bi, bi))),
          bconnected =
              topology_implication("arc-complement-connected", b, b, barc);
  Theorem joined = topology_implication(
      "open-connected-arc-joined", ac_pair(p, q), outB,
      bool_implications_conjoin(
          bool_implications_conjoin(
              bopen, bool_implications_conjoin(
                         bconnected, bool_implications_conjoin(pb, qb))),
          pq));
  Theorem joinedDef = topology_opened(require_arc_joined(topology_state),
                                      ac_pair(p, q), outB),
          paths = fol_rewrite(joined, joinedDef);
  Symbol j = fol_witness(get_thm(paths)->y, true), ji = ac_image(j);
  Theorem path = fol_exists_eliminate(paths), pathIn = logic_and_left(path),
          jrest = logic_and_right(path), jarc = logic_and_left(jrest),
          jends = logic_and_right(jrest);
  Theorem pathParts = fol_rewrite(
              pathIn,
              topology_opened(require_path_in(topology_state), j, outB)),
          outsideB = logic_and_right(pathParts);
  /* If this joining arc missed A as well, it would join p and q outside C. */
  Symbol disjoint = set_disjoint(ji, ai), bad = term(boolean.And, g, disjoint);
  Theorem avoid = ac_avoid_union(j, ai, bi, c, logic_weaken(bad, outsideB),
                                 logic_and_right(logic_assume(bad)),
                                 logic_weaken(bad, unionC));
  Theorem pathOutside = fol_rewrite_reverse(
      bool_implications_conjoin(logic_weaken(bad, logic_and_left(pathParts)),
                                avoid),
      topology_opened(require_path_in(topology_state), j, out));
  Theorem defJoined =
      topology_opened(require_arc_joined(topology_state), ac_pair(p, q), out);
  Theorem forbidden = fol_rewrite_reverse(
      fol_exists_intro(get_thm(defJoined)->f, j,
                       bool_implications_conjoin(
                           pathOutside, bool_implications_conjoin(
                                            logic_weaken(bad, jarc),
                                            logic_weaken(bad, jends)))),
      defJoined);
  Theorem meeting = topology_negate_after_contradiction(logic_contradiction(
      forbidden,
      topology_matched(logic_weaken(bad, notJoined),
                       unary(boolean.Not, get_thm(forbidden)->y)),
      boolean.False));
  Theorem acompact = topology_implication("arc-compact", a, a, aarc),
          aclosed = topology_implication("compact-closed", ai, ai, acompact);
  Theorem pOutA = ac_outside_subset(p, ai, c, asub, pOutside),
          pNotA = logic_and_right(
              fol_rewrite(pOutA, topology_complement_member(p, ai)));
  Theorem startNotA = fol_eq_rewrite_bounded(
      pNotA,
      topology_guarded_argument(
          boolean.Not,
          topology_guarded_argument(
              sets.In, logic_eq_symmetry(logic_and_left(jends)), ai, false),
          boolean.False, false),
      NULL);
  Theorem first = topology_implication(
      "first-contact-restriction", j, ai,
      bool_implications_conjoin(
          jarc, bool_implications_conjoin(
                    aclosed, bool_implications_conjoin(startNotA, meeting))));
  Symbol e = term(require_first_contact_arc(topology_state), j, ai),
         ei = ac_image(e);
  Theorem earc = logic_and_left(first), erest = logic_and_right(first),
          estart = logic_and_left(erest);
  erest = logic_and_right(erest);
  Theorem endpoint = logic_and_left(erest);
  erest = logic_and_right(erest);
  Theorem esub = logic_and_left(erest),
          econtact = logic_and_left(logic_and_right(erest));
  Theorem eOutside = topology_subset_chain(ei, ji, outB, esub, outsideB),
          single = ac_single_contact(e, ai, bi, c, eOutside, econtact, unionC);
  Theorem xm = ac_image_member(
      a, t,
      topology_matched(logic_and_left(interior),
                       set_in(t, require_real_unit_interval(topology_state))));
  Theorem follow = topology_implication(
      "arc-follow-boundary", ac_pair(e, a), ac_pair(c, x),
      bool_implications_conjoin(
          bool_implications_conjoin(earc, aarc),
          bool_implications_conjoin(
              asub, bool_implications_conjoin(
                        endpoint, bool_implications_conjoin(xm, single)))));
  Symbol h = fol_witness(get_thm(follow)->y, true);
  Theorem resultBody = fol_exists_eliminate(follow),
          harc = logic_and_left(resultBody), hr = logic_and_right(resultBody),
          hends = logic_and_left(hr), htail = logic_and_right(hr);
  Theorem start =
      topology_equal_chain(logic_and_left(hends),
                           topology_equal_chain(estart, logic_and_left(jends)));
  /* Only here expand the named prefix into the original challenge's binder. */
  fol_fold_end(&uf);
  Theorem prefix = fol_rewrite(
      logic_and_right(htail),
      topology_opened(require_curve_outside_prefix(topology_state), h, c));
  Theorem result = ac_finish(law.y, h, harc, start, logic_and_right(hends),
                             logic_and_left(htail), prefix);
  fol_operators_end(more, 5);
  ac_end(&scopes);
  return result;
}
#include "access-family.inc"
#include "private-terminal-tails.inc"
#include "private-access-split.inc"
#include "access-six-stars.inc"
#include "separation.inc"

TopologyDerivation topology_accessibility_derivation(const char *name) {
  if (!strcmp(name, "jordan-at-most-two-components"))
    return jordan_at_most_two_components;
  if (!strcmp(name,"three-component-six-stars")) return three_component_six_stars;
  if (!strcmp(name,"private-access-split")) return ps_private_split;
  if (!strcmp(name, "access-private-terminal-tails"))
    return access_private_terminal_tails_law;
  if (!strcmp(name, "three-component-access-family"))
    return three_component_access_family;
  if (!strcmp(name, "arc-joined-path-joined"))
    return arc_joined_path_joined;
  if (!strcmp(name, "curve-outside-prefix-joined"))
    return curve_outside_prefix_joined;
  if (!strcmp(name, "outside-prefix-separated"))
    return outside_prefix_separated;
  if (!strcmp(name, "arc-terminal-prefix"))
    return arc_terminal_prefix;
  if (!strcmp(name, "concat-boundary-prefix"))
    return concat_boundary_prefix;
  if (!strcmp(name, "subarc-contained"))
    return subarc_contained;
  if (!strcmp(name, "arc-follow-boundary-contained"))
    return arc_follow_boundary_contained;
  if (!strcmp(name, "arc-follow-boundary"))
    return arc_follow_boundary;
  if (!strcmp(name, "jordan-curve-access"))
    return jordan_curve_access;
  return NULL;
}
