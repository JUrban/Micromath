#include "definitions/jordan/access-family.h"
#include "definitions/jordan/boundary-windows.h"
#include "definitions/numerals.h"

static Theorem af_both(Theorem a, Theorem b) {
  return bool_implications_conjoin(a, b);
}
static Theorem af_preimage(Symbol f, Symbol p, Theorem member) {
  member = fol_rewrite(
      member, proof_congruence(sets.In, proof_refl(p), ac_image_unit(f)));
  return fol_rewrite(
      member,
      curve_image_member(p, f, require_real_unit_interval(topology_state)));
}
static Theorem af_real_member(Symbol t, Theorem unit) {
  FolFold uf;
  fol_unfold_begin(&uf, require_real_unit_interval(topology_state));
  Theorem result = fol_rewrite_reverse(
      subarc_real(t, unit),
      real_equation(topology_state, "real-set-membership", t, t));
  fol_fold_end(&uf);
  return result;
}
static Theorem arc_joined_path_joined(void) {
  ACScopes scopes;
  ac_begin(&scopes);
  FolFold fold;
  FolOperator op = {require_path_joined(topology_state), 0, 2};
  fol_operators_begin(&fold, 1, &op);
  ThmBody law = ac_law("arc-joined-path-joined");
  Theorem ex =
      fol_rewrite(logic_assume(law.x),
                  topology_opened(require_arc_joined(topology_state), X, Y));
  Symbol f = fol_witness(get_thm(ex)->y, true);
  Theorem data = fol_exists_eliminate(ex);
  Theorem def = topology_opened(require_path_joined(topology_state), X, Y);
  Theorem result = fol_rewrite_reverse(
      fol_exists_intro(get_thm(def)->f, f,
                       af_both(logic_and_left(data),
                               logic_and_right(logic_and_right(data)))),
      def);
  fol_operators_end(&fold, 1);
  ac_end(&scopes);
  return result;
}
static Theorem curve_outside_prefix_joined(void) {
  const char *deps[] = {"unit-product", "continuous-prefix", "prefix-value",
                        "prefix-endpoints"};
  ac_prepare(deps, 4);
  real_ordered_product_prepare(topology_state);
  ACScopes scopes;
  ac_begin(&scopes);
  FolOperator ops[] = {{require_prefix_curve(topology_state), 0, 2},
                       {require_path_joined(topology_state), 0, 2},
                       {require_real_mul(topology_state), 0, 2}};
  FolFold folds[3];
  fol_operators_begin(folds, 3, ops);
  FolFold uf;
  fol_unfold_begin(&uf, require_real_unit_interval(topology_state));
  ThmBody law = ac_law("curve-outside-prefix-joined");
  Symbol g = law.x, f = boolean.P0, c = boolean.P1, p = Y,
         unit = require_real_unit_interval(topology_state),
         out = unary(require_plane_complement(topology_state), c),
         mul = require_real_mul(topology_state),
         le = require_real_le(topology_state);
  Theorem given = logic_assume(g), cont = logic_and_left(given),
          rest = logic_and_right(given), prefix = logic_and_left(rest),
          point = logic_and_right(rest);
  proof_profile_enter("outside prefix preimage");
  cont = topology_matched(
      cont, unary(require_real_complex_continuous(topology_state), f));
  prefix = topology_matched(
      prefix, term(require_curve_outside_prefix(topology_state), f, c));
  Theorem ex = af_preimage(f, p, logic_and_left(point));
  Symbol t = fol_witness(get_thm(ex)->y, true);
  Theorem preimage = fol_exists_eliminate(ex), tm = logic_and_left(preimage),
          value = logic_and_right(preimage);
  Theorem outside = ac_member_value(logic_and_right(point), value, out);
  Theorem absent = logic_and_right(
      fol_rewrite(outside, topology_complement_member(ac_value(f, t), c)));
  Symbol pref = term(require_prefix_curve(topology_state), f, t),
         image = ac_image(pref), q = set_subset_witness(image, out),
         h = term(boolean.And, g, set_in(q, image));
  Theorem qe = af_preimage(pref, q, logic_and_right(logic_assume(h)));
  Symbol u = fol_witness(get_thm(qe)->y, true);
  Theorem qp = fol_exists_eliminate(qe), um = logic_and_left(qp),
          qvalue = logic_and_right(qp), tt = logic_weaken(h, tm);
  Symbol product = term(mul, t, u);
  proof_profile_leave();
  proof_profile_enter("outside prefix scalar bounds");
  Theorem pm = topology_implication("unit-product", t, u, af_both(tt, um));
  Theorem ub = logic_and_right(fol_rewrite(um, subarc_unit_member(u))),
          tb = logic_and_right(fol_rewrite(tt, subarc_unit_member(t)));
  Theorem bound = real_order_multiply(topology_state, u, boolean.True, t,
                                      logic_and_right(ub), logic_and_left(tb));
  Theorem one = topology_chain(
      real_equation(topology_state, "real-mul-comm", boolean.True, t),
      real_equation(topology_state, "real-mul-one", t, t));
  Theorem fixed = fol_apply_bounded(
      logic_from_truth(h, real_truth(topology_state, "real-normalize", t, t)),
      subarc_real(t, tt), NULL);
  Theorem right = topology_equal_chain(topology_exact_under(h, one), fixed);
  bound = fol_rewrite(
      bound,
      proof_congruence(le, real_equation(topology_state, "real-mul-comm", u, t),
                       proof_refl(term(mul, boolean.True, t))));
  bound = fol_eq_rewrite_bounded(
      bound, topology_guarded_argument(le, right, product, true), NULL);
  Theorem typed = topology_curve_map_output(f, product, logic_weaken(h, cont),
                                            af_real_member(product, pm));
  Theorem tr = subarc_real(t, tm);
  Theorem eval = topology_implication("prefix-value", ac_pair(f, t), u,
                                      subarc_real(u, um));
  fol_fold_end(&uf);
  proof_profile_leave();
  proof_profile_enter("outside prefix use and path assembly");
  Theorem all = fol_rewrite(
      logic_weaken(h, prefix),
      topology_opened(require_curve_outside_prefix(topology_state), f, c));
  Theorem missing = fol_apply_bounded(
      fol_all_eliminate(all, ac_pair(product, t)),
      af_both(af_both(pm, tt), af_both(bound, logic_weaken(h, absent))), NULL);
  Theorem productOutside =
      fol_rewrite_reverse(af_both(typed, missing),
                          topology_complement_member(ac_value(f, product), c));
  qvalue = topology_equal_chain(qvalue, eval);
  Theorem member =
      ac_member_value(productOutside, logic_eq_symmetry(qvalue), out);
  Theorem sub = set_subset_intro(image, out, logic_curry(member));
  Theorem cp = topology_implication("continuous-prefix", f, t, cont);
  Theorem path = fol_rewrite_reverse(
      af_both(cp, sub),
      topology_opened(require_path_in(topology_state), pref, out));
  Theorem ends = topology_implication("prefix-endpoints", f, t, tr);
  Theorem last =
      topology_equal_chain(logic_and_right(ends), logic_eq_symmetry(value));
  Theorem def = topology_opened(require_path_joined(topology_state),
                                ac_pair(ac_value(f, boolean.False), p), out);
  Theorem result = fol_rewrite_reverse(
      fol_exists_intro(get_thm(def)->f, pref,
                       af_both(path, af_both(logic_and_left(ends), last))),
      def);
  proof_profile_leave();
  fol_operators_end(folds, 3);
  ac_end(&scopes);
  return result;
}
static Theorem outside_prefix_separated(void) {
  const char *deps[] = {"curve-outside-prefix-joined", "path-joined-symmetric",
                        "path-joined-transitive"};
  ac_prepare(deps, 3);
  ACScopes scopes;
  ac_begin(&scopes);
  FolFold fold;
  FolOperator op = {require_path_joined(topology_state), 0, 2};
  fol_operators_begin(&fold, 1, &op);
  ThmBody law = ac_law("outside-prefix-separated");
  Symbol g = law.x, f = boolean.P0, k = boolean.P1, c = Y,
         out = unary(require_plane_complement(topology_state), c),
         meet = set_intersect2(ac_image(f), ac_image(k)),
         p = set_subset_witness(meet, c),
         h = term(boolean.And, g, set_in(p, meet)),
         bad = term(boolean.And, h, unary(boolean.Not, set_in(p, c)));
  Theorem data = logic_weaken(bad, logic_assume(g)),
          cont = logic_and_left(data), rest = logic_and_right(data),
          prefix = logic_and_left(rest), nj = logic_and_right(rest);
  cont = topology_matched(
      cont, term(boolean.And,
                 unary(require_real_complex_continuous(topology_state), f),
                 unary(require_real_complex_continuous(topology_state), k)));
  Theorem members =
      fol_rewrite(logic_weaken(bad, logic_and_right(logic_assume(h))),
                  set_intersection_membership(p, ac_image(f), ac_image(k)));
  Theorem ex = af_preimage(f, p, logic_and_left(members));
  Symbol t = fol_witness(get_thm(ex)->y, true);
  Theorem pre = fol_exists_eliminate(ex);
  Theorem typed = topology_curve_map_output(
      f, t, logic_and_left(cont), af_real_member(t, logic_and_left(pre)));
  typed = ac_member_value(typed, logic_eq_symmetry(logic_and_right(pre)),
                          require_complex_set(topology_state));
  Theorem outside =
      fol_rewrite_reverse(af_both(typed, logic_and_right(logic_assume(bad))),
                          topology_complement_member(p, c));
  Theorem joined[2];
  Symbol curves[] = {f, k};
  for (unsigned i = 0; i < 2; ++i)
    joined[i] = topology_implication(
        "curve-outside-prefix-joined", ac_pair(curves[i], c), p,
        af_both(i ? logic_and_right(cont) : logic_and_left(cont),
                af_both(i ? logic_and_right(prefix) : logic_and_left(prefix),
                        af_both(i ? logic_and_right(members)
                                  : logic_and_left(members),
                                outside))));
  joined[1] = topology_implication("path-joined-symmetric",
                                   ac_pair(ac_value(k, boolean.False), p), out,
                                   joined[1]);
  Theorem together =
      topology_implication("path-joined-transitive",
                           ac_pair(ac_pair(ac_value(f, boolean.False), p),
                                   ac_value(k, boolean.False)),
                           out, af_both(joined[0], joined[1]));
  Theorem no = topology_negate_after_contradiction(logic_contradiction(
      together, topology_matched(nj, unary(boolean.Not, get_thm(together)->y)),
      boolean.False));
  no = fol_rewrite(no, proof_equation_symm(proof_instantiate(boolean.involution,
                                                             set_in(p, c), Y)));
  Theorem result = set_subset_intro(meet, c, logic_curry(no));
  fol_operators_end(&fold, 1);
  ac_end(&scopes);
  return result;
}

static Symbol af_pick(Symbol t, unsigned i) {
  return i == 0   ? unary(boolean.P0, t)
         : i == 1 ? unary(boolean.P0, unary(boolean.P1, t))
                  : unary(boolean.P1, unary(boolean.P1, t));
}
static Symbol af_triple(Symbol a, Symbol b, Symbol c) {
  return ac_pair(a, ac_pair(b, c));
}
static Theorem af_pack(Theorem *v, unsigned n) {
  if (n == 1)
    return *v;
  return af_both(af_pack(v, n / 2), af_pack(v + n / 2, n - n / 2));
}
static void af_unpack(Theorem t, Theorem *v, unsigned n) {
  if (n == 1) {
    *v = t;
    return;
  }
  af_unpack(logic_and_left(t), v, n / 2);
  af_unpack(logic_and_right(t), v + n / 2, n - n / 2);
}
static Theorem af_not_joined_swap(Symbol a, Symbol b, Symbol out, Theorem no) {
  Symbol g = get_thm(no)->x,
         bad = term(
             boolean.And, g,
             term(require_path_joined(topology_state), ac_pair(b, a), out));
  Theorem joined =
      topology_implication("path-joined-symmetric", ac_pair(b, a), out,
                           logic_and_right(logic_assume(bad)));
  return topology_negate_after_contradiction(
      logic_contradiction(joined, logic_weaken(bad, no), boolean.False));
}
static Theorem af_distinct(Symbol a, Symbol b, Symbol c, Theorem member,
                           Theorem no) {
  Symbol g = get_thm(no)->x,
         out = unary(require_plane_complement(topology_state), c),
         bad = term(boolean.And, g, eq_value(a, b));
  Theorem typed = logic_and_left(
      fol_rewrite(logic_weaken(bad, member), topology_complement_member(a, c)));
  Theorem joined =
      topology_implication("path-joined-reflexive", a, out,
                           af_both(typed, logic_weaken(bad, member)));
  Theorem pairEq = topology_guarded_argument(
      boolean.Pair, logic_and_right(logic_assume(bad)), a, true);
  joined = fol_eq_rewrite_bounded(
      joined,
      topology_guarded_argument(require_path_joined(topology_state), pairEq,
                                out, false),
      NULL);
  return topology_negate_after_contradiction(
      logic_contradiction(joined, logic_weaken(bad, no), boolean.False));
}
static Theorem three_component_access_family(void) {
  const char *deps[] = {
      "arc-joined-path-joined",     "outside-prefix-separated",
      "closed-curve-three-windows", "jordan-curve-access",
      "path-joined-reflexive",      "path-joined-symmetric"};
  ac_prepare(deps, 6);
  ACScopes scopes;
  ac_begin(&scopes);
  Symbol two = definition_numeral_u64(topology_state, 2),
         mid = term(require_rational_div(topology_state), boolean.True, two),
         family = require_three_component_access(topology_state),
         record = require_boundary_access(topology_state),
         pointsOp = require_three_complement_points(topology_state),
         windowsOp = require_closed_curve_windows(topology_state),
         windowFacts = require_three_boundary_windows(topology_state),
         joinedOp = require_path_joined(topology_state);
  FolOperator ops[] = {{family, 0, 2},        {record, 0, 2},
                       {pointsOp, 0, 2},      {windowsOp, 0, 1},
                       {windowFacts, 0, 2},   {joinedOp, 0, 2},
                       {sets.Disjoint, 0, 2}, {mid, 0, 0}};
  FolFold folds[8];
  fol_operators_begin(folds, 8, ops);
  ThmBody law = ac_law("three-component-access-family");
  Symbol g = law.x, f = X, c = ac_image(f),
         out = unary(require_plane_complement(topology_state), c),
         windows = unary(windowsOp, f), p[3], w[3], wi[3], mark[3];
  Theorem input = logic_assume(g), closed = logic_and_left(input),
          points = logic_and_right(input), pd[6], pm[3], nj[3][3] = {{0}},
          window[3], windowArc[3], windowSub[3], wd[3][3] = {{0}};
  proof_profile_enter("access family points and windows");
  points = topology_matched(points, term(pointsOp, c, Y));
  af_unpack(fol_rewrite(points, topology_opened(pointsOp, c, Y)), pd, 6);
  for (unsigned i = 0; i < 3; ++i) {
    p[i] = af_pick(Y, i);
    pm[i] = topology_matched(pd[i], set_in(p[i], out));
    w[i] = af_pick(windows, i);
    wi[i] = ac_image(w[i]);
    mark[i] = ac_value(w[i], mid);
  }
  unsigned index = 3;
  for (unsigned i = 0; i < 3; ++i)
    for (unsigned j = i + 1; j < 3; ++j)
      nj[i][j] = topology_matched(
          pd[index++],
          unary(boolean.Not, term(joinedOp, ac_pair(p[i], p[j]), out)));
  nj[2][0] = af_not_joined_swap(p[0], p[2], out, nj[0][2]);
  Theorem win =
      topology_implication("closed-curve-three-windows", f, f, closed);
  win = topology_matched(win, term(windowFacts, c, windows));
  Theorem winData = fol_rewrite(win, topology_opened(windowFacts, c, windows)),
          interior = logic_and_left(winData), tail = logic_and_right(winData),
          ws = logic_and_left(tail), ds = logic_and_left(logic_and_right(tail));
  window[0] = logic_and_left(ws);
  window[1] = logic_and_left(logic_and_right(ws));
  window[2] = logic_and_right(logic_and_right(ws));
  wd[0][1] = logic_and_left(ds);
  wd[0][2] = logic_and_left(logic_and_right(ds));
  wd[1][2] = logic_and_right(logic_and_right(ds));
  for (unsigned i = 0; i < 3; ++i) {
    windowArc[i] = logic_and_left(window[i]);
    windowSub[i] = logic_and_left(logic_and_right(window[i]));
    for (unsigned j = i + 1; j < 3; ++j) {
      wd[i][j] = topology_matched(wd[i][j], set_disjoint(wi[i], wi[j]));
      wd[j][i] = fol_rewrite(wd[i][j], set_disjoint_symmetric(wi[i], wi[j]));
    }
  }
  Theorem noArc[3], neq[3];
  for (unsigned i = 0; i < 3; ++i) {
    unsigned k = (i + 1) % 3;
    Symbol bad = term(
        boolean.And, g,
        term(require_arc_joined(topology_state), ac_pair(p[i], p[k]), out));
    Theorem path =
        topology_implication("arc-joined-path-joined", ac_pair(p[i], p[k]), out,
                             logic_and_right(logic_assume(bad)));
    noArc[i] = topology_negate_after_contradiction(
        logic_contradiction(path, logic_weaken(bad, nj[i][k]), boolean.False));
    neq[i] = af_distinct(p[i], p[k], c, pm[i], nj[i][k]);
    neq[i] =
        fol_rewrite(neq[i], proof_diagonal_congruence(
                                boolean.Not, eq_symmetric_values(p[i], p[k])));
  }
  proof_profile_leave();
  proof_profile_enter("nine boundary access witnesses");
  Symbol e[9], trace[9];
  Theorem records[9], continuity[9], start[9], contact[9], prefix[9];
  for (unsigned i = 0; i < 3; ++i)
    for (unsigned j = 0; j < 3; ++j) {
      unsigned k = (i + 1) % 3, r = 3 * i + j;
      Theorem accessLaw = topology_truth("jordan-curve-access",
                                         ac_pair(f, w[j]), ac_pair(mid, p[i]));
      ThmBody arrow = topology_application(get_thm(accessLaw)->f, boolean.Impl);
      Symbol separated = arrow.x;
      for (unsigned l = 0; l < 5; ++l)
        separated = topology_application(separated, boolean.And).y;
      Theorem sep = fol_exists_intro(separated, p[k],
                                     af_both(pm[k], af_both(neq[i], noArc[i])));
      Theorem given = af_both(
          closed, af_both(windowArc[j],
                          af_both(windowSub[j],
                                  af_both(interior, af_both(pm[i], sep)))));
      Theorem ex = bool_implication_transitive(
          topology_matched(given, arrow.x),
          proof_as_application(accessLaw, boolean.Impl, arrow.x, arrow.y));
      e[r] = fol_witness(get_thm(ex)->y, true);
      trace[r] = ac_image(e[r]);
      Theorem data = fol_exists_eliminate(ex), arc = logic_and_left(data),
              rest = logic_and_right(data), ends = logic_and_left(rest),
              other = logic_and_right(rest);
      start[r] = logic_and_left(ends);
      contact[r] = logic_and_left(other);
      prefix[r] = fol_rewrite_reverse(
          logic_and_right(other),
          topology_opened(require_curve_outside_prefix(topology_state), e[r],
                          c));
      continuity[r] = logic_and_left(fol_rewrite(
          arc, topology_opened(require_plane_arc(topology_state), e[r], e[r])));
      Symbol recordInput = ac_pair(c, ac_pair(p[i], ac_pair(wi[j], mark[j])));
      records[r] = fol_rewrite_reverse(
          af_both(arc, af_both(ends, af_both(contact[r], prefix[r]))),
          topology_opened(record, recordInput, e[r]));
    }
  proof_profile_leave();
  proof_profile_enter("access row and column intersections");
  Theorem facts[66];
  unsigned n = 0;
  facts[n++] = closed;
  facts[n++] = points;
  facts[n++] = win;
  for (unsigned i = 0; i < 9; ++i)
    facts[n++] = records[i];
  for (unsigned a = 0; a < 9; ++a)
    for (unsigned b = a + 1; b < 9; ++b)
      if (a / 3 != b / 3) {
        Theorem eq = logic_eq_congruence(boolean.Pair, start[a], start[b]);
        eq = topology_guarded_argument(joinedOp, eq, out, false);
        eq = fol_object_congruence(eq, unary(boolean.Not, context.Bvar0));
        Theorem no = fol_eq_rewrite_bounded(nj[a / 3][b / 3],
                                            logic_eq_symmetry(eq), NULL);
        facts[n++] = topology_implication(
            "outside-prefix-separated", ac_pair(e[a], e[b]), c,
            af_both(af_both(continuity[a], continuity[b]),
                    af_both(af_both(prefix[a], prefix[b]), no)));
      }
  for (unsigned a = 0; a < 9; ++a)
    for (unsigned b = a + 1; b < 9; ++b)
      if (a % 3 != b % 3) {
        facts[n++] = bool_implication_transitive(
            af_both(af_both(contact[a], contact[b]), wd[a % 3][b % 3]),
            set_intersection_bounds_disjoint(trace[a], trace[b], c, wi[a % 3],
                                             wi[b % 3]));
      }
  theory_require(n == 66, "access family contract width");
  proof_profile_leave();
  proof_profile_enter("access family tuple assembly");
  Symbol rows[3];
  for (unsigned i = 0; i < 3; ++i)
    rows[i] = af_triple(e[3 * i], e[3 * i + 1], e[3 * i + 2]);
  Symbol witness = af_triple(rows[0], rows[1], rows[2]);
  Theorem packed = fol_rewrite_reverse(
      af_pack(facts, n), topology_opened(family, ac_pair(f, Y), witness));
  Theorem result = fol_exists_intro(law.y, witness, packed);
  proof_profile_leave();
  fol_operators_end(folds, 8);
  ac_end(&scopes);
  return result;
}
