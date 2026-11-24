#include "definitions/jordan/terminal-tails.h"

/* The columns exclude boundary contacts even when the other two traces are
 * taken together. Keep this set calculation outside the parameter proof. */
static Theorem pt_column_union(Symbol a, Symbol b, Symbol d, Symbol c,
                               Theorem ab, Theorem ad) {
  Theorem ba = fol_rewrite(
      ab, proof_congruence(sets.Disjoint, set_lattice_commutative(false, a, b),
                           proof_refl(c)));
  Theorem da = fol_rewrite(
      ad, proof_congruence(sets.Disjoint, set_lattice_commutative(false, a, d),
                           proof_refl(c)));
  Theorem result = bool_implication_transitive(
      af_both(ba, da),
      set_disjoint_union(set_intersect2(b, a), set_intersect2(d, a), c));
  Theorem meet =
      topology_chain(set_lattice_commutative(false, a, set_union2(b, d)),
                     set_lattice_distributive(false, b, d, a));
  return fol_rewrite_reverse(
      result, proof_congruence(sets.Disjoint, meet, proof_refl(c)));
}
static Theorem access_private_terminal_tails_law(void) {
  const char *deps[] = {"last-contact-restriction", "arc-compact",
                        "compact-union", "compact-closed", "curve-endpoints"};
  ac_prepare(deps, 5);
  ACScopes scopes;
  ac_begin(&scopes);
  Symbol family = require_three_component_access(topology_state),
         record = require_boundary_access(topology_state),
         windowsOp = require_closed_curve_windows(topology_state),
         windowFacts = require_three_boundary_windows(topology_state),
         last = require_last_contact_parameter(topology_state),
         tail = require_last_contact_arc(topology_state),
         contact = require_terminal_contact(topology_state),
         private = require_private_terminal_tail(topology_state),
         resultOp = require_access_private_terminal_tails(topology_state),
         compact = require_plane_compact(topology_state),
         two = definition_numeral_u64(topology_state, 2),
         mid = term(require_rational_div(topology_state), boolean.True, two);
  FolOperator ops[] = {{family, 0, 2},
                       {record, 0, 2},
                       {windowsOp, 0, 1},
                       {windowFacts, 0, 2},
                       {last, 0, 2},
                       {tail, 0, 2},
                       {contact, 0, 2},
                       {private, 0, 2},
                       {resultOp, 0, 2},
                       {compact, 0, 1},
                       {require_plane_closed(topology_state), 0, 1},
                       {sets.Disjoint, 0, 2},
                       {sets.Union2, 0, 2},
                       {mid, 0, 0}};
  FolFold folds[14];
  fol_operators_begin(folds, 14, ops);
  ThmBody law = ac_law("access-private-terminal-tails");
  Symbol g = law.x, f = boolean.P0, points = boolean.P1, c = ac_image(f),
         windows = unary(windowsOp, f),
         complex = require_complex_set(topology_state);
  Theorem given = logic_assume(g), facts[66];
  af_unpack(fol_rewrite(given, topology_opened(family, X, Y)), facts, 66);
  proof_profile_enter("private tails shared endpoint and column data");
  Theorem win = topology_matched(facts[2], term(windowFacts, c, windows));
  Theorem wd = fol_rewrite(win, topology_opened(windowFacts, c, windows)),
          ws = logic_and_left(logic_and_right(wd));
  Theorem wrecords[] = {logic_and_left(ws), logic_and_left(logic_and_right(ws)),
                        logic_and_right(logic_and_right(ws))};
  Symbol w[3], wi[3], mark[3], p[3], e[9], im[9];
  Theorem markOn[3], arc[9], ends[9], start[9], finish[9], compactImage[9],
      imageType[9], column[9][9] = {{0}};
  for (unsigned j = 0; j < 3; ++j) {
    w[j] = af_pick(windows, j);
    wi[j] = ac_image(w[j]);
    mark[j] = ac_value(w[j], mid);
    p[j] = af_pick(points, j);
    Theorem rest = logic_and_right(wrecords[j]);
    markOn[j] = topology_subset_member(mark[j], wi[j], c, logic_and_left(rest),
                                       logic_and_right(rest));
  }
  for (unsigned i = 0; i < 3; ++i)
    for (unsigned j = 0; j < 3; ++j) {
      unsigned n = 3 * i + j;
      e[n] = af_pick(af_pick(Y, i), j);
      im[n] = ac_image(e[n]);
      Symbol input = ac_pair(c, ac_pair(p[i], ac_pair(wi[j], mark[j])));
      Theorem data =
          fol_rewrite(topology_matched(facts[3 + n], term(record, input, e[n])),
                      topology_opened(record, input, e[n]));
      arc[n] = logic_and_left(data);
      Theorem endpoint = logic_and_left(logic_and_right(data));
      start[n] = logic_and_left(endpoint);
      finish[n] = logic_and_right(endpoint);
      ends[n] =
          logic_from_truth(g, topology_truth("curve-endpoints", e[n], e[n]));
      /* Earlier curve preparation can preserve a named endpoint function.
       * Align its actual defining equality before strict set-rule application. */
      ends[n] = topology_matched(
          ends[n], term(boolean.And,
                        set_in(ac_value(e[n], boolean.False), im[n]),
                        set_in(ac_value(e[n], boolean.True), im[n])));
      compactImage[n] = topology_implication("arc-compact", e[n], e[n], arc[n]);
      imageType[n] = logic_and_left(
          fol_rewrite(compactImage[n], topology_opened(compact, im[n], im[n])));
    }
  unsigned index = 39;
  for (unsigned a = 0; a < 9; ++a)
    for (unsigned b = a + 1; b < 9; ++b)
      if (a % 3 != b % 3) {
        column[a][b] = topology_matched(
            facts[index++], set_disjoint(set_intersect2(im[a], im[b]), c));
        if (a / 3 == b / 3)
          column[b][a] = fol_rewrite(
              column[a][b],
              proof_congruence(sets.Disjoint,
                               set_lattice_commutative(false, im[a], im[b]),
                               proof_refl(c)));
      }
  theory_require(index == 66, "private tails column layout");
  proof_profile_leave();
  Theorem records[9];
  for (unsigned i = 0; i < 3; ++i)
    for (unsigned j = 0; j < 3; ++j) {
      unsigned n = 3 * i + j, b = 3 * i + (j + 1) % 3, d = 3 * i + (j + 2) % 3;
      Symbol k = set_union2(im[b], im[d]),
             intersection = set_intersect2(im[n], k),
             end = ac_value(e[n], boolean.True),
             begin = ac_value(e[n], boolean.False);
      proof_profile_enter("private tail closed obstacle and excluded endpoint");
      Theorem kc =
          topology_implication("compact-union", im[b], im[d],
                               af_both(compactImage[b], compactImage[d]));
      Theorem closed = topology_implication("compact-closed", k, k, kc);
      Theorem separated =
          pt_column_union(im[n], im[b], im[d], c, column[n][b], column[n][d]);
      Theorem common =
          ac_member_value(logic_and_left(ends[b]), start[b], im[b]);
      common = fol_rewrite_reverse(
          logic_or_intro(common, set_in(p[i], im[d]), false),
          set_union2_membership(p[i], im[b], im[d]));
      common = ac_member_value(common, logic_eq_symmetry(start[n]), k);
      Symbol bad = term(boolean.And, g, set_disjoint(im[n], k));
      Theorem no = set_disjoint_member(
          im[n], k, begin, logic_and_right(logic_assume(bad)),
          logic_weaken(bad, logic_and_left(ends[n])));
      Theorem meets = topology_negate_after_contradiction(
          logic_contradiction(logic_weaken(bad, common), no, boolean.False));
      Theorem endOn =
          ac_member_value(markOn[j], logic_eq_symmetry(finish[n]), c);
      bad = term(boolean.And, g, set_in(end, k));
      Theorem endMeet = fol_rewrite_reverse(
          af_both(logic_weaken(bad, logic_and_right(ends[n])),
                  logic_and_right(logic_assume(bad))),
          set_intersection_membership(end, im[n], k));
      no = set_disjoint_member(intersection, c, end,
                               logic_weaken(bad, separated), endMeet);
      Theorem excluded = topology_negate_after_contradiction(
          logic_contradiction(logic_weaken(bad, endOn), no, boolean.False));
      proof_profile_leave();
      proof_profile_enter("private tail last contact and outside point");
      Theorem terminal = topology_implication(
          "last-contact-restriction", e[n], k,
          af_both(arc[n], af_both(closed, af_both(excluded, meets))));
      Theorem data = fol_rewrite(terminal, topology_opened(contact, e[n], k)),
              rest = logic_and_right(logic_and_right(data)),
              tailEnds = logic_and_left(rest);
      rest = logic_and_right(rest);
      Theorem hit = logic_and_left(rest),
              sub = logic_and_left(logic_and_right(rest));
      Symbol t = term(last, e[n], k), h = term(tail, e[n], k),
             point = ac_value(e[n], t);
      Theorem he = logic_from_truth(g, topology_truth("curve-endpoints", h, h));
      Theorem pointOn = ac_member_value(logic_and_left(he),
                                        logic_and_left(tailEnds), ac_image(h));
      pointOn = topology_subset_member(point, ac_image(h), im[n], sub, pointOn);
      Theorem pointMeet = fol_rewrite_reverse(
          af_both(pointOn, hit), set_intersection_membership(point, im[n], k));
      Theorem absent =
          set_disjoint_member(intersection, c, point, separated, pointMeet);
      Theorem typed =
          topology_subset_member(point, im[n], complex, imageType[n], pointOn);
      Theorem outside = fol_rewrite_reverse(
          af_both(typed, absent), topology_complement_member(point, c));
      records[n] =
          fol_rewrite_reverse(af_both(terminal, outside),
                              topology_opened(private, ac_pair(e[n], k), c));
      proof_profile_leave();
    }
  Theorem result = fol_rewrite_reverse(af_both(given, af_pack(records, 9)),
                                       topology_opened(resultOp, X, Y));
  fol_operators_end(folds, 14);
  ac_end(&scopes);
  return result;
}
