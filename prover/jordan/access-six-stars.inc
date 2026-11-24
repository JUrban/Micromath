#include "definitions/jordan/six-stars.h"
/* A bound on the original traces plus avoidance on a restricted trace. */
static Theorem sx_boundary_disjoint(Symbol a, Symbol b, Symbol oldA,
                                    Symbol oldB, Symbol q, Theorem as,
                                    Theorem bs, Theorem bound, Theorem avoid) {
  Theorem premise = af_both(af_both(as, bs), af_both(bound, avoid));
  return bool_implication_transitive(
      premise, set_restricted_intersection_disjoint(a, b, oldA, oldB, q));
}
static Theorem sx_restrict_disjoint(Symbol a, Symbol big, Symbol b, Theorem dis,
                                    Theorem sub) {
  return bool_implication_transitive(af_both(dis, sub),
                                     set_disjoint_subset(a, big, b));
}
static Theorem sx_distinct(Symbol a, Symbol b, Symbol p, Symbol q, Theorem dis,
                           Theorem pm, Theorem qm) {
  return bool_implication_transitive(af_both(dis, af_both(pm, qm)),
                                     set_disjoint_members_distinct(a, b, p, q));
}
static Theorem three_component_six_stars(void) {
  const char *deps[] = {"access-private-terminal-tails", "private-access-split",
                        "continuous-curve-compact", "compact-closed",
                        "curve-endpoints"};
  ac_prepare(deps, 5);
  ACScopes scopes;
  ac_begin(&scopes);
  Symbol family = require_three_component_access(topology_state),
         privateFamily = require_access_private_terminal_tails(topology_state),
         splitOp = require_private_access_split(topology_state),
         stars = require_six_arc_stars(topology_state),
         record = require_boundary_access(topology_state),
         windowsOp = require_closed_curve_windows(topology_state),
         windowsFacts = require_three_boundary_windows(topology_state),
         two = definition_numeral_u64(topology_state, 2),
         mid = term(require_rational_div(topology_state), boolean.True, two);
  FolOperator ops[] = {{family, 0, 2},
                       {privateFamily, 0, 2},
                       {splitOp, 0, 2},
                       {stars, 0, 2},
                       {record, 0, 2},
                       {windowsOp, 0, 1},
                       {windowsFacts, 0, 2},
                       {require_private_terminal_tail(topology_state), 0, 2},
                       {require_plane_closed(topology_state), 0, 1},
                       {require_plane_compact(topology_state), 0, 1},
                       {sets.Disjoint, 0, 2},
                       {sets.Union2, 0, 2},
                       {mid, 0, 0}};
  FolFold folds[13];
  fol_operators_begin(folds, 13, ops);
  ThmBody law = ac_law("three-component-six-stars");
  Symbol g = law.x, f = boolean.P0, points = boolean.P1, q = ac_image(f),
         windows = unary(windowsOp, f);
  Theorem given = logic_assume(g), facts[66], tails[9];
  af_unpack(fol_rewrite(given, topology_opened(family, X, Y)), facts, 66);
  Theorem priv =
      topology_implication("access-private-terminal-tails", X, Y, given);
  priv = fol_rewrite(priv, topology_opened(privateFamily, X, Y));
  af_unpack(logic_and_right(priv), tails, 9);
  proof_profile_enter("six stars boundary and nine splits");
  Theorem cont = logic_and_left(fol_rewrite(
      facts[0],
      topology_opened(require_simple_closed_curve(topology_state), f, f)));
  Theorem compact =
              topology_implication("continuous-curve-compact", f, f, cont),
          closed = topology_implication("compact-closed", q, q, compact);
  Theorem wd = fol_rewrite(
              topology_matched(facts[2], term(windowsFacts, q, windows)),
              topology_opened(windowsFacts, q, windows)),
          ws = logic_and_left(logic_and_right(wd));
  Theorem wr[] = {logic_and_left(ws), logic_and_left(logic_and_right(ws)),
                  logic_and_right(logic_and_right(ws))},
          markOn[3];
  Symbol w[3], wi[3], mark[3], p[3];
  for (unsigned j = 0; j < 3; ++j) {
    w[j] = af_pick(windows, j);
    wi[j] = ac_image(w[j]);
    mark[j] = ac_value(w[j], mid);
    p[j] = af_pick(points, j);
    Theorem rest = logic_and_right(wr[j]);
    markOn[j] = topology_subset_member(mark[j], wi[j], q, logic_and_left(rest),
                                       logic_and_right(rest));
  }
  Symbol e[9], ei[9], k[9], v[9], a[9], b[9], ai[9], bi[9], cut[9];
  Theorem starts[9], ends[9], arc[2][9], begin[2][9], finish[2][9], sub[2][9],
      avoid[2][9], exact[9], on[2][9];
  for (unsigned n = 0; n < 9; ++n) {
    e[n] = af_pick(af_pick(Y, n / 3), n % 3);
    ei[n] = ac_image(e[n]);
  }
  for (unsigned n = 0; n < 9; ++n) {
    unsigned i = n / 3, j = n % 3;
    Symbol input = ac_pair(q, ac_pair(p[i], ac_pair(wi[j], mark[j])));
    Theorem access =
        fol_rewrite(topology_matched(facts[3 + n], term(record, input, e[n])),
                    topology_opened(record, input, e[n]));
    Theorem oldArc = logic_and_left(access), rest = logic_and_right(access),
            endpoint = logic_and_left(rest),
            prefix = logic_and_right(logic_and_right(rest));
    starts[n] = logic_and_left(endpoint);
    ends[n] = logic_and_right(endpoint);
    k[n] = set_union2(ei[3 * i + (j + 1) % 3], ei[3 * i + (j + 2) % 3]);
    Theorem endOn = ac_member_value(markOn[j], logic_eq_symmetry(ends[n]), q);
    Theorem ex = topology_implication(
        "private-access-split", ac_pair(e[n], k[n]), q,
        af_both(oldArc,
                af_both(prefix, af_both(closed, af_both(endOn, tails[n])))));
    v[n] = fol_witness(get_thm(ex)->y, true);
    Theorem data = fol_exists_eliminate(ex),
            split = logic_and_right(logic_and_right(data));
    split = fol_rewrite(
        split, topology_opened(splitOp, ac_pair(e[n], v[n]), ac_pair(k[n], q)));
    Theorem arcs = logic_and_left(split);
    rest = logic_and_right(split);
    endpoint = logic_and_left(rest);
    rest = logic_and_right(rest);
    Theorem subs = logic_and_left(rest);
    rest = logic_and_right(rest);
    Theorem avoids = logic_and_left(rest);
    exact[n] = logic_and_right(rest);
    a[n] = unary(require_reversed_curve(topology_state),
                 term(require_subarc(topology_state), e[n],
                      ac_pair(v[n], boolean.False)));
    b[n] = unary(require_reversed_curve(topology_state),
                 term(require_subarc(topology_state), e[n],
                      ac_pair(v[n], boolean.True)));
    ai[n] = ac_image(a[n]);
    bi[n] = ac_image(b[n]);
    cut[n] = ac_value(e[n], v[n]);
    for (unsigned side = 0; side < 2; ++side) {
      arc[side][n] = side ? logic_and_right(arcs) : logic_and_left(arcs);
      Theorem ep = side ? logic_and_right(endpoint) : logic_and_left(endpoint);
      begin[side][n] =
          topology_equal_chain(logic_and_left(ep), side ? ends[n] : starts[n]);
      finish[side][n] = logic_and_right(ep);
      sub[side][n] = side ? logic_and_right(subs) : logic_and_left(subs);
      avoid[side][n] = side ? logic_and_right(avoids) : logic_and_left(avoids);
      Theorem curveEnds = logic_from_truth(
          g, topology_truth("curve-endpoints", side ? b[n] : a[n],
                            side ? b[n] : a[n]));
      on[side][n] = ac_member_value(logic_and_right(curveEnds), finish[side][n],
                                    side ? bi[n] : ai[n]);
    }
  }
  proof_profile_leave();
  proof_profile_enter("six stars intersection table");
  Theorem row[9][9] = {{0}}, oldDis[9][9] = {{0}}, aa[9][9] = {{0}},
          bb[9][9] = {{0}}, ab[9][9] = {{0}}, suffix[9][9] = {{0}};
  unsigned index = 12;
  for (unsigned n = 0; n < 9; ++n)
    for (unsigned m = n + 1; m < 9; ++m)
      if (n / 3 != m / 3) {
        row[n][m] = topology_matched(
            facts[index++], set_subset(set_intersect2(ei[n], ei[m]), q));
        row[m][n] = fol_rewrite(
            row[n][m],
            proof_congruence(sets.Subset,
                             set_lattice_commutative(false, ei[n], ei[m]),
                             proof_refl(q)));
      }
  for (unsigned n = 0; n < 9; ++n)
    for (unsigned m = n + 1; m < 9; ++m)
      if (n % 3 != m % 3) {
        Theorem col = topology_matched(
            facts[index++], set_disjoint(set_intersect2(ei[n], ei[m]), q));
        if (n / 3 != m / 3) {
          oldDis[n][m] = bool_implication_transitive(
              af_both(row[n][m], col),
              set_separated_intersection_disjoint(ei[n], ei[m], q));
          oldDis[m][n] =
              fol_rewrite(oldDis[n][m], set_disjoint_symmetric(ei[n], ei[m]));
        }
      }
  theory_require(index == 66, "six stars family layout");
  for (unsigned n = 0; n < 9; ++n)
    for (unsigned m = 0; m < 9; ++m)
      if (n != m && n / 3 == m / 3) {
        unsigned j = n % 3, other1 = 3 * (n / 3) + (j + 1) % 3,
                 other2 = 3 * (n / 3) + (j + 2) % 3;
        Theorem part = ac_union_part(ei[other1], ei[other2], m == other2, g);
        suffix[n][m] =
            sx_restrict_disjoint(bi[n], k[n], ei[m], avoid[1][n], part);
      }
  for (unsigned n = 0; n < 9; ++n)
    for (unsigned m = 0; m < 9; ++m) {
      if (n / 3 != m / 3) {
        if (n < m)
          aa[n][m] =
              sx_boundary_disjoint(ai[n], ai[m], ei[n], ei[m], q, sub[0][n],
                                   sub[0][m], row[n][m], avoid[0][n]);
        ab[n][m] =
            sx_boundary_disjoint(ai[n], bi[m], ei[n], ei[m], q, sub[0][n],
                                 sub[1][m], row[n][m], avoid[0][n]);
      } else if (n != m) {
        Theorem dis =
            sx_restrict_disjoint(bi[m], ei[n], ai[n], suffix[m][n], sub[0][n]);
        ab[n][m] = fol_rewrite(dis, set_disjoint_symmetric(bi[m], ai[n]));
      }
      if (n % 3 != m % 3) {
        if (n > m) {
          bb[n][m] =
              fol_rewrite(bb[m][n], set_disjoint_symmetric(bi[m], bi[n]));
          continue;
        }
        if (n / 3 == m / 3)
          bb[n][m] = sx_restrict_disjoint(bi[n], ei[m], bi[m], suffix[n][m],
                                          sub[1][m]);
        else {
          Theorem one = sx_restrict_disjoint(ei[n], ei[m], bi[m], oldDis[n][m],
                                             sub[1][m]);
          one = fol_rewrite(one, set_disjoint_symmetric(ei[n], bi[m]));
          one = sx_restrict_disjoint(bi[m], ei[n], bi[n], one, sub[1][n]);
          bb[n][m] = fol_rewrite(one, set_disjoint_symmetric(bi[m], bi[n]));
        }
      }
    }
  proof_profile_leave();
  proof_profile_enter("six stars labels and assembly");
  Theorem output[210];
  unsigned count = 0;
  Symbol rowTuple, columnTuple, rows[3], cols[3];
  for (unsigned side = 0; side < 2; ++side)
    for (unsigned i = 0; i < 3; ++i) {
      for (unsigned j = 0; j < 3; ++j) {
        unsigned n = side ? 3 * j + i : 3 * i + j;
        output[count++] = arc[side][n];
        if (j) {
          unsigned first = side ? i : 3 * i;
          output[count++] = topology_equal_chain(
              begin[side][n], logic_eq_symmetry(begin[side][first]));
        }
      }
      if (!side)
        rows[i] = af_triple(a[3 * i], a[3 * i + 1], a[3 * i + 2]);
      else
        cols[i] = af_triple(b[i], b[3 + i], b[6 + i]);
    }
  for (unsigned n = 0; n < 9; ++n) {
    output[count++] =
        topology_equal_chain(finish[1][n], logic_eq_symmetry(finish[0][n]));
    for (unsigned m = 0; m < n; ++m) {
      unsigned side = m / 3 == n / 3;
      Theorem dis = side ? bb[m][n] : aa[m][n];
      Symbol si = side ? bi[m] : ai[m], sj = side ? bi[n] : ai[n];
      Theorem ne =
          sx_distinct(si, sj, cut[m], cut[n], dis, on[side][m], on[side][n]);
      ne = fol_eq_rewrite_bounded(
          ne,
          fol_object_congruence(
              logic_eq_symmetry(finish[0][m]),
              unary(boolean.Not, eq_value(context.Bvar0, ctx_lift(cut[n])))),
          NULL);
      ne = fol_eq_rewrite_bounded(
          ne,
          fol_object_congruence(
              logic_eq_symmetry(finish[0][n]),
              unary(boolean.Not,
                    eq_value(ctx_lift(ac_value(a[m], boolean.True)),
                             context.Bvar0))),
          NULL);
      output[count++] = ne;
    }
  }
  for (unsigned side = 0; side < 2; ++side)
    for (unsigned i = 0; i < 3; ++i)
      for (unsigned k0 = i + 1; k0 < 3; ++k0)
        for (unsigned j = 0; j < 3; ++j)
          for (unsigned l = 0; l < 3; ++l)
            output[count++] =
                side ? bb[3 * j + i][3 * l + k0] : aa[3 * i + j][3 * k0 + l];
  for (unsigned i = 0; i < 3; ++i)
    for (unsigned j = 0; j < 3; ++j)
      for (unsigned k0 = 0; k0 < 3; ++k0)
        for (unsigned l = 0; l < 3; ++l) {
          unsigned n = 3 * i + j, m = 3 * k0 + l;
          output[count++] = n == m
                                ? fol_eq_rewrite_bounded(
                                      exact[n],
                                      topology_guarded_argument(
                                          equality_axioms.Eq,
                                          fol_object_congruence(
                                              logic_eq_symmetry(finish[0][n]),
                                              set_singleton(context.Bvar0)),
                                          set_intersect2(ai[n], bi[n]), true),
                                      NULL)
                                : ab[n][m];
        }
  theory_require(count == 210, "six stars output width");
  rowTuple = af_triple(rows[0], rows[1], rows[2]);
  columnTuple = af_triple(cols[0], cols[1], cols[2]);
  Theorem packed = fol_rewrite_reverse(
      af_pack(output, count), topology_opened(stars, rowTuple, columnTuple));
  Theorem result =
      fol_exists_intro(law.y, ac_pair(rowTuple, columnTuple), packed);
  proof_profile_leave();
  fol_operators_end(folds, 13);
  ac_end(&scopes);
  return result;
}
