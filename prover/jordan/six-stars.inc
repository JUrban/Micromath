#include "definitions/jordan/six-stars.h"
#include "definitions/jordan/star-surgery.h"
#include "prover/arithmetic/numerals.h"
/* Fixed incidence tables select proved facts; no geometric assertion is
 * inferred from a host-language index. All restrictions use set theorems. */
typedef struct {
  Symbol g, old[6][3], oi[6][3], leaf[6][3], total[6], curve[6][3], image[6][3],
      center[6];
  Theorem raw, arc[6][3], starts[6][3], matched[3][3], od[18][18], oe[3][3],
      newArc[6][3], start[6][3], end[6][3], sub[6][3], avoid[6][3][3],
      neq[6][3], contact[6][3][3], centerOn[6][3], td[6][6], cross[3][3],
      cd[18][18];
  Realization r;
} SixStars;
static Symbol ss_pick(Symbol t, unsigned i) {
  return i == 0   ? unary(boolean.P0, t)
         : i == 1 ? unary(boolean.P0, unary(boolean.P1, t))
                  : unary(boolean.P1, unary(boolean.P1, t));
}
static Symbol ss_at(Symbol f, bool end) {
  return term(require_graph_apply(topology_state), f,
              end ? boolean.True : boolean.False);
}
static Symbol ss_image(Symbol f) {
  return unary(require_curve_image(topology_state), f);
}
static Theorem ss_and(Theorem a, Theorem b) {
  return bool_implications_conjoin(a, b);
}
static Theorem ss_rw(Theorem t, Theorem eq) {
  return fol_eq_rewrite_bounded(t, eq, NULL);
}
static Theorem ss_point(Theorem t, Theorem eq, Symbol set) {
  return ss_rw(t, topology_guarded_argument(sets.In, eq, set, false));
}
static Theorem ss_false(Theorem t, Theorem no, Symbol target) {
  return logic_contradiction(
      t, topology_matched(no, unary(boolean.Not, get_thm(t)->y)), target);
}
static Theorem ss_eq_bound(Symbol a, Symbol b, Symbol p, Theorem eq) {
  eq = topology_matched(eq, eq_value(set_intersect2(a, b), set_singleton(p)));
  Symbol g = get_thm(eq)->x, single = set_singleton(p);
  return ss_rw(logic_from_truth(g, set_subset_reflexive(single)),
               topology_guarded_argument(sets.Subset, logic_eq_symmetry(eq),
                                         single, false));
}
static Theorem ss_bound_swap(Symbol a, Symbol b, Symbol t, Theorem bound) {
  return fol_rewrite(
      bound, proof_congruence(sets.Subset, set_lattice_commutative(false, a, b),
                              proof_refl(t)));
}
static Theorem ss_bound_restrict(Symbol a, Symbol b, Symbol c, Symbol d,
                                 Symbol target, Theorem ac, Theorem bd,
                                 Theorem bound) {
  Theorem sub = bool_implication_transitive(
      ss_and(ac, bd), set_intersection_monotone(a, b, c, d));
  return topology_subset_chain(set_intersect2(a, b), set_intersect2(c, d),
                               target, sub, bound);
}
static Theorem ss_dis_restrict(Symbol a, Symbol b, Symbol c, Symbol d,
                               Theorem ab, Theorem ca, Theorem db) {
  Theorem ad =
      bool_implication_transitive(ss_and(ab, db), set_disjoint_subset(a, b, d));
  Theorem da = fol_rewrite(ad, set_disjoint_symmetric(a, d)),
          dc = bool_implication_transitive(ss_and(da, ca),
                                           set_disjoint_subset(d, a, c));
  return fol_rewrite(dc, set_disjoint_symmetric(d, c));
}
static Theorem ss_union_dis(Symbol *a, Symbol b, Theorem *t) {
  Theorem tail = bool_implication_transitive(ss_and(t[1], t[2]),
                                             set_disjoint_union(a[1], a[2], b));
  return bool_implication_transitive(
      ss_and(t[0], tail), set_disjoint_union(a[0], set_union2(a[1], a[2]), b));
}
static Theorem ss_union_bound(Symbol *a, Symbol b, Symbol target, Theorem *t) {
  Theorem tail = bool_implication_transitive(
      ss_and(t[1], t[2]), set_intersection_union_bound(a[1], a[2], b, target));
  return bool_implication_transitive(
      ss_and(t[0], tail),
      set_intersection_union_bound(a[0], set_union2(a[1], a[2]), b, target));
}
static Theorem ss_old_dis(SixStars *v, unsigned i, unsigned j, unsigned k,
                          unsigned l) {
  unsigned a = 3 * i + j, b = 3 * k + l;
  if (v->od[a][b])
    return v->od[a][b];
  return v->od[a][b] = fol_rewrite(
             v->od[b][a], set_disjoint_symmetric(v->oi[k][l], v->oi[i][j]));
}
static void ss_read(SixStars *v) {
  Theorem facts[210];
  rl_unpack(v->raw, facts, 210);
  unsigned n = 0;
  for (unsigned i = 0; i < 6; ++i) {
    Symbol triple = ss_pick(i < 3 ? X : Y, i % 3);
    for (unsigned j = 0; j < 3; ++j) {
      v->old[i][j] = ss_pick(triple, j);
      v->oi[i][j] = ss_image(v->old[i][j]);
      v->leaf[i][j] = ss_at(v->old[i][j], true);
      v->arc[i][j] = topology_matched(
          facts[n++], unary(require_plane_arc(topology_state), v->old[i][j]));
      v->starts[i][j] =
          j ? topology_matched(facts[n++], eq_value(ss_at(v->old[i][j], false),
                                                    ss_at(v->old[i][0], false)))
            : topology_exact_under(v->g,
                                   proof_refl(ss_at(v->old[i][0], false)));
    }
    v->total[i] = set_union2(v->oi[i][0], set_union2(v->oi[i][1], v->oi[i][2]));
  }
  for (unsigned e = 0; e < 9; ++e) {
    unsigned i = e / 3, j = e % 3;
    v->matched[i][j] = topology_matched(
        facts[n++], eq_value(v->leaf[3 + j][i], v->leaf[i][j]));
    n += e;
  }
  for (unsigned side = 0; side < 2; ++side)
    for (unsigned i = 0; i < 3; ++i)
      for (unsigned k = i + 1; k < 3; ++k)
        for (unsigned j = 0; j < 3; ++j)
          for (unsigned l = 0; l < 3; ++l) {
            unsigned a = 3 * side + i, b = 3 * side + k;
            v->od[3 * a + j][3 * b + l] = topology_matched(
                facts[n++], set_disjoint(v->oi[a][j], v->oi[b][l]));
          }
  for (unsigned i = 0; i < 3; ++i)
    for (unsigned j = 0; j < 3; ++j)
      for (unsigned k = 0; k < 3; ++k)
        for (unsigned l = 0; l < 3; ++l) {
          if (i == k && j == l)
            v->oe[i][j] = topology_matched(
                facts[n++],
                eq_value(set_intersect2(v->oi[i][j], v->oi[3 + l][k]),
                         set_singleton(v->leaf[i][j])));
          else
            v->od[3 * i + j][3 * (3 + l) + k] = topology_matched(
                facts[n++], set_disjoint(v->oi[i][j], v->oi[3 + l][k]));
        }
  if (n != 210) {
    fputs("six-star contract field count\n", stderr);
    exit(1);
  }
}
/* Complete-star exclusions survive any extraction inside these unions. */
static void ss_covers(SixStars *v) {
  for (unsigned i = 0; i < 6; ++i)
    for (unsigned k = i + 1; k < 6; ++k) {
      Theorem cols[3];
      if (i / 3 == k / 3) {
        for (unsigned l = 0; l < 3; ++l) {
          Theorem rows[3];
          for (unsigned j = 0; j < 3; ++j)
            rows[j] = ss_old_dis(v, i, j, k, l);
          cols[l] =
              fol_rewrite(ss_union_dis(v->oi[i], v->oi[k][l], rows),
                          set_disjoint_symmetric(v->total[i], v->oi[k][l]));
        }
        v->td[i][k] =
            fol_rewrite(ss_union_dis(v->oi[k], v->total[i], cols),
                        set_disjoint_symmetric(v->total[k], v->total[i]));
      } else {
        unsigned col = k - 3;
        Symbol target = set_singleton(v->leaf[i][col]);
        for (unsigned l = 0; l < 3; ++l) {
          Theorem rows[3];
          for (unsigned j = 0; j < 3; ++j)
            rows[j] = (j == col && l == i)
                          ? ss_eq_bound(v->oi[i][j], v->oi[k][l],
                                        v->leaf[i][col], v->oe[i][col])
                          : bool_implication_transitive(
                                ss_old_dis(v, i, j, k, l),
                                set_disjoint_intersection_subset(
                                    v->oi[i][j], v->oi[k][l], target));
          cols[l] = ss_bound_swap(
              v->total[i], v->oi[k][l], target,
              ss_union_bound(v->oi[i], v->oi[k][l], target, rows));
        }
        v->cross[i][col] =
            ss_bound_swap(v->total[k], v->total[i], target,
                          ss_union_bound(v->oi[k], v->total[i], target, cols));
      }
    }
}
static void ss_extract(SixStars *v, unsigned i) {
  Theorem absent[3][3];
  for (unsigned j = 0; j < 3; ++j)
    for (unsigned l = 0; l < 3; ++l)
      if (j != l) {
        unsigned k = i < 3 ? 3 + l : l, m = i % 3;
        Theorem on = logic_and_right(logic_from_truth(
                    v->g, topology_truth("curve-endpoints", v->old[k][m],
                                         v->old[k][m]))),
                eq = i < 3 ? v->matched[i][l]
                           : logic_eq_symmetry(v->matched[l][i - 3]);
        on = ss_point(on, eq, v->oi[k][m]);
        Theorem dis = ss_old_dis(v, k, m, i, j);
        absent[j][l] = set_disjoint_member(v->oi[k][m], v->oi[i][j],
                                           v->leaf[i][l], dis, on);
      }
  Symbol tuple = term(boolean.Pair, v->old[i][0],
                      term(boolean.Pair, v->old[i][1], v->old[i][2]));
  Theorem arms =
      ss_and(ss_and(v->arc[i][0], ss_and(v->arc[i][1], v->arc[i][2])),
             ss_and(ss_and(v->starts[i][1], v->starts[i][2]),
                    ss_and(ss_and(absent[0][1], absent[0][2]),
                           ss_and(ss_and(absent[1][0], absent[1][2]),
                                  ss_and(absent[2][0], absent[2][1])))));
  arms = fol_rewrite_reverse(
      arms,
      topology_opened(require_three_arc_arms(topology_state), tuple, tuple));
  Theorem ex = topology_implication(
      "three-arcs-disjoint-star", v->old[i][0],
      term(boolean.Pair, v->old[i][1], v->old[i][2]), arms);
  Symbol w = fol_witness(get_thm(ex)->y, true);
  Theorem props = fol_exists_eliminate(ex), star = logic_and_left(props),
          rest = logic_and_right(props), ends = logic_and_left(rest),
          subs = logic_and_right(rest),
          raw = fol_rewrite(
              star,
              topology_opened(require_three_arc_star(topology_state), w, w)),
          aa = logic_and_left(raw), r = logic_and_right(raw),
          starts = logic_and_left(r);
  r = logic_and_right(r);
  Theorem distinct = logic_and_left(r), contacts = logic_and_right(r),
          arm = topology_implication("three-arc-star-arms", w, w, star),
          avoids = logic_and_right(logic_and_right(fol_rewrite(
              arm,
              topology_opened(require_three_arc_arms(topology_state), w, w))));
  Theorem rows[3] = {logic_and_left(avoids),
                     logic_and_left(logic_and_right(avoids)),
                     logic_and_right(logic_and_right(avoids))};
  v->center[i] = ss_at(ss_pick(w, 0), false);
  for (unsigned j = 0; j < 3; ++j) {
    v->curve[i][j] = ss_pick(w, j);
    v->image[i][j] = ss_image(v->curve[i][j]);
    v->newArc[i][j] = j ? (j == 1 ? logic_and_left(logic_and_right(aa))
                                  : logic_and_right(logic_and_right(aa)))
                        : logic_and_left(aa);
    v->start[i][j] =
        j ? (j == 1 ? logic_and_left(starts) : logic_and_right(starts))
          : topology_exact_under(v->g, proof_refl(v->center[i]));
    v->end[i][j] = j ? (j == 1 ? logic_and_left(logic_and_right(ends))
                               : logic_and_right(logic_and_right(ends)))
                     : logic_and_left(ends);
    v->sub[i][j] =
        topology_matched(j ? (j == 1 ? logic_and_left(logic_and_right(subs))
                                     : logic_and_right(logic_and_right(subs)))
                           : logic_and_left(subs),
                         set_subset(v->image[i][j], v->total[i]));
    v->neq[i][j] = j ? (j == 1 ? logic_and_left(logic_and_right(distinct))
                               : logic_and_right(logic_and_right(distinct)))
                     : logic_and_left(distinct);
    v->neq[i][j] = ss_rw(
        v->neq[i][j],
        fol_predicate_congruence(
            v->end[i][j], unary(boolean.Not, eq_value(ctx_lift(v->center[i]),
                                                      context.Bvar0))));
    unsigned n = 0;
    for (unsigned l = 0; l < 3; ++l)
      if (l != j) {
        Theorem t = n++ ? logic_and_right(rows[j]) : logic_and_left(rows[j]);
        v->avoid[i][j][l] =
            ss_rw(t, fol_predicate_congruence(
                         (l == 0   ? logic_and_left(ends)
                          : l == 1 ? logic_and_left(logic_and_right(ends))
                                   : logic_and_right(logic_and_right(ends))),
                         unary(boolean.Not, set_in(context.Bvar0,
                                                   ctx_lift(v->image[i][j])))));
      }
    v->centerOn[i][j] =
        ss_point(logic_and_left(logic_from_truth(
                     v->g, topology_truth("curve-endpoints", v->curve[i][j],
                                          v->curve[i][j]))),
                 v->start[i][j], v->image[i][j]);
  }
  v->contact[i][0][1] = logic_and_left(contacts);
  v->contact[i][0][2] = logic_and_left(logic_and_right(contacts));
  v->contact[i][1][2] = logic_and_right(logic_and_right(contacts));
}
static Theorem ss_new_dis(SixStars *v, unsigned i, unsigned j, unsigned k,
                          unsigned l) {
  unsigned a = 3 * i + j, b = 3 * k + l;
  if (v->cd[a][b])
    return v->cd[a][b];
  if (v->cd[b][a])
    return v->cd[a][b] =
               fol_rewrite(v->cd[b][a], set_disjoint_symmetric(v->image[k][l],
                                                               v->image[i][j]));
  if (i > k) {
    Theorem reverse = ss_new_dis(v, k, l, i, j);
    return v->cd[a][b] = fol_rewrite(
               reverse, set_disjoint_symmetric(v->image[k][l], v->image[i][j]));
  }
  if (i / 3 == k / 3)
    return v->cd[a][b] = ss_dis_restrict(
               v->total[i], v->total[k], v->image[i][j], v->image[k][l],
               v->td[i][k], v->sub[i][j], v->sub[k][l]);
  Symbol p = v->leaf[i][k - 3], ai = v->image[i][j], bi = v->image[k][l];
  Theorem bound =
      ss_bound_restrict(ai, bi, v->total[i], v->total[k], set_singleton(p),
                        v->sub[i][j], v->sub[k][l], v->cross[i][k - 3]);
  if (l != i) {
    Theorem absent =
        ss_rw(v->avoid[k][l][i],
              fol_predicate_congruence(
                  v->matched[i][k - 3],
                  unary(boolean.Not, set_in(context.Bvar0, ctx_lift(bi)))));
    return v->cd[a][b] = bool_implication_transitive(
               ss_and(bound, absent), set_disjoint_point(ai, bi, p));
  }
  bound = ss_bound_swap(ai, bi, set_singleton(p), bound);
  Theorem dis = bool_implication_transitive(
      ss_and(bound, v->avoid[i][j][k - 3]), set_disjoint_point(bi, ai, p));
  return v->cd[a][b] = fol_rewrite(dis, set_disjoint_symmetric(bi, ai));
}
static Theorem ss_point_apart(Symbol p, Symbol q, Symbol a, Symbol b,
                              Theorem dis, Theorem pa, Theorem qb) {
  Symbol g = get_thm(dis)->x, h = term(boolean.And, g, eq_value(p, q));
  Theorem hit = ss_point(logic_weaken(h, pa), logic_and_right(logic_assume(h)),
                         a),
          absent = set_disjoint_member(
              b, a, q,
              fol_rewrite(logic_weaken(h, dis), set_disjoint_symmetric(a, b)),
              logic_weaken(h, qb));
  return topology_negate_after_contradiction(
      ss_false(hit, absent, boolean.False));
}
/* An arbitrary three-element table as a list; values are proved once. */
static Symbol em_vertex_list(Realization *r, const Symbol points[3], Theorem *valid,
                      Theorem *domain, Theorem values[3], Theorem natural) {
  Symbol three = unary(require_successor(topology_state), sets.Two),
         b = context.Bvar0, ite = definition_symbol(topology_state, "ite.Ite"),
         body = ctx_lift(points[2]);
  for (int i = 1; i >= 0; --i)
    body = term(ite, eq_value(b, ctx_lift(r->embedding.index[i])),
                term(boolean.Pair, ctx_lift(points[i]), body));
  Symbol graph = fun_graph(topology_state, three, body),
         fn = require_function(topology_state),
         dom = require_function_domain(topology_state);
  Theorem function = fol_rewrite_reverse(
      logic_from_truth(r->g, fun_graph_function(topology_state, three, body)),
      topology_opened(fn, graph, graph));
  *domain = fol_rewrite_reverse(
      logic_from_truth(r->g, fun_graph_domain(topology_state, three, body)),
      proof_congruence(equality_axioms.Eq, topology_opened(dom, graph, graph),
                       proof_refl(three)));
  Theorem n = ss_rw(natural,
                    fol_predicate_congruence(
                        logic_eq_symmetry(*domain),
                        unary(require_natural(topology_state), context.Bvar0)));
  *valid = fol_rewrite_reverse(
      ss_and(function, n),
      topology_opened(require_is_list(topology_state), graph, graph));
  for (unsigned i = 0; i < 3; ++i) {
    Symbol index = r->embedding.index[i];
    Theorem value = topology_finite_label_value(three, body, index,
                                                r->embedding.bounds[i]);
    for (unsigned j = 0; j < 2; ++j) {
      ThmBody eq = topology_application(get_thm(value)->y, equality_axioms.Eq),
              t = topology_application(eq.y, ite),
              arms = topology_application(t.y, boolean.Pair);
      Theorem cond =
          i == j ? logic_from_truth(r->g, proof_equation(eq_reflexive(index)))
                 : em_index_unequal(&r->embedding, i, j);
      value = topology_equal_chain(
          value,
          bool_implication_transitive(
              cond, topology_paste_selection(t.x, arms.x, arms.y, i == j)));
      if (i == j)
        break;
    }
    values[i] = value;
  }
  return graph;
}
static Symbol ss_list(SixStars *v, unsigned side, Theorem *valid,
                      Theorem *domain, Theorem values[3], Theorem natural) {
  return em_vertex_list(&v->r,v->center+3*side,valid,domain,values,natural);
}
static Theorem ss_vertices(SixStars *v, Theorem natural) {
  Theorem lists[2], domains[2], values[6];
  Symbol list[2];
  for (unsigned side = 0; side < 2; ++side)
    list[side] = ss_list(v, side, &lists[side], &domains[side],
                         values + 3 * side, natural);
  v->r.vertices = term(boolean.Pair, list[0], list[1]);
  Theorem facts =
      ss_and(ss_and(lists[0], domains[0]), ss_and(lists[1], domains[1]));
  for (unsigned i = 0; i < 6; ++i) {
    v->r.t.point[i] = term(require_graph_apply(topology_state), list[i / 3],
                           v->r.embedding.index[i % 3]);
    Theorem cont = logic_and_left(
                fol_rewrite(v->newArc[i][0],
                            topology_opened(require_plane_arc(topology_state),
                                            v->curve[i][0], v->curve[i][0]))),
            zr = fol_rewrite_reverse(
                subarc_real_constant(boolean.False, v->g),
                real_equation(topology_state, "real-set-membership",
                              boolean.False, boolean.False)),
            typed = topology_curve_map_output(v->curve[i][0], boolean.False,
                                              cont, zr);
    typed = ss_point(typed, logic_eq_symmetry(values[i]),
                     require_complex_set(topology_state));
    facts = ss_and(facts, typed);
    for (unsigned k = 0; k < i; ++k) {
      unsigned armK = 0, armI = 0;
      if (k < 3 && i >= 3) {
        armK = (i - 3 + 1) % 3;
        armI = k;
      }
      Theorem dis = ss_new_dis(v, k, armK, i, armI),
              apart =
                  ss_point_apart(v->center[k], v->center[i], v->image[k][armK],
                                 v->image[i][armI], dis, v->centerOn[k][armK],
                                 v->centerOn[i][armI]);
      Theorem eq =
          logic_eq_congruence(boolean.Pair, logic_eq_symmetry(values[k]),
                              logic_eq_symmetry(values[i]));
      apart = ss_rw(apart,
                    fol_predicate_congruence(
                        eq, unary(boolean.Not,
                                  eq_value(unary(boolean.P0, context.Bvar0),
                                           unary(boolean.P1, context.Bvar0)))));
      facts = ss_and(facts, apart);
    }
  }
  /* Centers in all subsequent edge contracts are the evaluated list entries. */
  for (unsigned i = 0; i < 6; ++i)
    for (unsigned j = 0; j < 3; ++j)
      v->start[i][j] =
          topology_equal_chain(v->start[i][j], logic_eq_symmetry(values[i]));
  for (unsigned i = 0; i < 6; ++i)
    for (unsigned j = 0; j < 3; ++j)
      for (unsigned k = j + 1; k < 3; ++k)
        v->contact[i][j][k] =
            ss_rw(v->contact[i][j][k],
                  topology_guarded_argument(
                      equality_axioms.Eq,
                      fol_object_congruence(logic_eq_symmetry(values[i]),
                                            set_singleton(context.Bvar0)),
                      set_intersect2(v->image[i][j], v->image[i][k]), true));
  return fol_rewrite_reverse(
      facts, topology_opened(require_k33_vertices(topology_state),
                             v->r.vertices, v->r.vertices));
}
static Theorem ss_new_bound(SixStars *v, unsigned i, unsigned j, unsigned k,
                            unsigned l, Symbol target, Theorem single) {
  if (i == k) {
    unsigned a = j < l ? j : l, b = j < l ? l : j;
    Theorem eq = v->contact[i][a][b];
    if (j > l)
      eq = fol_rewrite(
          eq, proof_congruence(equality_axioms.Eq,
                               set_lattice_commutative(false, v->image[i][a],
                                                       v->image[i][b]),
                               proof_refl(set_singleton(v->r.t.point[i]))));
    return ss_rw(single,
                 topology_guarded_argument(sets.Subset, logic_eq_symmetry(eq),
                                           target, false));
  }
  return bool_implication_transitive(
      ss_new_dis(v, i, j, k, l),
      set_disjoint_intersection_subset(v->image[i][j], v->image[k][l], target));
}
static void ss_edges(SixStars *v) {
  Realization *r = &v->r;
  Symbol revOp = require_reversed_curve(topology_state),
         cat = require_concat_curve(topology_state);
  Theorem imageEq[9];
  Symbol covers[9];
  for (unsigned e = 0; e < 9; ++e) {
    unsigned i = e / 3, j = e % 3;
    Symbol a = v->curve[i][j], b = v->curve[3 + j][i], ai = v->image[i][j],
           bi = v->image[3 + j][i], p = v->leaf[i][j], rev = unary(revOp, b);
    Theorem re = logic_from_truth(v->g,
                                  topology_truth("reversed-endpoints", b, b)),
            reverse =
                topology_implication("arc-reversed", b, b, v->newArc[3 + j][i]),
            end = topology_equal_chain(v->end[3 + j][i], v->matched[i][j]),
            same = topology_equal_chain(v->end[i][j],
                                        logic_eq_symmetry(topology_equal_chain(
                                            logic_and_left(re), end))),
            ri = topology_exact_truth(topology_truth("reversed-image", b, b)),
            bound = ss_bound_restrict(ai, bi, v->total[i], v->total[3 + j],
                                      set_singleton(p), v->sub[i][j],
                                      v->sub[3 + j][i], v->cross[i][j]);
    bound = fol_rewrite(
        bound,
        proof_congruence(sets.Subset,
                         proof_congruence(require_intersection(topology_state),
                                          proof_refl(ai), proof_symm(ri)),
                         proof_refl(set_singleton(p))));
    bound =
        ss_rw(bound, topology_guarded_argument(
                         sets.Subset,
                         fol_object_congruence(logic_eq_symmetry(v->end[i][j]),
                                               set_singleton(context.Bvar0)),
                         set_intersect2(ai, ss_image(rev)), true));
    Theorem arc = topology_implication(
                "arc-concat", a, rev,
                ss_and(ss_and(v->newArc[i][j], reverse), ss_and(same, bound))),
            ends = logic_from_truth(v->g,
                                    topology_truth("concat-endpoints", a, rev)),
            start = topology_equal_chain(logic_and_left(ends), v->start[i][j]),
            last = topology_equal_chain(
                logic_and_right(ends),
                topology_equal_chain(logic_and_right(re), v->start[3 + j][i]));
    r->walk[e] = term(cat, a, rev);
    r->trace[e] = ss_image(r->walk[e]);
    r->shape[e] = ss_and(arc, ss_and(start, last));
    imageEq[e] = topology_implication("concat-image", a, rev, same);
    imageEq[e] = fol_rewrite(
        imageEq[e],
        proof_congruence(equality_axioms.Eq, proof_refl(r->trace[e]),
                         proof_congruence(sets.Union2, proof_refl(ai), ri)));
    covers[e] = set_union2(ai, bi);
  }
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned d = e + 1; d < 9; ++d) {
      unsigned ids[2] = {e / 3, 3 + e % 3}, ix[2] = {e % 3, e / 3},
               ks[2] = {d / 3, 3 + d % 3}, kx[2] = {d % 3, d / 3};
      Symbol ends0 = set_upair(r->t.point[ids[0]], r->t.point[ids[1]]),
             ends1 = set_upair(r->t.point[ks[0]], r->t.point[ks[1]]),
             target = set_intersect2(ends0, ends1);
      Theorem singleton = 0;
      if (ids[0] == ks[0] || ids[1] == ks[1]) {
        unsigned which = ids[0] == ks[0] ? 0 : 1;
        Symbol p = r->t.point[ids[which]];
        Theorem on = fol_rewrite_reverse(
            ss_and(rl_point_pair(p, r->t.point[ids[0]], r->t.point[ids[1]],
                                 which, v->g),
                   rl_point_pair(p, r->t.point[ks[0]], r->t.point[ks[1]], which,
                                 v->g)),
            set_intersection_membership(p, ends0, ends1));
        singleton = bool_implication_transitive(
            on, set_singleton_subset_member(p, target));
      }
      Theorem cols[2];
      for (unsigned b = 0; b < 2; ++b) {
        Theorem rows[2];
        for (unsigned a = 0; a < 2; ++a)
          rows[a] =
              ss_new_bound(v, ids[a], ix[a], ks[b], kx[b], target, singleton);
        Theorem col =
            rl_union_meet(v->image[ids[0]][ix[0]], v->image[ids[1]][ix[1]],
                          v->image[ks[b]][kx[b]], target, rows[0], rows[1]);
        cols[b] = ss_bound_swap(covers[e], v->image[ks[b]][kx[b]], target, col);
      }
      Theorem bound = ss_bound_swap(
          covers[d], covers[e], target,
          rl_union_meet(v->image[ks[0]][kx[0]], v->image[ks[1]][kx[1]],
                        covers[e], target, cols[0], cols[1]));
      Theorem eq = topology_equal_chain(
          topology_guarded_argument(require_intersection(topology_state),
                                    logic_eq_symmetry(imageEq[e]), covers[d],
                                    false),
          topology_guarded_argument(require_intersection(topology_state),
                                    logic_eq_symmetry(imageEq[d]), r->trace[e],
                                    true));
      r->contacts[e][d] = ss_rw(
          bound, topology_guarded_argument(sets.Subset, eq, target, false));
    }
}
static Theorem six_stars_k33_embedding(void) {
  const char *deps[] = {
      "three-arcs-disjoint-star", "three-arc-star-arms", "arc-concat",
      "concat-endpoints",         "concat-image",        "arc-reversed",
      "reversed-endpoints",       "reversed-image",      "curve-endpoints"};
  for (unsigned i = 0; i < sizeof(deps) / sizeof(*deps); ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  NumeralProver *np = numeral_prover_begin(topology_state);
  Theorem two = numeral_prove_natural(np, sets.Two);
  Theorem natural = topology_walk_set_apply(
      "nat-successor", sets.Two, sets.Two, logic_from_truth(boolean.True, two));
  numeral_prover_end(np);
  CollarScopes scopes;
  cc_begin(&scopes);
  FolFold folds[10];
  FolOperator ops[] = {{require_three_arc_arms(topology_state), 0, 1},
                       {require_three_arc_star(topology_state), 0, 1},
                       {require_six_arc_stars(topology_state), 0, 2},
                       {require_natural(topology_state), 0, 1},
                       {require_concat_curve(topology_state), 0, 2},
                       {require_reversed_curve(topology_state), 0, 1},
                       {require_function_graph(topology_state), 2, 2},
                       {sets.Union2, 0, 2},
                       {sets.Disjoint, 0, 2},
                       {require_real_unit_interval(topology_state), 0, 0}};
  fol_operators_begin(folds, 10, ops);
  ThmBody law = cc_law("six-stars-k33-embedding");
  SixStars v = {0};
  v.g = law.x;
  v.r.g = law.x;
  v.r.continuous = true;
  v.r.embedding.g = law.x;
  v.raw =
      fol_rewrite(logic_assume(law.x),
                  topology_opened(require_six_arc_stars(topology_state), X, Y));
  proof_profile_enter("six stars: input and trace unions");
  ss_read(&v);
  ss_covers(&v);
  proof_profile_leave();
  proof_profile_enter("six stars: six extractions");
  for (unsigned i = 0; i < 6; ++i)
    ss_extract(&v, i);
  proof_profile_leave();
  v.r.embedding.index[0] = boolean.False;
  v.r.embedding.index[1] = boolean.True;
  v.r.embedding.index[2] = sets.Two;
  em_indices(&v.r.embedding);
  for (unsigned e = 0; e < 9; ++e)
    v.r.t.index[e] = term(boolean.Pair, v.r.embedding.index[e / 3],
                          v.r.embedding.index[e % 3]);
  proof_profile_enter("six stars: vertex lists");
  Theorem vertices = ss_vertices(
      &v, bool_implication_transitive(
              logic_from_truth(v.g, proof_refl(boolean.True)), natural));
  proof_profile_leave();
  proof_profile_enter("six stars: nine edges and incidence");
  ss_edges(&v);
  proof_profile_leave();
  proof_profile_enter("six stars: indexed embedding");
  Theorem family = rl_graph(&v.r);
  rl_graph_contacts(&v.r);
  Theorem def = topology_opened(require_k33_embedding(topology_state),
                                v.r.vertices, v.r.family);
  ThmBody top = topology_application(get_thm(def)->f, boolean.And),
          tail = topology_application(top.y, boolean.And),
          alls = topology_application(tail.y, boolean.And);
  Theorem shapes = rl_all_shape(&v.r, alls.x),
          contacts = rl_all_contacts(&v.r, alls.y),
          embedding = fol_rewrite_reverse(
              ss_and(vertices, ss_and(family, ss_and(shapes, contacts))), def),
          result = fol_exists_intro(
              law.y, term(boolean.Pair, v.r.vertices, v.r.family), embedding);
  proof_profile_leave();
  fol_operators_end(folds, 10);
  cc_end(&scopes);
  return result;
}
