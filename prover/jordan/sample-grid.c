#include "definitions/jordan/two-connected.h"
#include "prover/topology/internal.h"

static Symbol sg_succ(Symbol x) {
  return unary(require_successor(topology_state), x);
}
static Symbol sg_coord(Symbol x, Symbol d) {
  return term(require_uniform_coordinate(topology_state), x, d);
}
static ThmBody sg_law(const char *name) {
  Symbol c =
      definition_require(topology_state, &jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c, X, Y))->f,
                              boolean.Impl);
}
typedef struct {
  FolFold base[12], named[16];
} SGScopes;
static void sg_scopes(SGScopes *s) {
  topology_uniform_scopes(s->base);
  FolOperator ops[] = {{require_uniform_coordinate(topology_state), 0, 2},
                       {require_uniform_axis(topology_state), 0, 2},
                       {require_uniform_window_record(topology_state), 0, 2},
                       {require_uniform_window_index(topology_state), 0, 2},
                       {require_next_coordinate(topology_state), 0, 2},
                       {require_natural(topology_state), 0, 1},
                       {require_successor(topology_state), 0, 1},
                       {require_real_add(topology_state), 0, 2},
                       {require_to_real(topology_state), 0, 1},
                       {require_real_less(topology_state), 0, 2},
                       {require_real_le(topology_state), 0, 2},
                       {require_grid_block(topology_state), 0, 1},
                       {require_grid_block_valid(topology_state), 0, 2},
                       {require_cell_edge_family(topology_state), 0, 1},
                       {require_grid_cell(topology_state), 0, 2},
                       {sets.Bigunion, 0, 1}};
  fol_operators_begin(s->named, 16, ops);
}
static void sg_end(SGScopes *s) {
  fol_operators_end(s->named, 16);
  topology_uniform_end(s->base);
}
static Theorem sg_finish(Theorem t, Symbol target) {
  FolFold u;
  fol_unfold_begin(&u, require_uniform_window_record(topology_state));
  t = topology_matched(t, target);
  fol_fold_end(&u);
  return t;
}
static Theorem sg_transitive(Symbol n, Theorem nat) {
  Theorem ordinal = logic_and_left(
      fol_rewrite(nat, topology_opened(require_natural(topology_state), n, n)));
  return topology_matched(
      logic_and_left(fol_rewrite(
          ordinal, topology_opened(require_ordinal(topology_state), n, n))),
      set_subset(set_bigunion(n), n));
}
static Theorem sg_next_natural(Symbol n, Theorem nat) {
  return topology_walk_set_apply("nat-successor", n, n, nat);
}
static void sg_prepare_indices(void) {
  const char *deps[] = {"nat-predecessor", "nat-successor", "nat-member",
                        "successor-membership"};
  for (unsigned i = 0; i < 4; ++i)
    require_set_theory_theorem(topology_state, set_theory_challenge(deps[i]));
}
static Theorem uniform_window_steps(void) {
  sg_prepare_indices();
  require_topology_theorem(topology_state,
                           jordan_challenge("uniform-coordinate-successor"));
  SGScopes s;
  sg_scopes(&s);
  ThmBody law = sg_law("uniform-window-steps");
  Symbol g = law.x, k = X, d = unary(boolean.P1, Y), p = set_bigunion(k),
         h = unary(boolean.P1, d),
         c = require_uniform_coordinate(topology_state),
         add = require_real_add(topology_state);
  Theorem given = logic_assume(g), nk = logic_and_left(given),
          pre = topology_walk_set_apply("nat-predecessor", k, k, given),
          np = logic_and_left(pre), sk = logic_and_right(pre),
          ns = sg_next_natural(k, nk);
  Theorem a = topology_implication("uniform-coordinate-successor", p, d, np),
          b = topology_implication("uniform-coordinate-successor", k, d, nk),
          z = topology_implication("uniform-coordinate-successor", sg_succ(k),
                                   d, ns);
  a = topology_equal_chain(
      topology_guarded_argument(c, logic_eq_symmetry(sk), d, false), a);
  Theorem result =
      bool_implications_conjoin(a, bool_implications_conjoin(b, z));
  (void)h;
  (void)add;
  result = sg_finish(result, law.y);
  sg_end(&s);
  return result;
}
static Theorem uniform_window_valid(void) {
  sg_prepare_indices();
  require_topology_theorem(topology_state,
                           jordan_challenge("uniform-axis-next"));
  SGScopes s;
  sg_scopes(&s);
  ThmBody law = sg_law("uniform-window-valid");
  Symbol g = law.x, k = X, n = unary(boolean.P0, Y), d = unary(boolean.P1, Y),
         p = set_bigunion(k),
         idx = require_uniform_window_index(topology_state),
         next = require_next_coordinate(topology_state),
         c = require_uniform_coordinate(topology_state),
         axis = term(require_uniform_axis(topology_state), n, d);
  Theorem given = logic_assume(g),
          parts =
              fol_rewrite(logic_and_left(given), topology_opened(idx, k, n)),
          nn = logic_and_left(parts), tail = logic_and_right(parts),
          nk = logic_and_left(tail),
          nonzero = logic_and_left(logic_and_right(tail)),
          sn = logic_and_right(logic_and_right(tail)),
          positive = logic_and_right(given);
  Theorem pre = topology_walk_set_apply("nat-predecessor", k, k,
                                        bool_implications_conjoin(nk, nonzero)),
          np = logic_and_left(pre), sk = logic_and_right(pre),
          trans = sg_transitive(n, nn);
  Theorem kn = set_theory_transitive_member(
      n, sg_succ(k), k, trans, sn,
      topology_ordinal_self_successor_member(k, g));
  Theorem pk = fol_eq_rewrite_bounded(
      topology_ordinal_self_successor_member(p, g),
      topology_guarded_argument(sets.In, sk, p, true), NULL);
  Theorem pn = set_theory_transitive_member(n, k, p, trans, kn, pk);
  Theorem a = topology_implication(
      "uniform-axis-next", term(boolean.Pair, n, p), d,
      bool_implications_conjoin(nn, bool_implications_conjoin(pn, positive)));
  Theorem move = topology_guarded_argument(c, sk, d, false);
  move = topology_guarded_argument(boolean.Pair, move, sg_coord(p, d), true);
  move = topology_guarded_argument(next, move, axis, false);
  a = fol_eq_rewrite_bounded(a, move, NULL);
  Theorem b = topology_implication(
      "uniform-axis-next", term(boolean.Pair, n, k), d,
      bool_implications_conjoin(nn, bool_implications_conjoin(kn, positive)));
  Theorem z = topology_implication(
      "uniform-axis-next", term(boolean.Pair, n, sg_succ(k)), d,
      bool_implications_conjoin(nn, bool_implications_conjoin(sn, positive)));
  Theorem result = sg_finish(
      bool_implications_conjoin(a, bool_implications_conjoin(b, z)), law.y);
  (void)np;
  sg_end(&s);
  return result;
}
static Theorem sg_twice_membership(Symbol a, Symbol b) {
  Theorem first = topology_exact_truth(
      topology_walk_set_truth("successor-membership", sg_succ(b), a));
  Theorem inner = topology_exact_truth(
      topology_walk_set_truth("successor-membership", b, a));
  return topology_chain(
      first,
      proof_congruence(boolean.Or, inner, proof_refl(eq_value(a, sg_succ(b)))));
}
static Theorem close_index_upper(void) {
  sg_prepare_indices();
  const char *deps[] = {"membership-asymmetric", "membership-irreflexive"};
  for (unsigned i = 0; i < 2; ++i)
    require_set_theory_theorem(topology_state, set_theory_challenge(deps[i]));
  SGScopes s;
  sg_scopes(&s);
  ThmBody law = sg_law("close-index-upper");
  Symbol g = law.x, m = term(require_upper_close_index(topology_state), X, Y),
         ij = set_in(X, Y), ji = set_in(Y, X), eq = eq_value(X, Y),
         up = eq_value(Y, sg_succ(X)), down = eq_value(X, sg_succ(Y)),
         cases = term(boolean.Or, eq, term(boolean.Or, up, down));
  Theorem expand = proof_congruence(boolean.And, sg_twice_membership(X, Y),
                                    sg_twice_membership(Y, X));
  Theorem expanded = fol_rewrite(logic_assume(g), expand);
  Theorem first = logic_and_left(expanded), second = logic_and_right(expanded);
  Theorem change = proof_congruence(
      boolean.Or,
      proof_congruence(boolean.Or, proof_refl(ji), eq_symmetric_values(Y, X)),
      proof_refl(up));
  second = fol_rewrite(second, change);
  Theorem asymmetric = logic_from_truth(
      g, topology_walk_set_truth("membership-asymmetric", X, Y));
  Theorem premises = bool_implications_conjoin(
      bool_implications_conjoin(first, second), asymmetric);
  Symbol atoms[] = {ij, ji, eq, up, down};
  Theorem alternatives = logic_apply(
      logic_from_truth(
          g, boolean_tautology(term(boolean.Impl, get_thm(premises)->y, cases),
                               5, atoms)),
      premises);
  Symbol nested = term(boolean.And, g, term(boolean.Or, up, down));
  Theorem branch[3];
  for (unsigned i = 0; i < 3; ++i) {
    Symbol c = i == 0   ? eq
               : i == 1 ? up
                        : down,
           h = term(boolean.And, i ? nested : g, c);
    Theorem relation = logic_and_right(logic_assume(h)), condition;
    if (i == 0) {
      Theorem no = logic_from_truth(
          h, topology_walk_set_truth("membership-irreflexive", X, X));
      Theorem move = topology_guarded_argument(sets.In, relation, X, true);
      move = logic_eq_argument(boolean.Not, move, Y, false);
      condition = fol_eq_rewrite_bounded(no, move, NULL);
    } else if (i == 1) {
      condition = fol_eq_rewrite_bounded(
          topology_ordinal_self_successor_member(X, h),
          topology_guarded_argument(sets.In, logic_eq_symmetry(relation), X,
                                    true),
          NULL);
    } else {
      Theorem opposite = fol_eq_rewrite_bounded(
          topology_ordinal_self_successor_member(Y, h),
          topology_guarded_argument(sets.In, logic_eq_symmetry(relation), Y,
                                    true),
          NULL);
      Theorem both =
          bool_implications_conjoin(opposite, logic_weaken(h, asymmetric));
      Symbol aa[] = {ij, ji};
      condition = logic_apply(
          logic_from_truth(
              h, boolean_tautology(term(boolean.Impl, get_thm(both)->y,
                                        unary(boolean.Not, ij)),
                                   2, aa)),
          both);
    }
    Theorem selected = bool_implication_transitive(
        condition, topology_paste_selection(ij, Y, X, i == 1));
    selected = topology_equal_chain(
        topology_exact_under(
            h,
            topology_opened(require_upper_close_index(topology_state), X, Y)),
        selected);
    Theorem left = selected, right = selected;
    if (i == 0)
      right = topology_equal_chain(right, relation);
    if (i == 1)
      left = topology_equal_chain(left, relation);
    if (i == 2)
      right = topology_equal_chain(right, relation);
    left = logic_or_intro(left, eq_value(m, i == 1 ? X : sg_succ(X)), i == 1);
    right = logic_or_intro(right, eq_value(m, i == 2 ? Y : sg_succ(Y)), i == 2);
    branch[i] = bool_implications_conjoin(left, right);
  }
  Theorem rest = logic_or_cases(logic_and_right(logic_assume(nested)),
                                branch[1], branch[2]);
  Theorem result =
      topology_matched(logic_or_cases(alternatives, branch[0], rest), law.y);
  sg_end(&s);
  return result;
}
typedef struct {
  Symbol c[2][4], span[2][3], cell[9], family[9], prefix[9];
} SGBlock;
static SGBlock sg_block(Symbol record) {
  SGBlock b = {0};
  Symbol ax[2] = {unary(boolean.P0, record), unary(boolean.P1, record)};
  for (unsigned a = 0; a < 2; ++a) {
    for (unsigned i = 0; i < 4; ++i)
      b.c[a][i] = unary(i % 2 ? boolean.P1 : boolean.P0,
                        unary(i / 2 ? boolean.P1 : boolean.P0, ax[a]));
    for (unsigned i = 0; i < 3; ++i)
      b.span[a][i] = term(boolean.Pair, b.c[a][i], b.c[a][i + 1]);
  }
  for (unsigned i = 0; i < 9; ++i) {
    b.cell[i] = term(boolean.Pair, b.span[0][i % 3], b.span[1][i / 3]);
    b.family[i] = unary(require_cell_edge_family(topology_state), b.cell[i]);
    b.prefix[i] = i ? set_union2(b.prefix[i - 1], b.family[i]) : b.family[i];
  }
  return b;
}
static Theorem sg_cell_equal(Symbol a, Symbol b) {
  FolFold f[3], last;
  fol_fold_begin(&last, require_four_corner_walk(topology_state));
  fol_unfold_begin(f, require_cell_edge_family(topology_state));
  fol_unfold_begin(f + 1, require_cell_boundary_walk(topology_state));
  fol_unfold_begin(f + 2, require_grid_cell(topology_state));
  Theorem t = fol_equal(a, b);
  for (int i = 2; i >= 0; --i)
    fol_fold_end(f + i);
  fol_fold_end(&last);
  return t;
}
static Theorem sg_union_in(Theorem member, Symbol left, Symbol right,
                           bool inRight) {
  Symbol z = topology_application(get_thm(member)->y, sets.In).x;
  return fol_rewrite_reverse(
      logic_or_intro(member, set_in(z, inRight ? left : right), inRight),
      set_union2_membership(z, left, right));
}
static Theorem sg_cell_in_block(SGBlock *b, unsigned i, Symbol record,
                                Symbol g) {
  Symbol z = set_subset_witness(b->family[i], b->prefix[8]),
         h = term(boolean.And, g, set_in(z, b->family[i]));
  Theorem at = logic_and_right(logic_assume(h));
  if (i)
    at = sg_union_in(at, b->prefix[i - 1], b->family[i], true);
  for (unsigned j = i + 1; j < 9; ++j)
    at = sg_union_in(at, b->prefix[j - 1], b->family[j], false);
  Theorem sub = set_subset_intro(b->family[i], b->prefix[8], logic_curry(at));
  Theorem d =
      topology_opened(require_grid_block(topology_state), record, record);
  d = topology_chain(d, fol_equal(get_thm(d)->f, b->prefix[8]));
  return fol_rewrite_reverse(
      sub, proof_congruence(sets.Subset, proof_refl(b->family[i]), d));
}
static Theorem grid_block_core_contained(void) {
  SGScopes scopes;
  sg_scopes(&scopes);
  Symbol core = require_block_core_cell(topology_state),
         family = require_cell_edge_family(topology_state),
         g = term(core, X, Y), ch = unary(boolean.P0, Y),
         cv = unary(boolean.P1, Y);
  SGBlock b = sg_block(X);
  Theorem parts = fol_rewrite(logic_assume(g), topology_opened(core, X, Y)),
          hor = logic_and_left(parts), ver = logic_and_right(parts), columns[2];
  ThmBody hc = topology_application(get_thm(hor)->y, boolean.Or),
          vc = topology_application(get_thm(ver)->y, boolean.Or);
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = term(boolean.And, g, i ? hc.y : hc.x);
    Theorem rows[2];
    for (unsigned j = 0; j < 2; ++j) {
      Symbol q = term(boolean.And, h, j ? vc.y : vc.x);
      Theorem eqx = logic_weaken(q, logic_and_right(logic_assume(h))),
              eqy = logic_and_right(logic_assume(q));
      ThmBody dx = topology_application(get_thm(eqx)->y, equality_axioms.Eq),
              dy = topology_application(get_thm(eqy)->y, equality_axioms.Eq);
      Theorem pair = logic_eq_congruence(boolean.Pair, eqx, eqy);
      Theorem change =
          fol_object_congruence(pair, unary(family, context.Bvar0));
      change = topology_equal_chain(
          topology_exact_under(
              q, sg_cell_equal(unary(family, Y),
                               unary(family, term(boolean.Pair, ch, cv)))),
          change);
      unsigned k = 3 * (j + 1) + i + 1;
      change = topology_equal_chain(
          change,
          topology_exact_under(
              q, sg_cell_equal(unary(family, term(boolean.Pair, dx.y, dy.y)),
                               b.family[k])));
      rows[j] = fol_eq_rewrite_bounded(
          sg_cell_in_block(&b, k, X, q),
          topology_guarded_argument(
              sets.Subset, logic_eq_symmetry(change),
              unary(require_grid_block(topology_state), X), false),
          NULL);
    }
    columns[i] = logic_or_cases(logic_weaken(h, ver), rows[0], rows[1]);
  }
  Theorem result = logic_or_cases(hor, columns[0], columns[1]);
  sg_end(&scopes);
  return result;
}
static Theorem grid_block_core_valid(void) {
  SGScopes scopes;
  sg_scopes(&scopes);
  ThmBody law = sg_law("grid-block-core-valid");
  Symbol g = law.x, record = boolean.P0, cell = boolean.P1,
         core = require_block_core_cell(topology_state),
         valid = require_grid_block_valid(topology_state),
         next = require_next_coordinate(topology_state);
  SGBlock b = sg_block(record);
  Theorem given = logic_assume(g),
          adj = fol_rewrite(logic_and_left(given),
                            topology_opened(valid, record, Y)),
          pairs = fol_rewrite(logic_and_right(given),
                              topology_opened(core, record, cell)),
          facts[6];
  for (unsigned i = 0; i < 6; ++i) {
    facts[i] = i == 5 ? adj : logic_and_left(adj);
    if (i < 5)
      adj = logic_and_right(adj);
  }
  Theorem axes[2];
  for (unsigned a = 0; a < 2; ++a) {
    Theorem choice = a ? logic_and_right(pairs) : logic_and_left(pairs);
    ThmBody cs = topology_application(get_thm(choice)->y, boolean.Or);
    Symbol span = unary(a ? boolean.P1 : boolean.P0, cell),
           grid = unary(a ? boolean.P1 : boolean.P0, Y);
    Theorem branches[2];
    for (unsigned i = 0; i < 2; ++i) {
      Symbol h = term(boolean.And, g, i ? cs.y : cs.x);
      Theorem eq = logic_and_right(logic_assume(h));
      ThmBody ed = topology_application(get_thm(eq)->y, equality_axioms.Eq);
      Theorem at = logic_weaken(h, facts[3 * a + i + 1]);
      FolFold u;
      fol_unfold_begin(&u, next);
      at = topology_matched(at, term(next, ed.y, grid));
      fol_fold_end(&u);
      branches[i] = fol_eq_rewrite_bounded(
          at,
          topology_guarded_argument(next, logic_eq_symmetry(eq), grid, false),
          NULL);
    }
    axes[a] = logic_or_cases(choice, branches[0], branches[1]);
    (void)span;
  }
  Theorem result = fol_rewrite_reverse(
      bool_implications_conjoin(axes[0], axes[1]),
      topology_opened(require_grid_cell(topology_state), cell, Y));
  result = topology_matched(result, law.y);
  (void)b;
  sg_end(&scopes);
  return result;
}
static Theorem grid_blocks_common_cell(void) {
  const char *deps[] = {"grid-block-core-contained", "grid-block-core-valid",
                        "grid-cell-boundary-sides"};
  for (unsigned i = 0; i < 3; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  SGScopes s;
  sg_scopes(&s);
  ThmBody law = sg_law("grid-blocks-common-cell");
  Symbol g = law.x, a = boolean.P0, b = boolean.P1, grid = unary(boolean.P0, Y),
         cell = unary(boolean.P1, Y),
         fam = unary(require_cell_edge_family(topology_state), cell),
         fa = unary(require_grid_block(topology_state), a),
         fb = unary(require_grid_block(topology_state), b);
  Theorem given = logic_assume(g), valid = logic_and_left(given),
          rest = logic_and_right(given), ca = logic_and_left(rest),
          cb = logic_and_right(rest);
  Theorem cellValid =
      topology_implication("grid-block-core-valid", term(boolean.Pair, a, cell),
                           grid, bool_implications_conjoin(valid, ca));
  Theorem member = logic_and_left(
      topology_implication("grid-cell-boundary-sides", cell, grid, cellValid));
  Symbol edge = topology_application(get_thm(member)->y, sets.In).x;
  Theorem sa = topology_implication("grid-block-core-contained", a, cell, ca),
          sb = topology_implication("grid-block-core-contained", b, cell, cb);
  Theorem ma = topology_subset_member(edge, fam, fa, sa, member),
          mb = topology_subset_member(edge, fam, fb, sb, member);
  Theorem both = fol_rewrite_reverse(bool_implications_conjoin(ma, mb),
                                     set_intersection_membership(edge, fa, fb));
  Theorem result = set_member_nonempty(set_intersect2(fa, fb), edge, both);
  result = topology_matched(result, law.y);
  sg_end(&s);
  return result;
}
static Theorem sg_metric_box(Symbol origins, Symbol h, Symbol *box,
                             Symbol spans[2]) {
  Symbol to = require_to_real(topology_state),
         add = require_real_add(topology_state), nn = unary(to, h),
         a[2] = {unary(to, unary(boolean.P0, origins)),
                 unary(to, unary(boolean.P1, origins))};
  for (unsigned i = 0; i < 2; ++i) {
    Symbol b = term(add, a[i], nn), c = term(add, b, nn), d = term(add, c, nn);
    spans[i] = term(boolean.Pair, a[i], d);
  }
  *box = term(require_closed_rectangle(topology_state), spans[0], spans[1]);
  Symbol source =
      unary(require_grid_block_filled(topology_state),
            term(require_metric_block_record(topology_state), origins, h));
  FolFold u[3];
  fol_unfold_begin(u, require_grid_block_filled(topology_state));
  fol_unfold_begin(u + 1, require_metric_block_record(topology_state));
  fol_unfold_begin(u + 2, require_three_step_axis(topology_state));
  Theorem result = fol_equal(source, *box);
  for (int i = 2; i >= 0; --i)
    fol_fold_end(u + i);
  return result;
}
static Theorem metric_block_geometry(bool bound) {
  require_topology_theorem(topology_state,
                           jordan_challenge(bound ? "uniform-window-bound"
                                                  : "uniform-window-cover"));
  require_topology_theorem(topology_state,
                           jordan_challenge("ball-point-coordinates"));
  require_complex_theorem(topology_state, complex_challenge("cpx-real-valid"));
  require_complex_theorem(topology_state, complex_challenge("cpx-imag-valid"));
  (void)topology_closed_rectangle_member(X, Y, X);
  (void)topology_ball_membership(X, Y, X);
  (void)topology_distance_coordinates(X, Y);
  SGScopes scopes;
  sg_scopes(&scopes);
  FolFold more[8];
  FolOperator ops[] = {{require_grid_block_filled(topology_state), 0, 1},
                       {require_metric_block_record(topology_state), 0, 2},
                       {require_metric_block_sample(topology_state), 0, 2},
                       {require_three_step_axis(topology_state), 0, 2},
                       {require_closed_rectangle(topology_state), 0, 2},
                       {require_plane_ball(topology_state), 0, 2},
                       {require_complex_real_part(topology_state), 0, 1},
                       {require_complex_imag_part(topology_state), 0, 1}};
  fol_operators_begin(more, 8, ops);
  ThmBody law = sg_law(bound ? "metric-block-bound" : "metric-block-cover");
  Symbol g = law.x, origins = boolean.P0, p = boolean.P1,
         to = require_to_real(topology_state), h = unary(to, Y),
         add = require_real_add(topology_state),
         sub = require_real_sub(topology_state),
         abs = require_real_abs(topology_state),
         le = require_real_le(topology_state),
         lt = require_real_less(topology_state),
         ball = term(require_plane_ball(topology_state), p, h), box, spans[2];
  Theorem boxDef = sg_metric_box(origins, Y, &box, spans);
  Symbol z = bound ? fol_witness(law.y, false) : set_subset_witness(ball, box),
         local = term(boolean.And, g, set_in(z, bound ? box : ball));
  Theorem members = logic_and_right(logic_assume(local)),
          parts = fol_rewrite(
              members,
              bound ? topology_closed_rectangle_member(spans[0], spans[1], z)
                    : topology_ball_membership(z, p, h));
  Theorem sample = fol_rewrite(
      logic_weaken(local, logic_assume(g)),
      topology_opened(require_metric_block_sample(topology_state), X, Y));
  Theorem coordinates =
              bound ? logic_and_right(parts)
                    : topology_implication("ball-point-coordinates", z,
                                           term(boolean.Pair, p, h), members),
          axisResult[2];
  Symbol deltas[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol op = i ? require_complex_imag_part(topology_state)
                  : require_complex_real_part(topology_state),
           a = unary(i ? boolean.P1 : boolean.P0, origins), r = unary(op, z),
           t = unary(op, p), na = unary(to, a), a1 = term(add, na, h),
           a2 = term(add, a1, h), a3 = term(add, a2, h);
    Theorem bracket = i ? logic_and_right(sample) : logic_and_left(sample),
            extra =
                i ? logic_and_right(coordinates) : logic_and_left(coordinates),
            rnorm = complex_coordinate_normalized(topology_state, i, z);
    Theorem diff = real_sub_inputs_normalized(topology_state, r, t);
    deltas[i] = unary(abs, term(sub, r, t));
    if (bound) {
      extra = fol_rewrite_reverse(
          extra, proof_congruence(boolean.And,
                                  proof_congruence(le, proof_refl(na), rnorm),
                                  proof_congruence(le, rnorm, proof_refl(a3))));
    } else
      extra = fol_rewrite_reverse(
          extra, proof_congruence(lt, proof_diagonal_congruence(abs, diff),
                                  proof_refl(h)));
    Theorem at = topology_implication(
        bound ? "uniform-window-bound" : "uniform-window-cover",
        term(boolean.Pair, a, t), term(boolean.Pair, Y, r),
        bool_implications_conjoin(bracket, extra));
    if (bound)
      at = fol_rewrite(
          at, proof_congruence(le, proof_diagonal_congruence(abs, diff),
                               proof_refl(term(add, h, h))));
    else
      at = fol_rewrite(
          at, proof_congruence(boolean.And,
                               proof_congruence(le, proof_refl(na), rnorm),
                               proof_congruence(le, rnorm, proof_refl(a3))));
    axisResult[i] = at;
  }
  Theorem result;
  if (bound) {
    Theorem distance = topology_maximum_upper(
        deltas[0], deltas[1], term(add, h, h), axisResult[0], axisResult[1]);
    distance = fol_rewrite_reverse(
        distance, proof_congruence(le, topology_distance_coordinates(z, p),
                                   proof_refl(term(add, h, h))));
    Theorem change = proof_congruence(
        boolean.And, proof_refl(g),
        proof_congruence(sets.In, proof_refl(z), proof_symm(boxDef)));
    distance = logic_change_guard(distance, change);
    result = fol_all_intro(law.y, logic_curry(distance));
  } else {
    Theorem inBox = fol_rewrite_reverse(
        bool_implications_conjoin(
            logic_and_left(parts),
            bool_implications_conjoin(axisResult[0], axisResult[1])),
        topology_closed_rectangle_member(spans[0], spans[1], z));
    result = set_subset_intro(ball, box, logic_curry(inBox));
    result = fol_rewrite_reverse(
        result, proof_congruence(sets.Subset, proof_refl(ball), boxDef));
  }
  result = topology_matched(result, law.y);
  fol_operators_end(more, 8);
  sg_end(&scopes);
  return result;
}
static Theorem metric_block_cover(void) { return metric_block_geometry(false); }
static Theorem metric_block_bound(void) { return metric_block_geometry(true); }
static Theorem sg_coord_normal(Symbol k, Symbol d) {
  Symbol c = require_uniform_coordinate(topology_state),
         to = require_to_real(topology_state),
         add = require_real_add(topology_state);
  Theorem def = topology_opened(c, k, d);
  ThmBody a = topology_application(get_thm(def)->f, add);
  return topology_chain(
      topology_chain(proof_diagonal_congruence(to, def),
                     real_operation_normalized(topology_state, add, a.x, a.y)),
      proof_symm(def));
}
static Theorem sg_add_norm_right(Symbol a, Symbol h, Theorem normal) {
  Symbol add = require_real_add(topology_state),
         to = require_to_real(topology_state);
  return topology_chain(
      proof_congruence(add, proof_symm(normal), proof_refl(unary(to, h))),
      real_add_inputs_normalized(topology_state, a, h));
}
static Theorem uniform_window_metric(void) {
  require_topology_theorem(topology_state,
                           jordan_challenge("uniform-window-steps"));
  (void)real_operation_normalized(topology_state,
                                  require_real_add(topology_state), X, Y);
  SGScopes scopes;
  sg_scopes(&scopes);
  ThmBody law = sg_law("uniform-window-metric");
  Symbol g = law.x, k = X, d = unary(boolean.P1, Y), h = unary(boolean.P1, d),
         add = require_real_add(topology_state),
         to = require_to_real(topology_state), p = set_bigunion(k),
         actual[4] = {sg_coord(p, d), sg_coord(k, d), sg_coord(sg_succ(k), d),
                      sg_coord(sg_succ(sg_succ(k)), d)},
         raw[4] = {actual[0]};
  for (unsigned i = 1; i < 4; ++i)
    raw[i] = term(add, raw[i - 1], h);
  Theorem steps = topology_implication("uniform-window-steps", k, Y,
                                       logic_assume(g)),
          ss[3] = {logic_and_left(steps),
                   logic_and_left(logic_and_right(steps)),
                   logic_and_right(logic_and_right(steps))},
          converted[4];
  converted[0] = topology_exact_under(g, proof_refl(actual[0]));
  for (unsigned i = 1; i < 4; ++i) {
    ss[i - 1] =
        sg_finish(ss[i - 1], eq_value(actual[i], term(add, actual[i - 1], h)));
    converted[i] = topology_equal_chain(
        ss[i - 1], topology_guarded_argument(add, converted[i - 1], h, false));
  }
  Theorem indexed = logic_eq_congruence(
      boolean.Pair,
      logic_eq_congruence(boolean.Pair, converted[0], converted[1]),
      logic_eq_congruence(boolean.Pair, converted[2], converted[3]));
  Symbol rawRecord = term(boolean.Pair, term(boolean.Pair, raw[0], raw[1]),
                          term(boolean.Pair, raw[2], raw[3]));
  Theorem wd =
      topology_opened(require_uniform_window_record(topology_state), k, Y);
  FolFold wu;
  fol_unfold_begin(&wu, require_uniform_window_record(topology_state));
  wd = topology_chain(
      wd, fol_equal(get_thm(wd)->f,
                    term(boolean.Pair, term(boolean.Pair, actual[0], actual[1]),
                         term(boolean.Pair, actual[2], actual[3]))));
  fol_fold_end(&wu);
  indexed = topology_equal_chain(topology_exact_under(g, wd), indexed);
  Theorem metric[4];
  metric[0] = sg_coord_normal(p, d);
  metric[1] = real_add_inputs_normalized(topology_state, raw[0], h);
  for (unsigned i = 2; i < 4; ++i) {
    Theorem n = real_operation_normalized(topology_state, add, raw[i - 2], h);
    metric[i] = topology_chain(
        proof_congruence(add, metric[i - 1], proof_refl(unary(to, h))),
        sg_add_norm_right(raw[i - 1], h, n));
  }
  Theorem md =
      topology_opened(require_three_step_axis(topology_state), raw[0], h);
  Theorem shape = proof_congruence(
      boolean.Pair, proof_congruence(boolean.Pair, metric[0], metric[1]),
      proof_congruence(boolean.Pair, metric[2], metric[3]));
  md = topology_chain(md, shape);
  (void)rawRecord;
  Theorem result =
      topology_equal_chain(indexed, topology_exact_under(g, proof_symm(md)));
  result = topology_matched(result, law.y);
  sg_end(&scopes);
  return result;
}
static Theorem uniform_window_core_span(void) {
  SGScopes scopes;
  sg_scopes(&scopes);
  ThmBody law = sg_law("uniform-window-core-span");
  Symbol g = law.x, k = boolean.P0, m = boolean.P1, d = unary(boolean.P1, Y),
         c = require_uniform_coordinate(topology_state),
         win = term(require_uniform_window_record(topology_state), k, Y),
         span = term(boolean.Pair, sg_coord(m, d), sg_coord(sg_succ(m), d));
  ThmBody cases = topology_application(g, boolean.Or);
  Theorem branches[2];
  Symbol target[2] = {term(boolean.Pair,
                           unary(boolean.P1, unary(boolean.P0, win)),
                           unary(boolean.P0, unary(boolean.P1, win))),
                      unary(boolean.P1, win)};
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = term(boolean.And, g, i ? cases.y : cases.x);
    Theorem same = logic_and_right(logic_assume(h)),
            first = topology_guarded_argument(c, same, d, false),
            second = topology_guarded_argument(
                c, fol_object_congruence(same, sg_succ(context.Bvar0)), d,
                false);
    Theorem eq = logic_eq_congruence(boolean.Pair, first, second);
    eq = sg_finish(eq, eq_value(span, target[i]));
    branches[i] = logic_or_intro(eq, eq_value(span, target[1 - i]), i);
  }
  Theorem result = logic_or_cases(logic_assume(g), branches[0], branches[1]);
  sg_end(&scopes);
  return result;
}
static Theorem sg_unfold_block_formula(Theorem t, Symbol target) {
  FolFold u[4];
  fol_unfold_begin(u, require_uniform_block_record(topology_state));
  fol_unfold_begin(u + 1, require_uniform_block_grid(topology_state));
  fol_unfold_begin(u + 2, require_grid_block_valid(topology_state));
  fol_unfold_begin(u + 3, require_block_core_cell(topology_state));
  t = topology_matched(t, target);
  for (int i = 3; i >= 0; --i)
    fol_fold_end(u + i);
  return t;
}
static Theorem uniform_block_valid(void) {
  require_topology_theorem(topology_state,
                           jordan_challenge("uniform-window-valid"));
  SGScopes s;
  sg_scopes(&s);
  ThmBody law = sg_law("uniform-block-valid");
  Theorem given = logic_assume(law.x),
          a = topology_implication("uniform-window-valid", boolean.P0,
                                   unary(boolean.P0, Y), logic_and_left(given)),
          b = topology_implication("uniform-window-valid", boolean.P1,
                                   unary(boolean.P1, Y),
                                   logic_and_right(given));
  Theorem result = bool_implications_conjoin(
      logic_and_left(a),
      bool_implications_conjoin(
          logic_and_left(logic_and_right(a)),
          bool_implications_conjoin(logic_and_right(logic_and_right(a)), b)));
  result = sg_unfold_block_formula(result, law.y);
  sg_end(&s);
  return result;
}
static Theorem uniform_block_overlap(void) {
  const char *deps[] = {"close-index-upper", "uniform-window-core-span",
                        "grid-blocks-common-cell"};
  for (unsigned i = 0; i < 3; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  SGScopes scopes;
  sg_scopes(&scopes);
  ThmBody law = sg_law("uniform-block-overlap");
  Symbol g = law.x, a = boolean.P0, b = boolean.P1,
         idx[2][2] = {{unary(boolean.P0, a), unary(boolean.P1, a)},
                      {unary(boolean.P0, b), unary(boolean.P1, b)}},
         frames[2] = {unary(boolean.P0, Y), unary(boolean.P1, Y)},
         record = require_uniform_block_record(topology_state),
         core = require_block_core_cell(topology_state),
         ra = term(record, a, Y), rb = term(record, b, Y),
         grid = unary(require_uniform_block_grid(topology_state), Y), span[2];
  Theorem given = logic_assume(g), close = logic_and_right(given), pick[2][2];
  for (unsigned axis = 0; axis < 2; ++axis) {
    Symbol i = idx[0][axis], j = idx[1][axis],
           m = term(require_upper_close_index(topology_state), i, j),
           d = unary(boolean.P1, frames[axis]);
    Theorem bounds = axis ? logic_and_right(close) : logic_and_left(close),
            choice = topology_implication("close-index-upper", i, j, bounds);
    span[axis] = term(boolean.Pair, sg_coord(m, d), sg_coord(sg_succ(m), d));
    for (unsigned r = 0; r < 2; ++r)
      pick[r][axis] = topology_implication(
          "uniform-window-core-span", term(boolean.Pair, idx[r][axis], m),
          frames[axis], r ? logic_and_right(choice) : logic_and_left(choice));
  }
  Symbol cell = term(boolean.Pair, span[0], span[1]);
  Theorem ca = sg_unfold_block_formula(
              bool_implications_conjoin(pick[0][0], pick[0][1]),
              term(core, ra, cell)),
          cb = sg_unfold_block_formula(
              bool_implications_conjoin(pick[1][0], pick[1][1]),
              term(core, rb, cell));
  Theorem result = topology_implication(
      "grid-blocks-common-cell", term(boolean.Pair, ra, rb),
      term(boolean.Pair, grid, cell),
      bool_implications_conjoin(logic_and_left(given),
                                bool_implications_conjoin(ca, cb)));
  result = topology_matched(result, law.y);
  sg_end(&scopes);
  return result;
}
static Theorem sample_axis_data(void) {
  const char *deps[] = {"uniform-grid-cover", "uniform-grid-padding",
                        "uniform-grid-interior-indices"};
  for (unsigned i = 0; i < 3; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  sg_prepare_indices();
  SGScopes scopes;
  sg_scopes(&scopes);
  ThmBody law = sg_law("sample-axis-data");
  Symbol g = law.x, bounds = boolean.P0, t = boolean.P1, mesh = Y,
         frame = term(require_uniform_axis_frame(topology_state), bounds, mesh),
         n = unary(boolean.P0, frame), d = unary(boolean.P1, frame),
         index = require_sample_axis_index(topology_state),
         idx = require_uniform_window_index(topology_state);
  Theorem cover =
      topology_implication("uniform-grid-cover", X, Y, logic_assume(g));
  Symbol old = fol_witness(get_thm(cover)->y, true);
  Theorem oldFacts = fol_exists_eliminate(cover),
          def = topology_opened(index, t, term(boolean.Pair, bounds, mesh));
  ThmBody choice = topology_application(get_thm(def)->f, quantifiers.Choice);
  Theorem exists = fol_exists_intro(quant_exists(choice.x), old, oldFacts),
          facts = fol_exists_eliminate(exists);
  Theorem change = fol_predicate_congruence(
      topology_exact_under(g, proof_symm(def)), choice.x);
  facts = fol_eq_rewrite_bounded(facts, change, NULL);
  Symbol k = get_thm(def)->out;
  Theorem member = topology_matched(logic_and_left(facts), set_in(k, n)),
          bracket = logic_and_right(logic_and_right(facts)),
          positive = logic_and_left(logic_assume(g)),
          boundsFact = logic_and_right(logic_assume(g));
  Theorem padding = topology_implication("uniform-grid-padding", bounds, mesh,
                                         positive),
          nn = topology_matched(logic_and_left(padding),
                                unary(require_natural(topology_state), n)),
          nk = topology_walk_set_apply("nat-member", n, k,
                                       bool_implications_conjoin(nn, member));
  Theorem margins = topology_implication(
      "uniform-grid-interior-indices",
      term(boolean.Pair, bounds, term(boolean.Pair, t, k)), mesh,
      bool_implications_conjoin(
          positive,
          bool_implications_conjoin(
              boundsFact, bool_implications_conjoin(member, bracket))));
  Symbol three = sg_succ(sg_succ(sg_succ(boolean.False))), indices[5] = {k};
  for (unsigned i = 1; i < 5; ++i)
    indices[i] = sg_succ(indices[i - 1]);
  Theorem nonzero = set_member_nonempty(
              k, three,
              topology_matched(logic_and_left(margins), set_in(three, k))),
          inside =
              topology_matched(logic_and_right(margins), set_in(indices[4], n)),
          trans = sg_transitive(n, nn);
  for (int i = 3; i >= 1; --i)
    inside = set_theory_transitive_member(
        n, indices[i + 1], indices[i], trans, inside,
        topology_ordinal_self_successor_member(indices[i], g));
  Theorem valid = bool_implications_conjoin(
      nn, bool_implications_conjoin(
              nk, bool_implications_conjoin(nonzero, inside)));
  valid = fol_rewrite_reverse(valid, topology_opened(idx, k, n));
  Theorem result = bool_implications_conjoin(valid, bracket);
  result = topology_matched(result, law.y);
  (void)d;
  sg_end(&scopes);
  return result;
}
/* Consumer view: one point on the shared finite grid. Keep the choice and
 * affine coordinates folded; only the small packing definitions are opened. */
typedef struct {
  Symbol p, env, h, bounds, frame[2], index[2], data[2], coord[2], window[2];
  Symbol frames, indices, record, grid;
  Theorem realh, positive, typed, indexValid[2], natural[2], nonzero[2],
      bracket[2], valid;
} SGSample;
static void sg_sample_prepare(bool geometry) {
  const char *deps[] = {"sample-axis-data", "uniform-block-valid"};
  for (unsigned i = 0; i < 2; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  if (geometry) {
    const char *d[] = {"uniform-window-metric", "metric-block-cover",
                       "metric-block-bound", "grid-block-two-connected",
                       "grid-block-support"};
    for (unsigned i = 0; i < 5; ++i)
      require_topology_theorem(topology_state, jordan_challenge(d[i]));
    require_real_theorem(topology_state, real_challenge("real-normalize"));
  } else {
    const char *d[] = {"uniform-bracket-close", "uniform-block-overlap",
                       "ball-point-coordinates"};
    for (unsigned i = 0; i < 3; ++i)
      require_topology_theorem(topology_state, jordan_challenge(d[i]));
  }
  (void)topology_closed_rectangle_member(X, Y, X);
  (void)topology_ball_membership(X, Y, X);
}
static void sg_sample_folds(FolFold f[13]) {
  FolOperator ops[] = {{require_sample_axis_index(topology_state), 0, 2},
                       {require_sample_grid_frames(topology_state), 0, 2},
                       {require_sample_grid_indices(topology_state), 0, 2},
                       {require_sample_grid_record(topology_state), 0, 2},
                       {require_sample_grid_block(topology_state), 0, 2},
                       {require_sample_grid_filled(topology_state), 0, 2},
                       {require_sample_grid_admissible(topology_state), 0, 2},
                       {require_uniform_axis_frame(topology_state), 0, 2},
                       {require_grid_block_filled(topology_state), 0, 1},
                       {require_metric_block_record(topology_state), 0, 2},
                       {require_three_step_axis(topology_state), 0, 2},
                       {require_complex_real_part(topology_state), 0, 1},
                       {require_complex_imag_part(topology_state), 0, 1}};
  fol_operators_begin(f, 13, ops);
}
static Theorem sg_sample_match(Theorem t, Symbol target) {
  Symbol ops[] = {require_sample_grid_frames(topology_state),
                  require_sample_grid_indices(topology_state),
                  require_sample_grid_record(topology_state),
                  require_sample_grid_block(topology_state),
                  require_sample_grid_filled(topology_state),
                  require_uniform_block_record(topology_state),
                  require_uniform_block_grid(topology_state)};
  FolFold u[7];
  for (unsigned i = 0; i < 7; ++i)
    fol_unfold_begin(u + i, ops[i]);
  t = topology_matched(t, target);
  for (int i = 6; i >= 0; --i)
    fol_fold_end(u + i);
  return t;
}
static Theorem sg_frame_mesh(Symbol frame, Symbol h) {
  FolFold u;
  fol_unfold_begin(&u, require_uniform_axis_frame(topology_state));
  Theorem result = fol_equal(unary(boolean.P1, unary(boolean.P1, frame)), h);
  fol_fold_end(&u);
  return result;
}
static SGSample sg_sample(Symbol p, Symbol env, Theorem admissible) {
  SGSample s = {0};
  s.p = p;
  s.env = env;
  s.h = unary(boolean.P1, env);
  s.bounds = unary(boolean.P0, env);
  Theorem parts = fol_rewrite(
      admissible,
      topology_opened(require_sample_grid_admissible(topology_state), p, env));
  s.realh = logic_and_left(parts);
  s.positive = logic_and_left(logic_and_right(parts));
  Symbol bounds[2] = {unary(boolean.P0, s.bounds), unary(boolean.P1, s.bounds)};
  Theorem box =
      fol_rewrite(logic_and_right(logic_and_right(parts)),
                  topology_closed_rectangle_member(bounds[0], bounds[1], p));
  s.typed = logic_and_left(box);
  Theorem bp = logic_and_right(box);
  for (unsigned i = 0; i < 2; ++i) {
    s.coord[i] = unary(i ? require_complex_imag_part(topology_state)
                         : require_complex_real_part(topology_state),
                       p);
    s.frame[i] =
        term(require_uniform_axis_frame(topology_state), bounds[i], s.h);
    s.data[i] = unary(boolean.P1, s.frame[i]);
    s.index[i] = term(require_sample_axis_index(topology_state), s.coord[i],
                      term(boolean.Pair, bounds[i], s.h));
    Theorem at = topology_implication(
        "sample-axis-data", term(boolean.Pair, bounds[i], s.coord[i]), s.h,
        bool_implications_conjoin(s.positive, i ? logic_and_right(bp)
                                                : logic_and_left(bp)));
    s.indexValid[i] = logic_and_left(at);
    s.bracket[i] = logic_and_right(at);
    Theorem ip = fol_rewrite(
        s.indexValid[i],
        topology_opened(require_uniform_window_index(topology_state),
                        s.index[i], unary(boolean.P0, s.frame[i])));
    s.natural[i] = logic_and_left(logic_and_right(ip));
    s.nonzero[i] = logic_and_left(logic_and_right(logic_and_right(ip)));
    s.window[i] = term(require_uniform_window_record(topology_state),
                       s.index[i], s.frame[i]);
  }
  s.frames = term(boolean.Pair, s.frame[0], s.frame[1]);
  s.indices = term(boolean.Pair, s.index[0], s.index[1]);
  s.record = term(boolean.Pair, s.window[0], s.window[1]);
  s.grid = unary(require_uniform_block_grid(topology_state), s.frames);
  Theorem conditions[2];
  for (unsigned i = 0; i < 2; ++i) {
    Theorem pos = fol_rewrite_reverse(
        s.positive, proof_congruence(require_real_less(topology_state),
                                     proof_refl(boolean.False),
                                     sg_frame_mesh(s.frame[i], s.h)));
    conditions[i] = bool_implications_conjoin(s.indexValid[i], pos);
  }
  s.valid = topology_implication(
      "uniform-block-valid", s.indices, s.frames,
      bool_implications_conjoin(conditions[0], conditions[1]));
  s.valid =
      sg_sample_match(s.valid, term(require_grid_block_valid(topology_state),
                                    s.record, s.grid));
  return s;
}
static Theorem sg_sample_metric(SGSample *s, Symbol *origins, Theorem *sample) {
  Symbol g = get_thm(s->valid)->x, origin[2],
         to = require_to_real(topology_state),
         add = require_real_add(topology_state),
         le = require_real_le(topology_state),
         lt = require_real_less(topology_state);
  Theorem windows[2], brackets[2];
  for (unsigned i = 0; i < 2; ++i) {
    origin[i] = sg_coord(set_bigunion(s->index[i]), s->data[i]);
    windows[i] = topology_implication(
        "uniform-window-metric", s->index[i], s->frame[i],
        bool_implications_conjoin(s->natural[i], s->nonzero[i]));
    Theorem mesh = proof_congruence(require_three_step_axis(topology_state),
                                    proof_refl(origin[i]),
                                    sg_frame_mesh(s->frame[i], s->h));
    windows[i] =
        topology_equal_chain(windows[i], topology_exact_under(g, mesh));
    Symbol nh = unary(to, s->h), a1 = term(add, unary(to, origin[i]), nh),
           a2 = term(add, a1, nh), t = s->coord[i];
    Symbol pr[2] = {unary(boolean.P1, unary(boolean.P0, context.Bvar0)),
                    unary(boolean.P0, unary(boolean.P1, context.Bvar0))};
    Theorem eq[2];
    FolFold u[2];
    fol_unfold_begin(u, require_uniform_window_record(topology_state));
    fol_unfold_begin(u + 1, require_three_step_axis(topology_state));
    for (unsigned j = 0; j < 2; ++j)
      eq[j] = topology_matched(
          fol_object_congruence(windows[i], pr[j]),
          eq_value(sg_coord(j ? sg_succ(s->index[i]) : s->index[i], s->data[i]),
                   j ? a2 : a1));
    fol_fold_end(u + 1);
    fol_fold_end(u);
    Theorem low = fol_eq_rewrite_bounded(
                logic_and_left(s->bracket[i]),
                topology_guarded_argument(le, eq[0], t, false), NULL),
            high = fol_eq_rewrite_bounded(
                logic_and_right(s->bracket[i]),
                topology_guarded_argument(lt, eq[1], t, true), NULL);
    Theorem normal = complex_coordinate_normalized(topology_state, i, s->p);
    brackets[i] = fol_rewrite_reverse(
        bool_implications_conjoin(low, high),
        proof_congruence(boolean.And,
                         proof_congruence(le, proof_refl(a1), normal),
                         proof_congruence(lt, normal, proof_refl(a2))));
  }
  *origins = term(boolean.Pair, origin[0], origin[1]);
  Symbol mr = term(require_metric_block_record(topology_state), *origins, s->h);
  Theorem result = logic_eq_congruence(boolean.Pair, windows[0], windows[1]);
  FolFold u;
  fol_unfold_begin(&u, require_metric_block_record(topology_state));
  result = topology_matched(result, eq_value(s->record, mr));
  fol_fold_end(&u);
  *sample = bool_implications_conjoin(brackets[0], brackets[1]);
  Theorem sd = topology_opened(require_metric_block_sample(topology_state),
                               term(boolean.Pair, *origins, s->p), s->h);
  *sample = fol_rewrite_reverse(topology_matched(*sample, get_thm(sd)->f), sd);
  return result;
}
static Theorem sample_grid_block(void) {
  sg_sample_prepare(true);
  SGScopes scopes;
  sg_scopes(&scopes);
  FolFold f[13];
  sg_sample_folds(f);
  ThmBody law = sg_law("sample-grid-block");
  Symbol g = law.x;
  SGSample s = sg_sample(X, Y, logic_assume(g));
  Symbol origins;
  Theorem sample, record = sg_sample_metric(&s, &origins, &sample);
  Symbol filled = unary(require_grid_block_filled(topology_state), s.record),
         block = unary(require_grid_block(topology_state), s.record),
         support = set_bigunion(block), to = require_to_real(topology_state),
         le = require_real_le(topology_state),
         add = require_real_add(topology_state);
  Theorem normalization =
      real_truth(topology_state, "real-normalize", s.h, s.h);
  ThmBody nr = topology_application(get_thm(normalization)->f, boolean.Impl);
  normalization = bool_implication_transitive(
      topology_matched(s.realh, nr.x),
      proof_as_application(normalization, boolean.Impl, nr.x, nr.y));
  Theorem cover = topology_implication(
      "metric-block-cover", term(boolean.Pair, origins, X), s.h, sample);
  Theorem filledEq = fol_object_congruence(
      record, unary(require_grid_block_filled(topology_state), context.Bvar0));
  cover = fol_eq_rewrite_bounded(
      cover,
      topology_guarded_argument(
          sets.Subset, logic_eq_symmetry(filledEq),
          term(require_plane_ball(topology_state), X, unary(to, s.h)), true),
      NULL);
  Theorem ballEq = topology_guarded_argument(require_plane_ball(topology_state),
                                             normalization, X, true);
  cover = fol_eq_rewrite_bounded(
      cover, topology_guarded_argument(sets.Subset, ballEq, filled, false),
      NULL);
  Theorem conn = topology_implication("grid-block-two-connected", s.record,
                                      s.grid, s.valid),
          inside = topology_implication("grid-block-support", s.record, s.grid,
                                        s.valid),
          bound =
              topology_implication("metric-block-bound",
                                   term(boolean.Pair, origins, X), s.h, sample);
  ThmBody conclusion = topology_application(law.y, boolean.And),
          tail = topology_application(conclusion.y, boolean.And);
  Symbol z = fol_witness(tail.y, false),
         h = term(boolean.And, g, set_in(z, support));
  Theorem member =
      topology_subset_member(z, support, filled, logic_weaken(h, inside),
                             logic_and_right(logic_assume(h)));
  member = fol_eq_rewrite_bounded(
      member,
      topology_guarded_argument(sets.In, logic_weaken(h, filledEq), z, true),
      NULL);
  Theorem at = fol_apply_bounded(fol_all_eliminate(logic_weaken(h, bound), z),
                                 member, NULL);
  Theorem twice = topology_equal_chain(
      topology_guarded_argument(add, normalization, unary(to, s.h), false),
      topology_guarded_argument(add, normalization, s.h, true));
  at = fol_eq_rewrite_bounded(
      at,
      topology_guarded_argument(
          le, logic_weaken(h, twice),
          term(require_plane_distance(topology_state), z, X), true),
      NULL);
  Theorem obligation = logic_curry(at);
  // Pack the explicitly named support into the consumer's quantified guard.
  FolFold un[7];
  Symbol ops[] = {require_sample_grid_frames(topology_state),
                  require_sample_grid_indices(topology_state),
                  require_sample_grid_record(topology_state),
                  require_sample_grid_block(topology_state),
                  require_sample_grid_filled(topology_state),
                  require_uniform_block_record(topology_state),
                  require_uniform_block_grid(topology_state)};
  for (unsigned i = 0; i < 7; ++i)
    fol_unfold_begin(un + i, ops[i]);
  Theorem all = fol_all_intro(tail.y, obligation);
  Theorem result = topology_matched(
      bool_implications_conjoin(conn, bool_implications_conjoin(cover, all)),
      law.y);
  for (int i = 6; i >= 0; --i)
    fol_fold_end(un + i);
  fol_operators_end(f, 13);
  sg_end(&scopes);
  return result;
}
static Theorem sample_grid_overlap(void) {
  sg_sample_prepare(false);
  SGScopes scopes;
  sg_scopes(&scopes);
  FolFold f[13];
  sg_sample_folds(f);
  ThmBody law = sg_law("sample-grid-overlap");
  Symbol g = law.x;
  Theorem given = logic_assume(g), samples = logic_and_left(given);
  SGSample a = sg_sample(boolean.P0, Y, logic_and_left(samples)),
           b = sg_sample(boolean.P1, Y, logic_and_right(samples));
  Theorem inBall = fol_rewrite_reverse(
      bool_implications_conjoin(a.typed, logic_and_right(given)),
      topology_ball_membership(a.p, b.p, a.h));
  Theorem coordinates =
              topology_implication("ball-point-coordinates", a.p,
                                   term(boolean.Pair, b.p, a.h), inBall),
          bounds[2];
  for (unsigned i = 0; i < 2; ++i) {
    Theorem mesh = sg_frame_mesh(a.frame[i], a.h),
            positive = fol_rewrite_reverse(
                a.positive, proof_congruence(require_real_less(topology_state),
                                             proof_refl(boolean.False), mesh)),
            near = fol_rewrite_reverse(
                i ? logic_and_right(coordinates) : logic_and_left(coordinates),
                proof_congruence(
                    require_real_less(topology_state),
                    proof_refl(unary(require_real_abs(topology_state),
                                     term(require_real_sub(topology_state),
                                          a.coord[i], b.coord[i]))),
                    mesh));
    Theorem premise = bool_implications_conjoin(
        bool_implications_conjoin(a.natural[i], b.natural[i]),
        bool_implications_conjoin(
            positive,
            bool_implications_conjoin(
                bool_implications_conjoin(a.bracket[i], b.bracket[i]), near)));
    bounds[i] = topology_implication(
        "uniform-bracket-close", term(boolean.Pair, a.index[i], b.index[i]),
        term(boolean.Pair, a.data[i],
             term(boolean.Pair, a.coord[i], b.coord[i])),
        premise);
  }
  Theorem valid = sg_sample_match(
      a.valid, term(require_grid_block_valid(topology_state),
                    term(require_uniform_block_record(topology_state),
                         a.indices, a.frames),
                    a.grid));
  Theorem result = topology_implication(
      "uniform-block-overlap", term(boolean.Pair, a.indices, b.indices),
      a.frames,
      bool_implications_conjoin(
          valid, bool_implications_conjoin(bounds[0], bounds[1])));
  result = sg_sample_match(result, law.y);
  fol_operators_end(f, 13);
  sg_end(&scopes);
  return result;
}

static Theorem sample_grid_valid(void) {
  require_topology_theorem(topology_state,jordan_challenge("sample-axis-data"));
  require_topology_theorem(topology_state,jordan_challenge("uniform-block-valid"));
  SGScopes scopes;sg_scopes(&scopes);FolFold f[13];sg_sample_folds(f);
  ThmBody law=sg_law("sample-grid-valid");SGSample sample=sg_sample(X,Y,logic_assume(law.x));
  Theorem result=sg_sample_match(sample.valid,law.y);fol_operators_end(f,13);sg_end(&scopes);return result;
}
TopologyDerivation topology_sample_grid_derivation(const char *name) {
  if (!strcmp(name, "uniform-window-valid"))
    return uniform_window_valid;
  if (!strcmp(name, "uniform-window-steps"))
    return uniform_window_steps;
  if (!strcmp(name, "close-index-upper"))
    return close_index_upper;
  if (!strcmp(name, "grid-block-core-contained"))
    return grid_block_core_contained;
  if (!strcmp(name, "grid-block-core-valid"))
    return grid_block_core_valid;
  if (!strcmp(name, "grid-blocks-common-cell"))
    return grid_blocks_common_cell;
  if (!strcmp(name, "metric-block-cover"))
    return metric_block_cover;
  if (!strcmp(name, "metric-block-bound"))
    return metric_block_bound;
  if (!strcmp(name, "uniform-window-metric"))
    return uniform_window_metric;
  if (!strcmp(name, "uniform-window-core-span"))
    return uniform_window_core_span;
  if (!strcmp(name, "uniform-block-valid"))
    return uniform_block_valid;
  if (!strcmp(name, "uniform-block-overlap"))
    return uniform_block_overlap;
  if (!strcmp(name, "sample-axis-data"))
    return sample_axis_data;
  if (!strcmp(name, "sample-grid-valid"))
    return sample_grid_valid;
  if (!strcmp(name, "sample-grid-block"))
    return sample_grid_block;
  if (!strcmp(name, "sample-grid-overlap"))
    return sample_grid_overlap;
  return NULL;
}
