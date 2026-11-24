#include "definitions/jordan/edge-sets.h"
#include "definitions/jordan/edge-traversal.h"
#include "definitions/jordan/two-connected.h"
#include "prover/reals/polynomial.h"
#include "prover/topology/internal.h"

static Theorem sb_normal(Symbol z, Symbol grid, Theorem vertex) {
  Theorem member = logic_and_left(fol_rewrite(
      vertex, topology_opened(require_grid_vertex(topology_state), z, grid)));
  return complex_fixed(z, member);
}
static Theorem sb_neq_reverse(Theorem t, Symbol a, Symbol b) {
  return fol_rewrite(
      t, proof_diagonal_congruence(boolean.Not, eq_symmetric_values(a, b)));
}
static Theorem four_edge_grid_polygon(void) {
  const char *deps[] = {"zero-walk-simple",         "zero-walk-edges",
                        "zero-walk-endpoints",      "zero-walk-vertex-image",
                        "append-walk-simple",       "append-walk-edges",
                        "append-walk-start",        "append-walk-end",
                        "append-walk-vertex-image", "grid-edge-vertices",
                        "grid-edge-aligned",        "grid-edge-distinct"};
  for (unsigned i = 0; i < sizeof(deps) / sizeof(*deps); ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  const char *sd[] = {"nat-zero", "nat-successor", "successor-membership"};
  for (unsigned i = 0; i < 3; ++i)
    require_set_theory_theorem(topology_state, set_theory_challenge(sd[i]));
  require_complex_theorem(topology_state, complex_challenge("cpx-normalize"));
  require_complex_theorem(topology_state,
                          complex_challenge("cpx-set-membership"));
  (void)arithmetic_successor_zero(topology_state);
  Symbol walk = require_four_corner_walk(topology_state),
         zero = require_zero_walk(topology_state),
         append = require_append_walk(topology_state),
         simpleOp = require_vertex_simple_walk(topology_state),
         validOp = require_rectilinear_walk(topology_state),
         edge = require_grid_edge(topology_state),
         edgesOp = require_walk_edges(topology_state),
         startOp = require_walk_start(topology_state),
         endOp = require_walk_end(topology_state),
         rangeOp = require_function_image(topology_state),
         next = require_natural_successor(topology_state),
         succ = require_successor(topology_state),
         polygon = require_grid_polygon(topology_state);
  FolFold uniform[12], folds[14];
  topology_uniform_scopes(uniform);
  FolOperator ops[] = {{walk, 0, 1},
                       {zero, 0, 1},
                       {append, 0, 2},
                       {simpleOp, 0, 1},
                       {validOp, 0, 1},
                       {edge, 0, 2},
                       {edgesOp, 2, 2},
                       {startOp, 0, 1},
                       {endOp, 0, 1},
                       {rangeOp, 0, 1},
                       {next, 0, 1},
                       {succ, 0, 1},
                       {require_to_nat(topology_state), 0, 1},
                       {polygon, 0, 2}};
  fol_operators_begin(folds, 14, ops);
  Symbol ch = definition_require(
      topology_state, &jordan_challenge("four-edge-grid-polygon")->recipe);
  ThmBody law =
      topology_application(get_thm(topology_opened(ch, X, Y))->f, boolean.Impl);
  Symbol g = law.x,
         v[4] = {unary(boolean.P0, boolean.P0), unary(boolean.P1, boolean.P0),
                 unary(boolean.P0, boolean.P1), unary(boolean.P1, boolean.P1)};
  Theorem sides[4], norm[4], neq[4][4] = {{0}};
  for (unsigned i = 0; i < 4; ++i) {
    Symbol p = term(boolean.Pair, v[i], v[(i + 1) % 4]);
    Theorem tail = logic_and_left(logic_assume(g));
    for (unsigned j = 0; j < i; ++j)
      tail = logic_and_right(tail);
    sides[i] = topology_matched(i == 3 ? tail : logic_and_left(tail),
                                term(edge, p, Y));
    Theorem verts = topology_implication("grid-edge-vertices", p, Y, sides[i]);
    norm[i] = sb_normal(v[i], Y, logic_and_left(verts));
    neq[i][(i + 1) % 4] =
        topology_implication("grid-edge-distinct", p, Y, sides[i]);
    neq[(i + 1) % 4][i] =
        sb_neq_reverse(neq[i][(i + 1) % 4], v[i], v[(i + 1) % 4]);
  }
  neq[0][2] = topology_matched(logic_and_left(logic_and_right(logic_assume(g))),
                               unary(boolean.Not, eq_value(v[0], v[2])));
  neq[2][0] = sb_neq_reverse(neq[0][2], v[0], v[2]);
  neq[1][3] =
      topology_matched(logic_and_right(logic_and_right(logic_assume(g))),
                       unary(boolean.Not, eq_value(v[1], v[3])));
  neq[3][1] = sb_neq_reverse(neq[1][3], v[1], v[3]);
  Symbol pred = term(edge, context.Bvar0, ctx_lift(Y)), w = unary(zero, v[0]),
         range = set_singleton(v[0]);
  Theorem simple = logic_from_truth(
              g, topology_truth("zero-walk-simple", v[0], v[0])),
          edges = logic_from_truth(
              g, topology_truth("zero-walk-edges", v[0], pred));
  Theorem ends = logic_from_truth(
              g, topology_truth("zero-walk-endpoints", v[0], v[0])),
          start = topology_equal_chain(logic_and_left(ends), norm[0]),
          end = topology_equal_chain(logic_and_right(ends), norm[0]);
  Theorem rangeEq = topology_equal_chain(
      logic_from_truth(g, topology_truth("zero-walk-vertex-image", v[0], v[0])),
      fol_object_congruence(norm[0], set_singleton(context.Bvar0)));
  Symbol n = boolean.False;
  Theorem zd=proof_diagonal_congruence(require_walk_count(topology_state),
                                      topology_opened(zero,v[0],v[0]));
  Theorem length=topology_exact_under(g,topology_chain(zd,
      topology_walk_singleton_count(unary(require_to_cpx(topology_state),v[0]))));
  Theorem nn = logic_from_truth(g, topology_walk_set_truth("nat-zero", X, Y));
  for (unsigned i = 1; i < 4; ++i) {
    /* Membership in the already-built vertex image, without inspecting its
     * graph. */
    Symbol r = set_singleton(v[0]);
    Theorem fresh = fol_rewrite_reverse(
        neq[i][0], proof_diagonal_congruence(
                       boolean.Not, set_singleton_membership(v[i], v[0])));
    for (unsigned j = 1; j < i; ++j) {
      Symbol single = set_singleton(v[j]);
      Theorem absent = fol_rewrite_reverse(
          neq[i][j], proof_diagonal_congruence(
                         boolean.Not, set_singleton_membership(v[i], v[j])));
      fresh = fol_rewrite_reverse(
          bool_implications_conjoin(fresh, absent),
          bool_not_or(set_in(v[i], r), set_in(v[i], single)));
      fresh = fol_rewrite_reverse(
          fresh, proof_diagonal_congruence(
                     boolean.Not, set_union2_membership(v[i], r, single)));
      r = set_union2(r, single);
    }
    fresh = fol_eq_rewrite_bounded(
        fresh,
        logic_eq_argument(boolean.Not,
                          topology_guarded_argument(
                              sets.In, logic_eq_symmetry(rangeEq), v[i], true),
                          Y, false),
        NULL);
    Symbol oldrange = unary(rangeOp, w);
    fresh = fol_eq_rewrite_bounded(
        fresh,
        logic_eq_argument(boolean.Not,
                          topology_guarded_argument(sets.In,
                                                    logic_eq_symmetry(norm[i]),
                                                    oldrange, false),
                          Y, false),
        NULL);
    Theorem aligned = topology_implication("grid-edge-aligned",
                                           term(boolean.Pair, v[i - 1], v[i]),
                                           Y, sides[i - 1]);
    aligned = fol_eq_rewrite_bounded(
        aligned,
        topology_guarded_argument(require_axis_aligned(topology_state),
                                  logic_eq_symmetry(end), v[i], false),
        NULL);
    Theorem valid =
        logic_and_left(fol_rewrite(simple, topology_opened(simpleOp, w, w)));
    Theorem newSimple = topology_implication(
        "append-walk-simple", w, v[i],
        bool_implications_conjoin(simple,
                                  bool_implications_conjoin(aligned, fresh)));
    Symbol last = term(boolean.Pair, unary(endOp, w),
                       unary(require_to_cpx(topology_state), v[i]));
    Theorem pairEq = logic_eq_congruence(boolean.Pair, end, norm[i]);
    Theorem step = fol_eq_rewrite_bounded(
        sides[i - 1], fol_object_congruence(logic_eq_symmetry(pairEq), pred),
        NULL);
    Theorem eval = topology_chain(ite_round_definition(ctx_let(last, pred)),
                                  fol_evaluate(last, pred));
    step = fol_rewrite_reverse(topology_matched(step, get_thm(eval)->f), eval);
    edges = topology_implication(
        "append-walk-edges", term(boolean.Pair, w, v[i]), pred,
        bool_implications_conjoin(valid,
                                  bool_implications_conjoin(edges, step)));
    start = topology_equal_chain(
        topology_implication("append-walk-start", w, v[i], valid), start);
    end = topology_equal_chain(
        topology_implication("append-walk-end", w, v[i], valid), norm[i]);
    Theorem image = topology_implication("append-walk-vertex-image", w, v[i], valid);
    Theorem changeRange = fol_object_congruence(
        rangeEq,
        set_union2(context.Bvar0, ctx_lift(set_singleton(unary(
                                      require_to_cpx(topology_state), v[i])))));
    image = topology_equal_chain(image, changeRange);
    image = topology_equal_chain(
        image, fol_object_congruence(
                   norm[i],
                   set_union2(ctx_lift(range), set_singleton(context.Bvar0))));
    range = set_union2(range, set_singleton(v[i]));
    rangeEq = image;
    Symbol nw = term(append, w, v[i]), ns = unary(succ, n);
    Theorem len = topology_walk_append_count(w,v[i],valid);
    len = topology_equal_chain(
        len, fol_object_congruence(length, unary(next, context.Bvar0)));
    len = topology_equal_chain(len, topology_walk_next_as_successor(n, nn));
    length = len;
    nn = topology_walk_set_apply("nat-successor", n, n, nn);
    n = ns;
    w = nw;
    simple = newSimple;
  }
  Theorem closing = fol_eq_rewrite_bounded(
      sides[3],
      fol_object_congruence(
          logic_eq_symmetry(logic_eq_congruence(boolean.Pair, end, start)),
          term(edge, context.Bvar0, ctx_lift(Y))),
      NULL);
  Symbol one = unary(succ, boolean.False), two = unary(succ, one);
  Theorem size = topology_ordinal_self_successor_member(one, g);
  Theorem sm = topology_exact_truth(
      topology_walk_set_truth("successor-membership", two, one));
  size =
      fol_rewrite_reverse(logic_or_intro(size, eq_value(one, two), false), sm);
  size = fol_rewrite(
      size, proof_congruence(sets.In, arithmetic_successor_zero(topology_state),
                             proof_refl(n)));
  size = fol_eq_rewrite_bounded(
      size,
      topology_guarded_argument(sets.In, logic_eq_symmetry(length),
                                boolean.True, true),
      NULL);
  Theorem result = bool_implications_conjoin(
      simple, bool_implications_conjoin(
                  edges, bool_implications_conjoin(closing, size)));
  result = fol_rewrite_reverse(
      topology_matched(result, get_thm(topology_opened(polygon, w, Y))->f),
      topology_opened(polygon, w, Y));
  Theorem wd = topology_opened(walk, X, X);
  wd = topology_chain(wd, fol_equal(get_thm(wd)->f, w));
  result =
      fol_rewrite_reverse(result, proof_congruence(polygon, wd, proof_refl(Y)));
  result = topology_matched(result, law.y);
  fol_operators_end(folds, 14);
  topology_uniform_end(uniform);
  return result;
}
/* Opposite corners are separated already by their first coordinates. */
static Theorem sb_pair_distinct(Symbol a, Symbol b, Symbol c, Symbol d,
                                Theorem less) {
  Symbol cp = require_complex_pair(topology_state),
         to = require_to_real(topology_state),
         lt = require_real_less(topology_state);
  Symbol p = term(cp, a, c), q = term(cp, b, d), e = eq_value(p, q),
         g = get_thm(less)->x, h = term(boolean.And, g, e);
  Theorem normalized = fol_rewrite_reverse(
      less, real_comparison_inputs_normalized(topology_state, lt, a, b));
  Theorem different =
      topology_strict_unequal(unary(to, a), unary(to, b), normalized);
  Theorem same = logic_and_left(fol_rewrite(
      logic_and_right(logic_assume(h)),
      complex_equation(topology_state, "cpx-pair-injective",
                       term(boolean.Pair, a, c), term(boolean.Pair, b, d))));
  return topology_negate_after_contradiction(
      logic_contradiction(same, logic_weaken(h, different), boolean.False));
}
static Theorem sb_cell_result(unsigned mode) {
  bool sideMembers = mode == 1;
  if (mode == 2) {
    require_topology_theorem(topology_state,
                             jordan_challenge("four-edge-grid-trace"));
    require_topology_theorem(topology_state,
                             jordan_challenge("polygon-edge-set-support"));
  }
  if (sideMembers) {
    require_topology_theorem(topology_state,
                             jordan_challenge("four-edge-grid-sides"));
    require_topology_theorem(topology_state,
                             jordan_challenge("axis-trace-symmetric"));
    require_topology_theorem(topology_state,
                             jordan_challenge("grid-edge-aligned"));
  }
  const char *deps[] = {"four-edge-grid-polygon", "horizontal-grid-edge",
                        "vertical-grid-edge", "grid-edge-symmetric"};
  for (unsigned i = 0; i < 4; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  require_complex_theorem(topology_state,
                          complex_challenge("cpx-pair-injective"));
  (void)real_comparison_inputs_normalized(
      topology_state, require_real_less(topology_state), X, Y);
  Symbol cell = require_grid_cell(topology_state),
         next = require_next_coordinate(topology_state),
         neighbor = require_grid_neighbor(topology_state),
         cp = require_complex_pair(topology_state),
         polygon = require_grid_polygon(topology_state),
         walk = require_four_corner_walk(topology_state),
         boundary = require_cell_boundary_walk(topology_state);
  FolFold uniform[12], folds[7];
  topology_uniform_scopes(uniform);
  FolOperator ops[] = {{cell, 0, 2},    {next, 0, 2},    {neighbor, 0, 2},
                       {cp, 0, 2},      {polygon, 0, 2}, {walk, 0, 1},
                       {boundary, 0, 1}};
  fol_operators_begin(folds, 7, ops);
  Symbol g = term(cell, X, Y), axis[2] = {boolean.P0, boolean.P1},
         grid[2] = {unary(boolean.P0, Y), unary(boolean.P1, Y)},
         v[2][2] = {
             {unary(boolean.P0, boolean.P0), unary(boolean.P1, boolean.P0)},
             {unary(boolean.P0, boolean.P1), unary(boolean.P1, boolean.P1)}};
  Theorem cells = fol_rewrite(logic_assume(g), topology_opened(cell, X, Y)),
          adj[2], typed[2][2], member[2][2], order[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol endpoints = term(boolean.Pair, v[k][0], v[k][1]);
    Theorem n = k ? logic_and_right(cells) : logic_and_left(cells);
    Theorem parts = fol_rewrite(n, topology_opened(next, axis[k], grid[k]));
    typed[k][0] = logic_and_left(logic_and_left(parts));
    typed[k][1] = logic_and_right(logic_and_left(parts));
    member[k][0] = logic_and_left(logic_and_left(logic_and_right(parts)));
    member[k][1] = logic_and_right(logic_and_left(logic_and_right(parts)));
    order[k] = logic_and_left(logic_and_right(logic_and_right(parts)));
    Theorem nd0 = topology_opened(next, axis[k], grid[k]),
            nd1 = topology_opened(next, endpoints, grid[k]);
    n = fol_rewrite(
        n, topology_chain(
               topology_chain(nd0, fol_equal(get_thm(nd0)->f, get_thm(nd1)->f)),
               proof_symm(nd1)));
    Theorem def = topology_opened(neighbor, endpoints, grid[k]);
    ThmBody cases = topology_application(get_thm(def)->f, boolean.Or);
    adj[k] = fol_rewrite_reverse(
        logic_or_intro(topology_matched(n, cases.x), cases.y, false), def);
  }
  Symbol p[4] = {term(cp, v[0][0], v[1][0]), term(cp, v[0][1], v[1][0]),
                 term(cp, v[0][1], v[1][1]), term(cp, v[0][0], v[1][1])};
  Theorem sides[4];
  for (unsigned k = 0; k < 4; ++k) {
    bool vertical = k % 2;
    unsigned fixed = k == 0 || k == 3 ? 0 : 1;
    unsigned varying = vertical ? 1 : 0, stationary = 1 - varying;
    Symbol endpoints = term(boolean.Pair, v[varying][0], v[varying][1]);
    Theorem premise = bool_implications_conjoin(
        adj[varying], bool_implications_conjoin(typed[stationary][fixed],
                                                member[stationary][fixed]));
    Theorem e = topology_implication(
        vertical ? "vertical-grid-edge" : "horizontal-grid-edge", endpoints,
        term(boolean.Pair, v[stationary][fixed], Y), premise);
    if (k >= 2)
      e = topology_implication("grid-edge-symmetric",
                               term(boolean.Pair, p[(k + 1) % 4], p[k]), Y, e);
    sides[k] =
        topology_matched(e, term(require_grid_edge(topology_state),
                                 term(boolean.Pair, p[k], p[(k + 1) % 4]), Y));
  }
  Theorem diagonal0 =
      sb_pair_distinct(v[0][0], v[0][1], v[1][0], v[1][1], order[0]);
  Theorem diagonal1 = sb_neq_reverse(
      sb_pair_distinct(v[0][0], v[0][1], v[1][1], v[1][0], order[0]), p[3],
      p[1]);
  Theorem all = sides[3];
  for (int i = 2; i >= 0; --i)
    all = bool_implications_conjoin(sides[i], all);
  Symbol corners = term(boolean.Pair, term(boolean.Pair, p[0], p[1]),
                        term(boolean.Pair, p[2], p[3]));
  Theorem result = topology_implication(
      sideMembers ? "four-edge-grid-sides" : "four-edge-grid-polygon", corners,
      Y,
      bool_implications_conjoin(
          all, bool_implications_conjoin(diagonal0, diagonal1)));
  Theorem def = topology_opened(boundary, X, X);
  def = topology_chain(def, fol_equal(get_thm(def)->f, unary(walk, corners)));
  if (sideMembers) {
    Symbol es = require_polygon_edge_set(topology_state),
           family = require_cell_edge_family(topology_state),
           raw = unary(es, unary(walk, corners));
    Theorem change = topology_chain(topology_opened(family, X, X),
                                    proof_diagonal_congruence(es, def));
    Theorem members[4], tail = result;
    for (unsigned i = 0; i < 4; ++i) {
      members[i] = i == 3 ? tail : logic_and_left(tail);
      if (i < 3)
        tail = logic_and_right(tail);
      ThmBody in = topology_application(get_thm(members[i])->y, sets.In);
      members[i] = topology_matched(members[i], set_in(in.x, raw));
      members[i] = fol_rewrite_reverse(
          members[i], proof_congruence(sets.In, proof_refl(in.x), change));
      if (i >= 2) {
        Theorem aligned = topology_implication(
            "grid-edge-aligned", term(boolean.Pair, p[i], p[(i + 1) % 4]), Y,
            sides[i]);
        Theorem symmetric = topology_implication("axis-trace-symmetric", p[i],
                                                 p[(i + 1) % 4], aligned);
        members[i] = fol_eq_rewrite_bounded(
            members[i],
            topology_guarded_argument(sets.In, symmetric, unary(family, X),
                                      false),
            NULL);
      }
    }
    result = members[3];
    for (int i = 2; i >= 0; --i)
      result = bool_implications_conjoin(members[i], result);
  } else if (mode == 2) {
    Symbol es = require_polygon_edge_set(topology_state),
           family = require_cell_edge_family(topology_state);
    result = topology_implication("polygon-edge-set-support",
                                  unary(walk, corners), Y, result);
    result = topology_equal_chain(
        result, topology_implication("four-edge-grid-trace", corners, Y, all));
    Theorem change = topology_chain(topology_opened(family, X, X),
                                    proof_diagonal_congruence(es, def));
    result = topology_equal_chain(
        topology_exact_under(g,
                             proof_diagonal_congruence(sets.Bigunion, change)),
        result);
  } else
    result = fol_rewrite_reverse(result,
                                 proof_congruence(polygon, def, proof_refl(Y)));
  fol_operators_end(folds, 7);
  topology_uniform_end(uniform);
  return result;
}
static Theorem grid_cell_boundary_polygon(void) {
  return sb_cell_result(false);
}
static Theorem grid_cell_boundary_sides(void) { return sb_cell_result(1); }
static Theorem grid_cell_boundary_trace(void) { return sb_cell_result(2); }
static Theorem grid_cell_boundary_two_connected(void) {
  require_topology_theorem(topology_state,
                           jordan_challenge("grid-cell-boundary-polygon"));
  require_topology_theorem(topology_state,
                           jordan_challenge("grid-polygon-two-connected"));
  Symbol cell = require_grid_cell(topology_state),
         w = unary(require_cell_boundary_walk(topology_state), X),
         family = require_cell_edge_family(topology_state),
         connected = require_grid_two_connected(topology_state);
  Theorem polygon = topology_implication("grid-cell-boundary-polygon", X, Y,
                                         logic_assume(term(cell, X, Y)));
  Theorem result =
      topology_implication("grid-polygon-two-connected", w, Y, polygon);
  return fol_rewrite_reverse(
      result, proof_congruence(connected, topology_opened(family, X, X),
                               proof_refl(Y)));
}
static Theorem four_edge_grid_trace(void) {
  const char *deps[] = {
      "zero-walk-valid",   "zero-walk-endpoints", "zero-walk-trace",
      "append-walk-valid", "append-walk-end",     "append-walk-start",
      "append-walk-trace", "grid-edge-vertices",  "grid-edge-aligned"};
  for (unsigned i = 0; i < sizeof(deps) / sizeof(*deps); ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  Symbol zero = require_zero_walk(topology_state),
         append = require_append_walk(topology_state),
         walk = require_four_corner_walk(topology_state),
         trace = require_walk_trace(topology_state),
         polygonTrace = require_polygon_trace(topology_state),
         axis = require_axis_trace(topology_state),
         edge = require_grid_edge(topology_state),
         endOp = require_walk_end(topology_state),
         startOp = require_walk_start(topology_state);
  FolFold uniform[12], folds[9];
  topology_uniform_scopes(uniform);
  FolOperator ops[] = {{zero, 0, 1},  {append, 0, 2},       {walk, 0, 1},
                       {trace, 0, 1}, {polygonTrace, 0, 1}, {axis, 0, 2},
                       {edge, 0, 2},  {endOp, 0, 1},        {startOp, 0, 1}};
  fol_operators_begin(folds, 9, ops);
  Symbol ch = definition_require(
      topology_state, &jordan_challenge("four-edge-grid-trace")->recipe);
  ThmBody law =
      topology_application(get_thm(topology_opened(ch, X, Y))->f, boolean.Impl);
  Symbol g = law.x;
  Symbol v[4] = {unary(boolean.P0, boolean.P0), unary(boolean.P1, boolean.P0),
                 unary(boolean.P0, boolean.P1), unary(boolean.P1, boolean.P1)};
  Theorem sides[4], norm[4], tail = logic_assume(g);
  for (unsigned i = 0; i < 4; ++i) {
    Symbol p = term(boolean.Pair, v[i], v[(i + 1) % 4]);
    sides[i] = topology_matched(i == 3 ? tail : logic_and_left(tail),
                                term(edge, p, Y));
    if (i < 3)
      tail = logic_and_right(tail);
    norm[i] = sb_normal(v[i], Y,
                        logic_and_left(topology_implication(
                            "grid-edge-vertices", p, Y, sides[i])));
  }
  Symbol w = unary(zero, v[0]), region = set_singleton(v[0]);
  Theorem valid =
      logic_from_truth(g, topology_truth("zero-walk-valid", v[0], v[0]));
  Theorem ends =
      logic_from_truth(g, topology_truth("zero-walk-endpoints", v[0], v[0]));
  Theorem start = topology_equal_chain(logic_and_left(ends), norm[0]),
          end = topology_equal_chain(logic_and_right(ends), norm[0]);
  Theorem support = topology_equal_chain(
      logic_from_truth(g, topology_truth("zero-walk-trace", v[0], v[0])),
      fol_object_congruence(norm[0], set_singleton(context.Bvar0)));
  for (unsigned i = 1; i < 4; ++i) {
    Symbol oldEnd = unary(endOp, w),
           toV = unary(require_to_cpx(topology_state), v[i]);
    Theorem side = topology_equal_chain(
        topology_guarded_argument(axis, end, toV, false),
        topology_guarded_argument(axis, norm[i], v[i - 1], true));
    Theorem enlarged =
        topology_implication("append-walk-trace", w, v[i], valid);
    enlarged = topology_equal_chain(
        enlarged, topology_guarded_argument(sets.Union2, support,
                                            term(axis, oldEnd, toV), false));
    enlarged = topology_equal_chain(
        enlarged, topology_guarded_argument(sets.Union2, side, region, true));
    Theorem newStart = topology_equal_chain(
        topology_implication("append-walk-start", w, v[i], valid), start);
    Theorem newEnd = topology_equal_chain(
        topology_implication("append-walk-end", w, v[i], valid), norm[i]);
    Theorem aligned = topology_implication("grid-edge-aligned",
                                           term(boolean.Pair, v[i - 1], v[i]),
                                           Y, sides[i - 1]);
    aligned = fol_eq_rewrite_bounded(
        aligned,
        topology_guarded_argument(require_axis_aligned(topology_state),
                                  logic_eq_symmetry(end), v[i], false),
        NULL);
    valid = topology_implication("append-walk-valid", w, v[i],
                                 bool_implications_conjoin(valid, aligned));
    w = term(append, w, v[i]);
    region = set_union2(region, term(axis, v[i - 1], v[i]));
    support = enlarged;
    start = newStart;
    end = newEnd;
  }
  Theorem closing = topology_equal_chain(
      topology_guarded_argument(axis, end, unary(startOp, w), false),
      topology_guarded_argument(axis, start, v[3], true));
  Theorem result = topology_exact_under(g, topology_opened(polygonTrace, w, w));
  result = topology_equal_chain(
      result, topology_guarded_argument(
                  sets.Union2, support,
                  term(axis, unary(endOp, w), unary(startOp, w)), false));
  result = topology_equal_chain(
      result, topology_guarded_argument(sets.Union2, closing, region, true));
  Theorem def = topology_opened(walk, X, X);
  def = topology_chain(def, fol_equal(get_thm(def)->f, w));
  result = topology_equal_chain(
      topology_exact_under(g, proof_diagonal_congruence(polygonTrace, def)),
      result);
  result = topology_matched(result, law.y);
  fol_operators_end(folds, 9);
  topology_uniform_end(uniform);
  return result;
}
static Theorem grid_edge_in_family_support(void) {
  require_topology_theorem(topology_state,
                           jordan_challenge("grid-edge-support-reflection"));
  require_set_theory_theorem(topology_state,
                             set_theory_challenge("singleton-union"));
  Symbol family = require_grid_edge_family(topology_state),
         axis = require_axis_trace(topology_state),
         edge = require_grid_edge(topology_state);
  FolFold uniform[12], folds[3];
  topology_uniform_scopes(uniform);
  FolOperator ops[] = {{family, 0, 2}, {axis, 0, 2}, {edge, 0, 2}};
  fol_operators_begin(folds, 3, ops);
  Symbol ch = definition_require(
      topology_state, &jordan_challenge("grid-edge-in-family-support")->recipe);
  ThmBody law =
      topology_application(get_thm(topology_opened(ch, X, Y))->f, boolean.Impl);
  Symbol g = law.x, p = boolean.P0, f = boolean.P1,
         e = term(axis, unary(boolean.P0, p), unary(boolean.P1, p)),
         one = set_singleton(e);
  Theorem given = logic_assume(g), isEdge = logic_and_left(given),
          isFamily = logic_and_left(logic_and_right(given)),
          sub = logic_and_right(logic_and_right(given));
  Theorem def = topology_opened(family, one, Y);
  Symbol all = get_thm(def)->f, z = fol_witness(all, false);
  ThmBody at = topology_application(
      get_thm(fol_evaluate(z, fol_body(all, false)))->f, boolean.Impl);
  Symbol h = term(boolean.And, g, at.x);
  Theorem same = fol_rewrite(logic_and_right(logic_assume(h)),
                             set_singleton_membership(z, e));
  Theorem ex = fol_exists_intro(
      at.y, p, bool_implications_conjoin(logic_weaken(h, isEdge), same));
  Theorem singletonFamily =
      fol_rewrite_reverse(fol_all_intro(all, logic_curry(ex)), def);
  Theorem singleUnion =
      topology_exact_truth(topology_walk_set_truth("singleton-union", e, e));
  sub = fol_rewrite_reverse(sub, proof_congruence(sets.Subset, singleUnion,
                                                  proof_refl(set_bigunion(f))));
  Theorem inclusion = topology_implication(
      "grid-edge-support-reflection", term(boolean.Pair, one, f), Y,
      bool_implications_conjoin(
          bool_implications_conjoin(singletonFamily, isFamily), sub));
  Theorem self = fol_rewrite_reverse(topology_exact_under(g, proof_refl(e)),
                                     set_singleton_membership(e, e));
  Theorem result = topology_subset_member(e, one, f, inclusion, self);
  result = topology_matched(result, law.y);
  fol_operators_end(folds, 3);
  topology_uniform_end(uniform);
  return result;
}
static Theorem sb_union_member(Theorem member, Symbol left, Symbol right,
                               bool inRight) {
  return fol_rewrite_reverse(
      logic_or_intro(
          member,
          inRight ? set_in(topology_application(get_thm(member)->y, sets.In).x,
                           left)
                  : set_in(topology_application(get_thm(member)->y, sets.In).x,
                           right),
          inRight),
      set_union2_membership(topology_application(get_thm(member)->y, sets.In).x,
                            left, right));
}
static Theorem four_edge_grid_sides(void) {
  const char *deps[] = {"four-edge-grid-polygon", "four-edge-grid-trace",
                        "polygon-edge-set-support", "polygon-edge-family",
                        "grid-edge-in-family-support"};
  for (unsigned i = 0; i < 5; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  Symbol walk = require_four_corner_walk(topology_state),
         axis = require_axis_trace(topology_state),
         es = require_polygon_edge_set(topology_state),
         edge = require_grid_edge(topology_state),
         trace = require_polygon_trace(topology_state);
  FolFold uniform[12], folds[5];
  topology_uniform_scopes(uniform);
  FolOperator ops[] = {
      {walk, 0, 1}, {axis, 0, 2}, {es, 0, 1}, {edge, 0, 2}, {trace, 0, 1}};
  fol_operators_begin(folds, 5, ops);
  Symbol ch = definition_require(
      topology_state, &jordan_challenge("four-edge-grid-sides")->recipe);
  ThmBody law =
      topology_application(get_thm(topology_opened(ch, X, Y))->f, boolean.Impl);
  Symbol g = law.x, w = unary(walk, X), family = unary(es, w),
         v[4] = {unary(boolean.P0, boolean.P0), unary(boolean.P1, boolean.P0),
                 unary(boolean.P0, boolean.P1), unary(boolean.P1, boolean.P1)},
         sides[4];
  Theorem polygon =
      topology_implication("four-edge-grid-polygon", X, Y, logic_assume(g));
  Theorem typed = topology_implication("polygon-edge-family", w, Y, polygon);
  Theorem support = topology_equal_chain(
      topology_implication("polygon-edge-set-support", w, Y, polygon),
      topology_implication("four-edge-grid-trace", X, Y,
                           logic_and_left(logic_assume(g))));
  Symbol regions[5] = {set_singleton(v[0])};
  for (unsigned i = 0; i < 4; ++i) {
    sides[i] = term(axis, v[i], v[(i + 1) % 4]);
    regions[i + 1] = set_union2(regions[i], sides[i]);
  }
  ThmBody supportEq =
      topology_application(get_thm(support)->y, equality_axioms.Eq);
  support =
      topology_matched(support, eq_value(set_bigunion(family), regions[4]));
  (void)supportEq;
  Theorem members[4], tail = logic_and_left(logic_assume(g));
  for (unsigned i = 0; i < 4; ++i) {
    Symbol z = set_subset_witness(sides[i], regions[4]),
           h = term(boolean.And, g, set_in(z, sides[i]));
    Theorem m = logic_and_right(logic_assume(h));
    m = sb_union_member(m, regions[i], sides[i], true);
    for (unsigned j = i + 1; j < 4; ++j)
      m = sb_union_member(m, regions[j], sides[j], false);
    Theorem sub = set_subset_intro(sides[i], regions[4], logic_curry(m));
    sub = fol_eq_rewrite_bounded(
        sub,
        topology_guarded_argument(sets.Subset, logic_eq_symmetry(support),
                                  sides[i], true),
        NULL);
    Theorem e = i == 3 ? tail : logic_and_left(tail);
    if (i < 3)
      tail = logic_and_right(tail);
    members[i] = topology_implication(
        "grid-edge-in-family-support",
        term(boolean.Pair, term(boolean.Pair, v[i], v[(i + 1) % 4]), family), Y,
        bool_implications_conjoin(e, bool_implications_conjoin(typed, sub)));
  }
  Theorem result = members[3];
  for (int i = 2; i >= 0; --i)
    result = bool_implications_conjoin(members[i], result);
  result = topology_matched(result, law.y);
  fol_operators_end(folds, 5);
  topology_uniform_end(uniform);
  return result;
}
static Theorem grid_block_two_connected(void) {
  const char *deps[] = {"grid-cell-boundary-two-connected",
                        "grid-cell-boundary-sides",
                        "grid-two-connected-shared-edge"};
  for (unsigned i = 0; i < 3; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  Symbol valid = require_grid_block_valid(topology_state),
         block = require_grid_block(topology_state),
         cell = require_grid_cell(topology_state),
         family = require_cell_edge_family(topology_state),
         conn = require_grid_two_connected(topology_state),
         next = require_next_coordinate(topology_state);
  FolFold uniform[12], folds[6];
  topology_uniform_scopes(uniform);
  FolOperator ops[] = {{valid, 0, 2},  {block, 0, 1}, {cell, 0, 2},
                       {family, 0, 1}, {conn, 0, 2},  {next, 0, 2}};
  fol_operators_begin(folds, 6, ops);
  Symbol g = term(valid, X, Y), c[2][4],
         grids[2] = {unary(boolean.P0, Y), unary(boolean.P1, Y)};
  for (unsigned a = 0; a < 2; ++a) {
    Symbol record = a ? boolean.P1 : boolean.P0;
    for (unsigned j = 0; j < 4; ++j)
      c[a][j] = unary(j % 2 ? boolean.P1 : boolean.P0,
                      unary(j / 2 ? boolean.P1 : boolean.P0, record));
  }
  Theorem adjacent[2][3],
      tail = fol_rewrite(logic_assume(g), topology_opened(valid, X, Y));
  for (unsigned i = 0; i < 6; ++i) {
    Theorem t = i == 5 ? tail : logic_and_left(tail);
    if (i < 5)
      tail = logic_and_right(tail);
    adjacent[i / 3][i % 3] = topology_matched(
        t, term(next, term(boolean.Pair, c[i / 3][i % 3], c[i / 3][i % 3 + 1]),
                grids[i / 3]));
  }
  Symbol families[9], prefix[9];
  Theorem members[9][4], connected = 0;
  for (unsigned i = 0; i < 9; ++i) {
    unsigned x = i % 3, y = i / 3;
    Symbol rectangle =
        term(boolean.Pair, term(boolean.Pair, c[0][x], c[0][x + 1]),
             term(boolean.Pair, c[1][y], c[1][y + 1]));
    Theorem cellFact = fol_rewrite_reverse(
        bool_implications_conjoin(adjacent[0][x], adjacent[1][y]),
        topology_opened(cell, rectangle, Y));
    families[i] = unary(family, rectangle);
    Theorem current = topology_implication("grid-cell-boundary-two-connected",
                                           rectangle, Y, cellFact),
            sides = topology_implication("grid-cell-boundary-sides", rectangle,
                                         Y, cellFact);
    for (unsigned j = 0; j < 4; ++j) {
      members[i][j] = j == 3 ? sides : logic_and_left(sides);
      if (j < 3)
        sides = logic_and_right(sides);
    }
    if (!i) {
      prefix[0] = families[0];
      connected = current;
      continue;
    }
    unsigned old = x ? i - 1 : i - 3, oldSide = x ? 1 : 2, newSide = x ? 3 : 0;
    Theorem left = members[old][oldSide];
    if (old)
      left = sb_union_member(left, prefix[old - 1], families[old], true);
    for (unsigned j = old + 1; j < i; ++j)
      left = sb_union_member(left, prefix[j - 1], families[j], false);
    ThmBody in = topology_application(get_thm(left)->y, sets.In);
    Symbol common = in.x;
    Theorem right =
        topology_matched(members[i][newSide], set_in(common, families[i]));
    Symbol intersection = set_intersect2(prefix[i - 1], families[i]);
    Theorem onBoth = fol_rewrite_reverse(
        bool_implications_conjoin(left, right),
        set_intersection_membership(common, prefix[i - 1], families[i]));
    Theorem nonempty = set_member_nonempty(intersection, common, onBoth);
    connected = topology_implication(
        "grid-two-connected-shared-edge",
        term(boolean.Pair, prefix[i - 1], families[i]), Y,
        bool_implications_conjoin(bool_implications_conjoin(connected, current),
                                  nonempty));
    prefix[i] = set_union2(prefix[i - 1], families[i]);
  }
  Theorem def = topology_opened(block, X, X);
  def = topology_chain(def, fol_equal(get_thm(def)->f, prefix[8]));
  Theorem result = fol_rewrite_reverse(
      connected, proof_congruence(conn, def, proof_refl(Y)));
  fol_operators_end(folds, 6);
  topology_uniform_end(uniform);
  return result;
}
static Theorem grid_block_support(void) {
  const char *deps[] = {"grid-cell-boundary-trace",
                        "closed-rectangle-coordinates",
                        "axis-trace-closed-rectangle"};
  for (unsigned i = 0; i < 3; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  require_complex_theorem(topology_state, complex_challenge("cpx-pair-real"));
  require_complex_theorem(topology_state, complex_challenge("cpx-pair-imag"));
  Symbol valid = require_grid_block_valid(topology_state),
         block = require_grid_block(topology_state),
         filled = require_grid_block_filled(topology_state),
         cell = require_grid_cell(topology_state),
         family = require_cell_edge_family(topology_state),
         next = require_next_coordinate(topology_state),
         cp = require_complex_pair(topology_state),
         closed = require_closed_rectangle(topology_state),
         axis = require_axis_trace(topology_state),
         aligned = require_axis_aligned(topology_state),
         le = require_real_le(topology_state);
  FolFold uniform[12], folds[10];
  topology_uniform_scopes(uniform);
  FolOperator ops[] = {{valid, 0, 2},  {block, 0, 1},  {filled, 0, 1},
                       {cell, 0, 2},   {family, 0, 1}, {next, 0, 2},
                       {cp, 0, 2},     {closed, 0, 2}, {axis, 0, 2},
                       {aligned, 0, 2}};
  fol_operators_begin(folds, 10, ops);
  Symbol g = term(valid, X, Y), c[2][4],
         grids[2] = {unary(boolean.P0, Y), unary(boolean.P1, Y)};
  for (unsigned a = 0; a < 2; ++a) {
    Symbol record = a ? boolean.P1 : boolean.P0;
    for (unsigned j = 0; j < 4; ++j)
      c[a][j] = unary(j % 2 ? boolean.P1 : boolean.P0,
                      unary(j / 2 ? boolean.P1 : boolean.P0, record));
  }
  Theorem adjacent[2][3], order[2][3], lower[2][4], upper[2][4],
      tail = fol_rewrite(logic_assume(g), topology_opened(valid, X, Y));
  for (unsigned i = 0; i < 6; ++i) {
    unsigned a = i / 3, k = i % 3;
    Theorem t = i == 5 ? tail : logic_and_left(tail);
    if (i < 5)
      tail = logic_and_right(tail);
    Symbol span = term(boolean.Pair, c[a][k], c[a][k + 1]);
    adjacent[a][k] = topology_matched(t, term(next, span, grids[a]));
    Theorem opened =
        fol_rewrite(adjacent[a][k], topology_opened(next, span, grids[a]));
    Theorem strict = logic_and_left(logic_and_right(logic_and_right(opened)));
    order[a][k] = topology_strict_to_weak(c[a][k], c[a][k + 1], strict);
  }
  for (unsigned a = 0; a < 2; ++a) {
    lower[a][0] = logic_from_truth(g, le_reflexive(c[a][0]));
    upper[a][3] = logic_from_truth(g, le_reflexive(c[a][3]));
    for (unsigned k = 1; k < 4; ++k)
      lower[a][k] = topology_transitive(c[a][0], c[a][k - 1], c[a][k],
                                        lower[a][k - 1], order[a][k - 1]);
    for (int k = 2; k >= 0; --k)
      upper[a][k] = topology_transitive(c[a][k], c[a][k + 1], c[a][3],
                                        order[a][k], upper[a][k + 1]);
  }
  Symbol spans[2] = {term(boolean.Pair, c[0][0], c[0][3]),
                     term(boolean.Pair, c[1][0], c[1][3])},
         rectangle = term(closed, spans[0], spans[1]), families[9], prefix = 0;
  Theorem inclusion = 0;
  for (unsigned i = 0; i < 9; ++i) {
    unsigned x = i % 3, y = i / 3;
    Symbol cr = term(boolean.Pair, term(boolean.Pair, c[0][x], c[0][x + 1]),
                     term(boolean.Pair, c[1][y], c[1][y + 1]));
    Theorem cellFact = fol_rewrite_reverse(
        bool_implications_conjoin(adjacent[0][x], adjacent[1][y]),
        topology_opened(cell, cr, Y));
    Theorem support =
        topology_implication("grid-cell-boundary-trace", cr, Y, cellFact);
    unsigned dx[] = {0, 1, 1, 0}, dy[] = {0, 0, 1, 1};
    Symbol p[4];
    Theorem member[4];
    for (unsigned j = 0; j < 4; ++j) {
      unsigned xx = x + dx[j], yy = y + dy[j];
      p[j] = term(cp, c[0][xx], c[1][yy]);
      Theorem bounds = bool_implications_conjoin(
          bool_implications_conjoin(lower[0][xx], upper[0][xx]),
          bool_implications_conjoin(lower[1][yy], upper[1][yy]));
      Theorem law = topology_exact_truth(
          topology_truth("closed-rectangle-coordinates",
                         term(boolean.Pair, c[0][xx], c[1][yy]),
                         term(boolean.Pair, spans[0], spans[1])));
      member[j] =
          fol_rewrite_reverse(topology_matched(bounds, get_thm(law)->f), law);
    }
    Symbol region = set_singleton(p[0]);
    Theorem inside = bool_implication_transitive(
        bool_implications_conjoin(member[0], member[0]),
        set_upair_subset(p[0], p[0], rectangle));
    inside = fol_rewrite_reverse(
        inside, proof_congruence(sets.Subset,
                                 topology_opened(sets.Singleton, p[0], p[0]),
                                 proof_refl(rectangle)));
    for (unsigned j = 0; j < 4; ++j) {
      unsigned k = (j + 1) % 4;
      bool vertical = j % 2;
      Symbol coord = vertical ? require_complex_real_part(topology_state)
                              : require_complex_imag_part(topology_state),
             other = vertical ? require_complex_imag_part(topology_state)
                              : require_complex_real_part(topology_state);
      const char *name = vertical ? "cpx-pair-real" : "cpx-pair-imag";
      Theorem a = complex_equation(topology_state, name, c[0][x + dx[j]],
                                   c[1][y + dy[j]]),
              b = complex_equation(topology_state, name, c[0][x + dx[k]],
                                   c[1][y + dy[k]]);
      Theorem same = topology_exact_under(g, topology_chain(a, proof_symm(b)));
      Theorem align = logic_or_intro(
          same, eq_value(unary(other, p[j]), unary(other, p[k])), !vertical);
      align = fol_rewrite_reverse(
          topology_matched(align,
                           get_thm(topology_opened(aligned, p[j], p[k]))->f),
          topology_opened(aligned, p[j], p[k]));
      Theorem side = topology_implication(
          "axis-trace-closed-rectangle", term(boolean.Pair, p[j], p[k]),
          term(boolean.Pair, spans[0], spans[1]),
          bool_implications_conjoin(
              align, bool_implications_conjoin(member[j], member[k])));
      Symbol segment = term(axis, p[j], p[k]);
      inside = bool_implication_transitive(
          bool_implications_conjoin(inside, side),
          set_union_subset(region, segment, rectangle));
      region = set_union2(region, segment);
      (void)coord;
    }
    families[i] = unary(family, cr);
    support =
        topology_matched(support, eq_value(set_bigunion(families[i]), region));
    inside = fol_eq_rewrite_bounded(
        inside,
        topology_guarded_argument(sets.Subset, logic_eq_symmetry(support),
                                  rectangle, false),
        NULL);
    if (!i) {
      inclusion = inside;
      prefix = families[i];
      continue;
    }
    inclusion = bool_implication_transitive(
        bool_implications_conjoin(inclusion, inside),
        set_union_subset(set_bigunion(prefix), set_bigunion(families[i]),
                         rectangle));
    inclusion = fol_rewrite_reverse(
        inclusion,
        proof_congruence(sets.Subset, set_bigunion_union(prefix, families[i]),
                         proof_refl(rectangle)));
    prefix = set_union2(prefix, families[i]);
  }
  Theorem bd = topology_opened(block, X, X);
  bd = topology_chain(bd, fol_equal(get_thm(bd)->f, prefix));
  Theorem fd = topology_opened(filled, X, X);
  fd = topology_chain(fd, fol_equal(get_thm(fd)->f, rectangle));
  Theorem result = fol_rewrite_reverse(
      inclusion,
      proof_congruence(sets.Subset,
                       proof_diagonal_congruence(sets.Bigunion, bd), fd));
  (void)le;
  fol_operators_end(folds, 10);
  topology_uniform_end(uniform);
  return result;
}
static Theorem sb_poly(Symbol a, Symbol b, const Symbol atoms[4],
                       const Theorem normalized[4]) {
  return real_polynomial_equal(topology_state, a, b, 4, atoms, normalized);
}
static Theorem uniform_window_proof(bool cover) {
  require_topology_theorem(topology_state,
                           jordan_challenge("absolute-strict-upper"));
  require_real_theorem(topology_state,
                       real_challenge("real-normalize-idempotent"));
  Symbol to = require_to_real(topology_state),
         add = require_real_add(topology_state),
         sub = require_real_sub(topology_state),
         neg = require_real_neg(topology_state),
         le = require_real_le(topology_state),
         lt = require_real_less(topology_state);
  Symbol raw[4] = {boolean.P0, boolean.P1, unary(boolean.P0, Y),
                   unary(boolean.P1, Y)},
         atoms[4];
  Theorem normalized[4];
  for (unsigned i = 0; i < 4; ++i) {
    atoms[i] = unary(to, raw[i]);
    normalized[i] = real_equation(topology_state, "real-normalize-idempotent",
                                  raw[i], raw[i]);
  }
  Symbol a = atoms[0], t = atoms[1], h = atoms[2], r = atoms[3],
         a1 = term(add, a, h), a2 = term(add, a1, h), a3 = term(add, a2, h),
         h2 = term(add, h, h);
  /* Prepare shared arithmetic outside local folding boundaries. */
  (void)topology_real_ball_bounds(X, Y, boolean.True);
  const char *arithmetic[] = {"real-add-assoc", "real-add-comm",
                              "real-add-zero", "real-add-inverse",
                              "real-neg-add"};
  for (unsigned i = 0; i < sizeof(arithmetic) / sizeof(*arithmetic); ++i)
    require_real_theorem(topology_state, real_challenge(arithmetic[i]));
  FolFold uniform[12];
  topology_uniform_scopes(uniform);
  Symbol ch = definition_require(
      topology_state,
      &jordan_challenge(cover ? "uniform-window-cover" : "uniform-window-bound")
           ->recipe);
  ThmBody law =
      topology_application(get_thm(topology_opened(ch, X, Y))->f, boolean.Impl);
  Symbol g = law.x;
  Theorem given = logic_assume(g),
          lower = logic_and_left(logic_and_left(given)),
          upper = logic_and_right(logic_and_left(given)),
          extra = logic_and_right(given), result;
  lower = topology_matched(lower, term(le, a1, t));
  upper = topology_matched(upper, term(lt, t, a2));
  if (cover) {
    Theorem close = fol_rewrite(
        topology_matched(
            extra,
            term(lt, unary(require_real_abs(topology_state), term(sub, r, t)),
                 h)),
        topology_real_ball_bounds(r, t, h));
    Theorem lo = real_order_add(topology_state, a1, t, unary(neg, h), lower);
    lo = fol_rewrite(
        lo, proof_congruence(
                le, sb_poly(term(add, a1, unary(neg, h)), a, atoms, normalized),
                sb_poly(term(add, t, unary(neg, h)), term(sub, t, h), atoms,
                        normalized)));
    lo = topology_weak_strict(a, term(sub, t, h), r, lo, logic_and_left(close));
    Theorem hi = topology_strict_add(t, a2, h, upper);
    hi = topology_strict_weak(r, term(add, t, h), a3, logic_and_right(close),
                              topology_strict_to_weak(term(add, t, h), a3, hi));
    result = bool_implications_conjoin(topology_strict_to_weak(a, r, lo),
                                       topology_strict_to_weak(r, a3, hi));
  } else {
    Theorem ar = topology_matched(logic_and_left(extra), term(le, a, r)),
            ra3 = topology_matched(logic_and_right(extra), term(le, r, a3));
    Theorem first = real_order_add(topology_state, a1, t, h2, lower);
    first = fol_rewrite(
        first,
        proof_congruence(le, sb_poly(term(add, a1, h2), a3, atoms, normalized),
                         proof_refl(term(add, t, h2))));
    first = topology_transitive(r, a3, term(add, t, h2), ra3, first);
    first = real_order_add(topology_state, r, term(add, t, h2), unary(neg, t),
                           first);
    first = fol_rewrite(
        first,
        proof_congruence(le,
                         sb_poly(term(add, r, unary(neg, t)), term(sub, r, t),
                                 atoms, normalized),
                         sb_poly(term(add, term(add, t, h2), unary(neg, t)), h2,
                                 atoms, normalized)));
    Theorem second = real_order_add(topology_state, a, r, h2, ar);
    second = fol_rewrite(
        second,
        proof_congruence(le, sb_poly(term(add, a, h2), a2, atoms, normalized),
                         proof_refl(term(add, r, h2))));
    second = topology_transitive(t, a2, term(add, r, h2),
                                 topology_strict_to_weak(t, a2, upper), second);
    second = real_order_add(topology_state, t, term(add, r, h2), unary(neg, r),
                            second);
    second = fol_rewrite(
        second, proof_congruence(
                    le,
                    sb_poly(term(add, t, unary(neg, r)),
                            unary(neg, term(sub, r, t)), atoms, normalized),
                    sb_poly(term(add, term(add, r, h2), unary(neg, r)), h2,
                            atoms, normalized)));
    result = topology_absolute_upper(term(sub, r, t), h2, first, second);
  }
  result = topology_matched(result, law.y);
  topology_uniform_end(uniform);
  return result;
}
static Theorem uniform_window_cover(void) { return uniform_window_proof(true); }
static Theorem uniform_window_bound(void) {
  return uniform_window_proof(false);
}
TopologyDerivation topology_sample_blocks_derivation(const char *name) {
  if (!strcmp(name, "four-edge-grid-polygon"))
    return four_edge_grid_polygon;
  if (!strcmp(name, "grid-cell-boundary-polygon"))
    return grid_cell_boundary_polygon;
  if (!strcmp(name, "grid-cell-boundary-two-connected"))
    return grid_cell_boundary_two_connected;
  if (!strcmp(name, "four-edge-grid-trace"))
    return four_edge_grid_trace;
  if (!strcmp(name, "grid-edge-in-family-support"))
    return grid_edge_in_family_support;
  if (!strcmp(name, "four-edge-grid-sides"))
    return four_edge_grid_sides;
  if (!strcmp(name, "grid-cell-boundary-sides"))
    return grid_cell_boundary_sides;
  if (!strcmp(name, "grid-block-two-connected"))
    return grid_block_two_connected;
  if (!strcmp(name, "grid-cell-boundary-trace"))
    return grid_cell_boundary_trace;
  if (!strcmp(name, "grid-block-support"))
    return grid_block_support;
  if (!strcmp(name, "uniform-window-cover"))
    return uniform_window_cover;
  if (!strcmp(name, "uniform-window-bound"))
    return uniform_window_bound;
  return NULL;
}
