#include "definitions/jordan/marked-cuts.h"
/* Component membership here means joining by elementary edges. Keeping the
 * zero walk makes adjacent removed edges (an isolated vertex) ordinary cases. */
static Symbol marked_edge_body(Symbol env) {
  Symbol b = context.Bvar0, grid = unary(boolean.P1, env), family = unary(boolean.P0, env);
  return term(
      boolean.And, term(require_grid_edge(topology_state), b, ctx_lift(grid)),
      set_in(term(require_axis_trace(topology_state), unary(boolean.P0, b), unary(boolean.P1, b)),
             ctx_lift(family)));
}
static Symbol marked_join(Symbol a, Symbol b, Symbol env) {
  return term(require_grid_family_joined(topology_state), term(boolean.Pair, a, b), env);
}
static Theorem marked_join_intro(Symbol a, Symbol b, Symbol env, Symbol w, Theorem simple,
                                 Theorem ends, Theorem edges) {
  Theorem def =
      topology_opened(require_grid_family_joined(topology_state), term(boolean.Pair, a, b), env);
  return fol_rewrite_reverse(
      fol_exists_intro(get_thm(def)->f, w,
                       bool_implications_conjoin(simple, bool_implications_conjoin(ends, edges))),
      def);
}
static Theorem marked_join_open(Symbol a, Symbol b, Symbol env, Theorem fact) {
  return fol_exists_eliminate(fol_rewrite(
      ear_match(fact, marked_join(a, b, env)),
      topology_opened(require_grid_family_joined(topology_state), term(boolean.Pair, a, b), env)));
}
PROFILE_STATIC_PROOF(grid_family_joined_reflexive, (void), ()) {
  const char *deps[] = {"zero-walk-simple", "zero-walk-endpoints", "zero-walk-edges"};
  for (unsigned i = 0; i < 3; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  require_complex_theorem(topology_state, complex_challenge("cpx-normalize"));
  EarScopes s;
  ear_scopes(&s);
  FolFold fold;
  fol_fold_begin(&fold, require_grid_family_joined(topology_state));
  ThmBody law = conn_law("grid-family-joined-reflexive");
  Symbol g = law.x, w = unary(require_zero_walk(topology_state), X);
  Theorem fixed = complex_fixed(X, logic_assume(g)),
          ends = logic_from_truth(g, topology_truth("zero-walk-endpoints", X, X));
  ends = bool_implications_conjoin(topology_equal_chain(logic_and_left(ends), fixed),
                                   topology_equal_chain(logic_and_right(ends), fixed));
  Theorem result = marked_join_intro(
      X, X, Y, w, logic_from_truth(g, topology_truth("zero-walk-simple", X, X)), ends,
      logic_from_truth(g, topology_truth("zero-walk-edges", X, marked_edge_body(Y))));
  fol_fold_end(&fold);
  ear_end(&s);
  return result;
}
PROFILE_STATIC_PROOF(grid_family_joined_transitive, (void), ()) {
  require_topology_theorem(topology_state, jordan_challenge("walk-simple-splice"));
  EarScopes s;
  ear_scopes(&s);
  FolFold fold;
  fol_fold_begin(&fold, require_grid_family_joined(topology_state));
  ThmBody law = conn_law("grid-family-joined-transitive");
  Symbol g = law.x, a = boolean.P0, b = unary(boolean.P0, boolean.P1),
         c = unary(boolean.P1, boolean.P1);
  Theorem given = logic_assume(g),
          source[] = {marked_join_open(a, b, Y, logic_and_left(given)),
                      marked_join_open(b, c, Y, logic_and_right(given))},
          simple[2], ends[2], edges[2], valid[2];
  Symbol w[2];
  for (unsigned i = 0; i < 2; ++i) {
    simple[i] = logic_and_left(source[i]);
    w[i] =
        topology_application(get_thm(simple[i])->y, require_vertex_simple_walk(topology_state)).x;
    Theorem rest = logic_and_right(source[i]);
    ends[i] = logic_and_left(rest);
    edges[i] = logic_and_right(rest);
    valid[i] = ear_valid(w[i], simple[i]);
  }
  Theorem join = topology_equal_chain(logic_and_right(ends[0]),
                                      logic_eq_symmetry(logic_and_left(ends[1]))),
          ex = topology_implication(
              "walk-simple-splice", term(boolean.Pair, w[0], w[1]), marked_edge_body(Y),
              bool_implications_conjoin(
                  bool_implications_conjoin(valid[0], valid[1]),
                  bool_implications_conjoin(join, bool_implications_conjoin(edges[0], edges[1]))));
  Symbol v = fol_witness(get_thm(ex)->y, true);
  Theorem chosen = logic_and_right(fol_exists_eliminate(ex)), ve = logic_and_left(chosen),
          rest = logic_and_right(chosen);
  ve = bool_implications_conjoin(
      topology_equal_chain(logic_and_left(ve), logic_and_left(ends[0])),
      topology_equal_chain(logic_and_right(ve), logic_and_right(ends[1])));
  Theorem result = marked_join_intro(a, c, Y, v, logic_and_right(rest), ve, logic_and_left(rest));
  fol_fold_end(&fold);
  ear_end(&s);
  return result;
}
static Theorem marked_reverse_edge(Symbol p, Theorem fact, void *data) {
  Symbol env = *(Symbol *)data, grid = unary(boolean.P1, env), family = unary(boolean.P0, env),
         a = unary(boolean.P0, p), b = unary(boolean.P1, p);
  Theorem edge = logic_and_left(fact), member = logic_and_right(fact),
          reverse = topology_implication("grid-edge-symmetric", p, grid, edge),
          same = topology_implication("axis-trace-symmetric", a, b,
                                      topology_implication("grid-edge-aligned", p, grid, edge));
  return bool_implications_conjoin(reverse, ear_member_move(member, same, family));
}
PROFILE_STATIC_PROOF(grid_family_joined_symmetric, (void), ()) {
  const char *deps[] = {"reverse-walk-simple", "reverse-walk-edges", "reverse-walk-endpoints",
                        "grid-edge-symmetric", "grid-edge-aligned",  "axis-trace-symmetric"};
  for (unsigned i = 0; i < 6; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  EarScopes s;
  ear_scopes(&s);
  FolFold fold;
  fol_fold_begin(&fold, require_grid_family_joined(topology_state));
  ThmBody law = conn_law("grid-family-joined-symmetric");
  Symbol g = law.x, a = boolean.P0, b = boolean.P1;
  Theorem chosen = marked_join_open(a, b, Y, logic_assume(g)), simple = logic_and_left(chosen);
  Symbol w = topology_application(get_thm(simple)->y, require_vertex_simple_walk(topology_state)).x,
         rw = unary(require_reverse_walk(topology_state), w);
  Theorem rest = logic_and_right(chosen), ends = logic_and_left(rest),
          edges = logic_and_right(rest), natural = ear_natural(w, ear_valid(w, simple)),
          reverseLaw = topology_truth("reverse-walk-edges", w, marked_edge_body(Y));
  ThmBody imp = topology_application(get_thm(reverseLaw)->f, boolean.Impl),
          pre = topology_application(imp.x, boolean.And),
          edgeApp = topology_application(pre.y, require_walk_edges(topology_state));
  Symbol env = Y;
  Theorem flipped =
              ear_map_edges(w, marked_edge_body(Y), edgeApp.y, edges, marked_reverse_edge, &env),
          reversed = fol_apply_bounded(logic_from_truth(g, reverseLaw),
                                       bool_implications_conjoin(natural, flipped), NULL),
          revEnds = topology_implication("reverse-walk-endpoints", w, w, natural);
  revEnds = bool_implications_conjoin(
      topology_equal_chain(logic_and_left(revEnds), logic_and_right(ends)),
      topology_equal_chain(logic_and_right(revEnds), logic_and_left(ends)));
  Theorem result = marked_join_intro(
      b, a, Y, rw, topology_implication("reverse-walk-simple", w, w, simple), revEnds, reversed);
  fol_fold_end(&fold);
  ear_end(&s);
  return result;
}
/* Folded interface for a natural slice. No graph substitution below the
 * slice's public value/endpoint laws is required. */
typedef struct {
  Symbol w, span;
  Theorem length, first, last, sum, rawSum;
} MarkedSlice;
static MarkedSlice marked_slice(Symbol w, Symbol a, Symbol m, Theorem na, Theorem nm) {
  Symbol g = get_thm(na)->x, to = require_to_nat(topology_state),
         add = require_integer_add(topology_state), apply = require_graph_apply(topology_state),
         f = w;
  MarkedSlice r = {0};
  r.span = term(boolean.Pair, a, m);
  r.w = term(require_slice_walk(topology_state), w, r.span);
  Theorem fa = topology_walk_fixed_natural(a, na), fm = topology_walk_fixed_natural(m, nm),
          facts = logic_from_truth(g, topology_truth("slice-walk-endpoints", w, r.span));
  r.length = topology_equal_chain(
      logic_and_left(logic_from_truth(g, topology_truth("slice-walk-graph", w, r.span))), fm);
  r.first =
      topology_equal_chain(logic_and_left(facts), topology_guarded_argument(apply, fa, f, true));
  r.rawSum = topology_equal_chain(topology_guarded_argument(add, fa, unary(to, m), false),
                                  topology_guarded_argument(add, fm, a, true));
  r.sum = r.rawSum;
  r.last = topology_equal_chain(logic_and_right(facts),
                                topology_guarded_argument(apply, r.rawSum, f, true));
  return r;
}
PROFILE_STATIC_PROOF(simple_walk_split, (void), ()) {
  const char *deps[] = {"walk-gap-indices", "slice-walk-simple", "slice-walk-edges",
                        "slice-walk-endpoints", "slice-walk-graph"};
  for (unsigned i = 0; i < 5; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  require_arithmetic_theorem(topology_state, arithmetic_challenge("int-add-zero-left"));
  require_set_theory_theorem(topology_state, set_theory_challenge("nat-zero"));
  EarScopes s;
  ear_scopes(&s);
  FolFold subFold;
  fol_fold_begin(&subFold, require_integer_sub(topology_state));
  ThmBody law = conn_law("simple-walk-split");
  Symbol g = law.x, w = boolean.P0, k = boolean.P1, n = topology_walk_count(w),
         f = w, d = term(require_integer_sub(topology_state), n, k),
         apply = require_graph_apply(topology_state), succ = require_successor(topology_state),
         sn = unary(succ, n);
  Theorem given = logic_assume(g), simple = logic_and_left(given), rest = logic_and_right(given),
          positive = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem kn = logic_and_left(rest), edges = logic_and_right(rest),
          nn = ear_natural(w, ear_valid(w, simple)),
          nk = topology_walk_set_apply("nat-member", n, k, bool_implications_conjoin(nn, kn)),
          nz = logic_from_truth(g, topology_walk_set_truth("nat-zero", X, Y)),
          ks = fol_rewrite_reverse(
              logic_or_intro(kn, eq_value(k, n), false),
              topology_exact_truth(topology_walk_set_truth("successor-membership", n, k)));
  Theorem gaps =
      topology_implication("walk-gap-indices", term(boolean.Pair, n, k), boolean.False,
                           bool_implications_conjoin(nn, bool_implications_conjoin(ks, positive)));
  rest = logic_and_right(logic_and_right(gaps));
  Theorem nd = logic_and_left(rest);
  rest = logic_and_right(logic_and_right(rest));
  Theorem restore = logic_and_left(rest), shorter = logic_and_right(rest),
          zeroD = topology_equal_chain(
              logic_from_truth(g, ear_arithmetic("int-add-zero-left", d, d)), ear_int_fixed(d, nd));
  shorter = ear_member_move(shorter, zeroD, n);
  MarkedSlice a = marked_slice(w, boolean.False, k, nz, nk), b = marked_slice(w, k, d, nk, nd);
  Theorem zeroK = topology_equal_chain(
      logic_from_truth(g, ear_arithmetic("int-add-zero-left", k, k)), ear_int_fixed(k, nk));
  a.sum = topology_equal_chain(a.sum, zeroK);
  b.sum = topology_equal_chain(b.sum, restore);
  Theorem bounds[] = {ear_member_move(ks, logic_eq_symmetry(a.sum), sn),
                      ear_member_move(ear_self_bound(n, g), logic_eq_symmetry(b.sum), sn)},
          simpleA = topology_implication("slice-walk-simple", w, a.span,
                                         bool_implications_conjoin(simple, bounds[0])),
          simpleB = topology_implication("slice-walk-simple", w, b.span,
                                         bool_implications_conjoin(simple, bounds[1])),
          edgeA = topology_implication(
              "slice-walk-edges", term(boolean.Pair, w, a.span), Y,
              bool_implications_conjoin(nn, bool_implications_conjoin(bounds[0], edges))),
          edgeB = topology_implication(
              "slice-walk-edges", term(boolean.Pair, w, b.span), Y,
              bool_implications_conjoin(nn, bool_implications_conjoin(bounds[1], edges)));
  a.first = topology_equal_chain(
      a.first, topology_exact_under(
                   g, proof_symm(topology_opened(require_walk_start(topology_state), w, w))));
  a.last = topology_equal_chain(a.last, topology_guarded_argument(apply, zeroK, f, true));
  b.last = topology_equal_chain(b.last, topology_guarded_argument(apply, restore, f, true));
  Theorem lastOpen = topology_equal_chain(
      topology_exact_under(g, topology_opened(require_walk_end(topology_state), w, w)),
      topology_guarded_argument(apply, topology_walk_fixed_natural(n, nn), f, true));
  b.last = topology_equal_chain(b.last, logic_eq_symmetry(lastOpen));
  Theorem lenA = ear_member_move(kn, logic_eq_symmetry(a.length), n),
          lenB = ear_member_move(shorter, logic_eq_symmetry(b.length), n),
          result = bool_implications_conjoin(
              bool_implications_conjoin(simpleA, simpleB),
              bool_implications_conjoin(
                  bool_implications_conjoin(edgeA, edgeB),
                  bool_implications_conjoin(
                      bool_implications_conjoin(
                          a.first, bool_implications_conjoin(
                                       a.last, bool_implications_conjoin(b.first, b.last))),
                      bool_implications_conjoin(lenA, lenB))));
  fol_fold_end(&subFold);
  ear_end(&s);
  return result;
}
typedef struct {
  Symbol available, boundary, grid, retained, edgeEnv, oldEnv, vertices;
} MarkedEnv;
static MarkedEnv marked_env(Symbol y) {
  MarkedEnv v;
  v.available = unary(boolean.P0, y);
  v.boundary = unary(boolean.P0, unary(boolean.P1, y));
  Symbol tail = unary(boolean.P1, unary(boolean.P1, y));
  v.grid = unary(boolean.P0, tail);
  v.retained = unary(boolean.P1, tail);
  v.edgeEnv = term(boolean.Pair, v.available, v.grid);
  v.oldEnv = term(boolean.Pair, v.retained, v.grid);
  v.vertices = term(boolean.Pair, v.boundary, v.grid);
  return v;
}
static Theorem marked_candidate_intro(Symbol w, Symbol data, Theorem simple, Theorem edges,
                                      Theorem first, Theorem last, Theorem separate) {
  return fol_rewrite_reverse(
      bool_implications_conjoin(
          simple,
          bool_implications_conjoin(
              edges, bool_implications_conjoin(first, bool_implications_conjoin(last, separate)))),
      topology_opened(require_grid_component_bridge(topology_state), w, data));
}
static Theorem marked_vertex_move(Theorem fact, Theorem same, MarkedEnv *v) {
  return ear_rewrite(fact, topology_guarded_argument(require_grid_family_vertex(topology_state),
                                                     same, v->vertices, false));
}
PROFILE_STATIC_PROOF(grid_component_shortest_bridge, (void), ()) {
  const char *deps[] = {"simple-walk-split", "grid-family-joined-transitive", "grid-walk-vertices"};
  for (unsigned i = 0; i < 3; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state, set_theory_challenge("minimum-value"));
  EarScopes s;
  ear_scopes(&s);
  FolFold folds[3];
  FolOperator ops[] = {{require_grid_component_bridge(topology_state), 0, 2},
                       {require_grid_family_joined(topology_state), 0, 2},
                       {require_integer_sub(topology_state), 0, 2}};
  fol_operators_begin(folds, 3, ops);
  ThmBody law = conn_law("grid-component-shortest-bridge");
  Symbol g = law.x, candidate = require_grid_component_bridge(topology_state),
         predicate = term(candidate, context.Bvar0, ctx_lift(Y)),
         value = topology_walk_count(context.Bvar0);
  MarkedEnv v = marked_env(Y);
  Theorem ex = fol_exists_intro(quant_exists(predicate), X, logic_assume(g)),
          min = topology_walk_set_apply("minimum-value", predicate, value, ex);
  Symbol w = fol_witness(get_thm(min)->y, true), n = topology_walk_count(w), f = w,
         a = unary(require_walk_start(topology_state), w),
         b = unary(require_walk_end(topology_state), w);
  Theorem chosen = fol_exists_eliminate(min),
          cw = ear_match(logic_and_left(chosen), term(candidate, w, Y)),
          minimal = logic_and_right(chosen),
          parts = fol_rewrite(cw, topology_opened(candidate, w, Y)), simple = logic_and_left(parts),
          rest = logic_and_right(parts), edges = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem va = logic_and_left(rest), vb = logic_and_left(logic_and_right(rest)),
          notJoined = logic_and_right(logic_and_right(rest));
  Symbol resultBody = get_thm(fol_evaluate(w, fol_body(law.y, true)))->f,
         all = topology_application(resultBody, boolean.And).y, k = fol_witness(all, false);
  ThmBody at =
      topology_application(get_thm(fol_evaluate(k, fol_body(all, false)))->f, boolean.Impl);
  Symbol h = term(boolean.And, g, at.x), p = term(require_graph_apply(topology_state), f, k),
         local = term(boolean.And, h, set_in(p, set_bigunion(v.boundary)));
  Theorem indices = logic_weaken(local, logic_and_right(logic_assume(h))),
          positive = logic_and_left(indices), kn = logic_and_right(indices),
          split = topology_implication(
              "simple-walk-split", term(boolean.Pair, w, k), marked_edge_body(v.edgeEnv),
              bool_implications_conjoin(
                  logic_weaken(local, simple),
                  bool_implications_conjoin(
                      positive, bool_implications_conjoin(kn, logic_weaken(local, edges)))));
  Symbol halves[] = {
      term(require_slice_walk(topology_state), w, term(boolean.Pair, boolean.False, k)),
      term(require_slice_walk(topology_state), w,
           term(boolean.Pair, k, term(require_integer_sub(topology_state), n, k)))};
  Theorem ss = logic_and_left(split);
  rest = logic_and_right(split);
  Theorem ee = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem ends = logic_and_left(rest), shorter = logic_and_right(rest),
          firsts[] = {logic_and_left(ends), logic_and_left(logic_and_right(logic_and_right(ends)))},
          lasts[] = {logic_and_left(logic_and_right(ends)),
                     logic_and_right(logic_and_right(logic_and_right(ends)))};
  Theorem nn = ear_natural(w, ear_valid(w, logic_weaken(local, simple))),
          gridEdges = ear_map_edges(
              w, marked_edge_body(v.edgeEnv),
              term(require_grid_edge(topology_state), context.Bvar0, ctx_lift(v.grid)),
              logic_weaken(local, edges), prune_take_left, NULL),
          endGrid = logic_and_left(fol_rewrite(
              logic_weaken(local, vb),
              topology_opened(require_grid_family_vertex(topology_state), b, v.vertices))),
          allVertices = topology_implication(
              "grid-walk-vertices", w, v.grid,
              bool_implications_conjoin(nn, bool_implications_conjoin(gridEdges, endGrid))),
          bound =
              topology_walk_successor_member(n, k, nn, logic_or_intro(kn, eq_value(k, n), false)),
          vertex = fol_apply_bounded(fol_all_eliminate(allVertices, k), bound, NULL),
          vp = fol_rewrite_reverse(
              bool_implications_conjoin(vertex, logic_and_right(logic_assume(local))),
              topology_opened(require_grid_family_vertex(topology_state), p, v.vertices));
  Symbol joinAP = marked_join(a, p, v.oldEnv), joinPB = marked_join(p, b, v.oldEnv),
         badBoth = term(boolean.And, local, term(boolean.And, joinAP, joinPB));
  Theorem joined = topology_implication("grid-family-joined-transitive",
                                        term(boolean.Pair, a, term(boolean.Pair, p, b)), v.oldEnv,
                                        logic_and_right(logic_assume(badBoth))),
          notBoth = topology_negate_after_contradiction(
              ear_contradiction(joined, logic_weaken(badBoth, notJoined), boolean.False)),
          cases = fol_rewrite(notBoth, bool_not_and(joinAP, joinPB)), answers[2];
  Symbol neg[] = {unary(boolean.Not, joinAP), unary(boolean.Not, joinPB)};
  for (unsigned i = 0; i < 2; ++i) {
    Symbol q = term(boolean.And, local, neg[i]),
           start = unary(require_walk_start(topology_state), halves[i]),
           end = unary(require_walk_end(topology_state), halves[i]), left = i ? p : a,
           right = i ? b : p;
    Theorem fst = logic_weaken(q, firsts[i]), lst = logic_weaken(q, lasts[i]),
            firstVertex =
                marked_vertex_move(logic_weaken(q, i ? vp : va), logic_eq_symmetry(fst), &v),
            lastVertex =
                marked_vertex_move(logic_weaken(q, i ? vb : vp), logic_eq_symmetry(lst), &v),
            pairEq = topology_equal_chain(topology_guarded_argument(boolean.Pair, fst, end, false),
                                          topology_guarded_argument(boolean.Pair, lst, left, true)),
            sep = ear_not_rewrite(
                logic_and_right(logic_assume(q)),
                topology_guarded_argument(require_grid_family_joined(topology_state),
                                          logic_eq_symmetry(pairEq), v.oldEnv, false));
    Theorem proof = marked_candidate_intro(
                halves[i], Y, logic_weaken(q, i ? logic_and_right(ss) : logic_and_left(ss)),
                logic_weaken(q, i ? logic_and_right(ee) : logic_and_left(ee)), firstVertex,
                lastVertex, sep),
            denied = fol_apply_bounded(fol_all_eliminate(logic_weaken(q, minimal), halves[i]),
                                       proof, NULL);
    answers[i] =
        ear_contradiction(logic_weaken(q, i ? logic_and_right(shorter) : logic_and_left(shorter)),
                          denied, boolean.False);
    (void)start;
    (void)right;
  }
  Theorem impossible = logic_or_cases(cases, answers[0], answers[1]),
          absent = topology_negate_after_contradiction(impossible),
          interior = fol_all_intro(all, logic_curry(ear_match(absent, at.y))),
          result = fol_exists_intro(law.y, w, bool_implications_conjoin(cw, interior));
  fol_operators_end(folds, 3);
  ear_end(&s);
  return result;
}
PROFILE_STATIC_PROOF(walk_boundary_vertices, (void), ()) {
  const char *deps[] = {"nat-member", "nat-successor", "ordinal-zero-order",
                        "successor-membership"};
  for (unsigned i = 0; i < 4; ++i)
    require_set_theory_theorem(topology_state, set_theory_challenge(deps[i]));
  EarScopes s;
  ear_scopes(&s);
  ThmBody law = conn_law("walk-boundary-vertices");
  Symbol g = law.x, k = fol_witness(law.y, false), n = topology_walk_count(X), f = X,
         apply = require_graph_apply(topology_state), p = term(apply, f, k),
         a = unary(require_walk_start(topology_state), X),
         b = unary(require_walk_end(topology_state), X), ends = set_upair(a, b);
  Theorem given = logic_assume(g), valid = logic_and_left(given), none = logic_and_right(given),
          nn = ear_natural(X, valid);
  ThmBody at =
      topology_application(get_thm(fol_evaluate(k, fol_body(law.y, false)))->f, boolean.Impl);
  Symbol h = term(boolean.And, g, at.x);
  Theorem ks = logic_and_left(logic_and_right(logic_assume(h))),
          member = logic_and_right(logic_and_right(logic_assume(h))),
          cases = fol_rewrite(
              ks, topology_exact_truth(topology_walk_set_truth("successor-membership", n, k)));
  Symbol left = term(boolean.And, h, set_in(k, n)), right = term(boolean.And, h, eq_value(k, n));
  Theorem nk = topology_walk_set_apply(
              "nat-member", n, k,
              bool_implications_conjoin(logic_weaken(left, nn),
                                        logic_and_right(logic_assume(left)))),
          zeroOrder = topology_walk_set_apply("ordinal-zero-order", k, k, ear_ordinal(k, nk)),
          order = ear_rewrite(
              logic_from_truth(left, proof_symm(bool_or_complement(eq_value(k, boolean.False)))),
              topology_guarded_argument(boolean.Or, logic_eq_symmetry(zeroOrder),
                                        eq_value(k, boolean.False), true));
  ThmBody alt = topology_application(get_thm(order)->y, boolean.Or);
  Symbol zero = term(boolean.And, left, alt.x), pos = term(boolean.And, left, alt.y);
  Theorem equal = logic_and_right(logic_assume(zero)),
          value = topology_equal_chain(
              topology_guarded_argument(apply, equal, f, true),
              topology_exact_under(
                  zero, proof_symm(topology_opened(require_walk_start(topology_state), X, X)))),
          zeroResult = fol_rewrite_reverse(logic_or_intro(value, eq_value(p, b), false),
                                           set_upair_membership(p, a, b)),
          denied = fol_apply_bounded(
              fol_all_eliminate(logic_weaken(pos, none), k),
              bool_implications_conjoin(logic_and_right(logic_assume(pos)),
                                        logic_weaken(pos, logic_and_right(logic_assume(left)))),
              NULL),
          positiveResult = ear_contradiction(logic_weaken(pos, member), denied, set_in(p, ends)),
          first = logic_or_cases(order, zeroResult, positiveResult);
  Theorem last = topology_equal_chain(
      topology_exact_under(right, topology_opened(require_walk_end(topology_state), X, X)),
      topology_guarded_argument(apply, topology_walk_fixed_natural(n, logic_weaken(right, nn)), f,
                                true));
  value = topology_equal_chain(
      topology_guarded_argument(apply, logic_and_right(logic_assume(right)), f, true),
      logic_eq_symmetry(last));
  Theorem second = fol_rewrite_reverse(logic_or_intro(value, eq_value(p, a), true),
                                       set_upair_membership(p, a, b)),
          result = fol_all_intro(
              law.y, logic_curry(ear_match(logic_or_cases(cases, first, second), at.y)));
  ear_end(&s);
  return result;
}
PROFILE_STATIC_PROOF(grid_family_edge_joined, (void), ()) {
  const char *deps[] = {"grid-edge-aligned", "grid-edge-vertices", "edge-walk-valid",
                        "edge-walk-endpoints", "one-edge-grid-walk"};
  for (unsigned i = 0; i < 5; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  EarScopes s;
  ear_scopes(&s);
  FolFold fold;
  fol_fold_begin(&fold, require_grid_family_joined(topology_state));
  ThmBody law = conn_law("grid-family-edge-joined");
  Symbol g = law.x, a = boolean.P0, b = boolean.P1, grid = unary(boolean.P1, Y),
         w = term(require_edge_walk(topology_state), a, b);
  Theorem given = logic_assume(g), edge = logic_and_left(given),
          vertices = topology_implication("grid-edge-vertices", X, grid, edge),
          aligned = topology_implication("grid-edge-aligned", X, grid, edge),
          valid = topology_implication("edge-walk-valid", a, b, aligned),
          ends = logic_from_truth(g, topology_truth("edge-walk-endpoints", a, b));
  Theorem av = logic_and_left(vertices), bv = logic_and_right(vertices),
          ac = logic_and_left(
              fol_rewrite(av, topology_opened(require_grid_vertex(topology_state), a, grid))),
          bc = logic_and_left(
              fol_rewrite(bv, topology_opened(require_grid_vertex(topology_state), b, grid)));
  ends =
      bool_implications_conjoin(topology_equal_chain(logic_and_left(ends), complex_fixed(a, ac)),
                                topology_equal_chain(logic_and_right(ends), complex_fixed(b, bc)));
  Theorem count = topology_edge_walk_count(a,b);
  Theorem one = topology_exact_under(g, count),
          pairEnds = topology_equal_chain(
              topology_guarded_argument(boolean.Pair, logic_and_left(ends),
                                        unary(require_walk_end(topology_state), w), false),
              topology_guarded_argument(boolean.Pair, logic_and_right(ends), a, true)),
          gridAtEnds =
              ear_rewrite(ear_edge_pair(X, grid, edge),
                          topology_guarded_argument(require_grid_edge(topology_state),
                                                    logic_eq_symmetry(pairEnds), grid, false)),
          shape = topology_implication(
              "one-edge-grid-walk", w, grid,
              bool_implications_conjoin(valid, bool_implications_conjoin(one, gridAtEnds)));
  Theorem pair = topology_equal_chain(
              topology_guarded_argument(boolean.Pair, logic_and_left(ends),
                                        unary(require_walk_end(topology_state), w), false),
              topology_guarded_argument(boolean.Pair, logic_and_right(ends), a, true)),
          property = ear_rewrite(
              bool_implications_conjoin(ear_edge_pair(X, grid, edge), logic_and_right(given)),
              fol_predicate_congruence(logic_eq_symmetry(pair), marked_edge_body(Y))),
          all = ear_one_edges(w, marked_edge_body(Y), valid, one, property),
          result = marked_join_intro(a, b, Y, w, logic_and_left(shape), ends, all);
  fol_fold_end(&fold);
  ear_end(&s);
  return result;
}
typedef struct {
  MarkedEnv env;
  Symbol w, n, f, a, b, support, ends;
  Theorem simple, valid, natural, edges, va, vb, separate, contacts, overlap, family;
} MarkedPath;
static Theorem marked_contact_at(MarkedPath *p, Symbol k, Theorem bound, Theorem on) {
  Symbol g = get_thm(on)->x;
  return fol_apply_bounded(fol_all_eliminate(logic_weaken(g, p->contacts), k),
                           bool_implications_conjoin(bound, on), NULL);
}
static Theorem marked_closed_bound(MarkedPath *p, Symbol k, Theorem member, bool next) {
  Symbol g = get_thm(member)->x;
  Theorem b =
      next ? topology_walk_next_member(p->n, k, logic_weaken(g, p->natural), member)
           : topology_walk_successor_member(p->n, k, logic_weaken(g, p->natural),
                                            logic_or_intro(member, eq_value(k, p->n), false));
  Symbol index = next ? unary(require_natural_successor(topology_state), k) : k;
  return ear_rewrite(b, topology_guarded_argument(
                            sets.In,
                            topology_walk_next_as_successor(p->n, logic_weaken(g, p->natural)),
                            index, true));
}
/* A boundary edge encountered by this path is retained. If both its endpoints
 * were path endpoints, that very edge would join the separated components. */
static Theorem marked_no_old_edge(MarkedPath *p, Symbol i, Theorem bound, Theorem edge,
                                  Theorem inAvailable) {
  Symbol g = get_thm(bound)->x, j = unary(require_natural_successor(topology_state), i),
         apply = require_graph_apply(topology_state), a = term(apply, p->f, i),
         b = term(apply, p->f, j), segment = term(require_axis_trace(topology_state), a, b),
         test = set_in(segment, p->env.boundary), h = term(boolean.And, g, test),
         pair = term(boolean.Pair, a, b);
  Theorem inOld = logic_and_right(logic_assume(h)),
          endpoints =
              topology_implication("grid-edge-endpoints", pair, p->env.grid, logic_weaken(h, edge)),
          on[] = {ear_into_support(a, segment, p->env.boundary, logic_and_left(endpoints), inOld),
                  ear_into_support(b, segment, p->env.boundary, logic_and_right(endpoints), inOld)},
          bounds[] = {marked_closed_bound(p, i, logic_weaken(h, bound), false),
                      marked_closed_bound(p, i, logic_weaken(h, bound), true)};
  Theorem choices[] = {fol_rewrite(marked_contact_at(p, i, bounds[0], on[0]),
                                   set_upair_membership(a, p->a, p->b)),
                       fol_rewrite(marked_contact_at(p, j, bounds[1], on[1]),
                                   set_upair_membership(b, p->a, p->b))},
          both = fol_rewrite_reverse(
              bool_implications_conjoin(logic_weaken(h, inAvailable), inOld),
              set_intersection_membership(segment, p->env.available, p->env.boundary)),
          retained =
              topology_subset_member(segment, set_intersect2(p->env.available, p->env.boundary),
                                     p->env.retained, logic_weaken(h, p->overlap), both),
          join = topology_implication("grid-family-edge-joined", pair, p->env.oldEnv,
                                      bool_implications_conjoin(logic_weaken(h, edge), retained)),
          distinct =
              topology_implication("grid-edge-distinct", pair, p->env.grid, logic_weaken(h, edge));
  Theorem branches[2];
  Symbol ends[] = {p->a, p->b};
  for (unsigned x = 0; x < 2; ++x) {
    Symbol outer = term(boolean.And, h, eq_value(a, ends[x]));
    Theorem inner[2];
    for (unsigned y = 0; y < 2; ++y) {
      Symbol local = term(boolean.And, outer, eq_value(b, ends[y]));
      Theorem ea = logic_weaken(local, logic_and_right(logic_assume(outer))),
              eb = logic_and_right(logic_assume(local));
      if (x == y) {
        Theorem same = topology_equal_chain(ea, logic_eq_symmetry(eb));
        inner[y] = ear_contradiction(same, logic_weaken(local, distinct), boolean.False);
      } else {
        Theorem pairEq = topology_equal_chain(
                    topology_guarded_argument(boolean.Pair, ea, b, false),
                    topology_guarded_argument(boolean.Pair, eb, ends[x], true)),
                joined = ear_rewrite(
                    logic_weaken(local, join),
                    topology_guarded_argument(require_grid_family_joined(topology_state), pairEq,
                                              p->env.oldEnv, false));
        if (x)
          joined = topology_implication("grid-family-joined-symmetric",
                                        term(boolean.Pair, p->b, p->a), p->env.oldEnv, joined);
        inner[y] = ear_contradiction(joined, logic_weaken(local, p->separate), boolean.False);
      }
    }
    branches[x] = logic_or_cases(logic_weaken(outer, choices[1]), inner[0], inner[1]);
  }
  return topology_negate_after_contradiction(logic_or_cases(choices[0], branches[0], branches[1]));
}
static Theorem marked_external_edges(MarkedPath *p, EarEnv *env) {
  Symbol g = get_thm(p->simple)->x, body = ear_external_body(env);
  Theorem def = topology_opened(require_walk_edges(topology_state), p->w, body);
  Symbol all = get_thm(def)->f, i = fol_witness(all, false);
  ThmBody at =
      topology_application(get_thm(fol_evaluate(i, fol_body(all, false)))->f, boolean.Impl);
  Symbol h = term(boolean.And, g, at.x);
  Theorem bound = logic_and_right(logic_assume(h)),
          old = ear_at(p->w, marked_edge_body(p->env.edgeEnv), logic_weaken(h, p->edges), i, bound),
          edge = logic_and_left(old), member = logic_and_right(old),
          notOld = marked_no_old_edge(p, i, bound, edge, member),
          out = bool_implications_conjoin(edge, bool_implications_conjoin(member, notOld));
  return fol_rewrite_reverse(fol_all_intro(all, logic_curry(ear_match(out, at.y))), def);
}
static Theorem marked_trace_contact(MarkedPath *p, EarEnv *env, Theorem external) {
  Symbol g = get_thm(p->simple)->x, trace = unary(require_walk_trace(topology_state), p->w),
         inter = set_intersect2(trace, p->support), z = set_subset_witness(inter, p->ends),
         h = term(boolean.And, g, set_in(z, inter));
  Theorem both = fol_rewrite(logic_and_right(logic_assume(h)),
                             set_intersection_membership(z, trace, p->support)),
          def = topology_opened(require_walk_trace(topology_state), p->w, p->w);
  ThmBody parts = topology_application(get_thm(def)->f, sets.Union2),
          iu = topology_application(parts.y, sets.Iunion);
  Theorem cases = fol_rewrite(logic_and_left(both),
                              topology_chain(proof_congruence(sets.In, proof_refl(z), def),
                                             set_union2_membership(z, parts.x, parts.y)));
  Symbol first = term(boolean.And, h, set_in(z, parts.x));
  Theorem eq = fol_rewrite(logic_and_right(logic_assume(first)), set_singleton_membership(z, p->a)),
          firstResult = fol_rewrite_reverse(logic_or_intro(eq, eq_value(z, p->b), false),
                                            set_upair_membership(z, p->a, p->b));
  Symbol last = term(boolean.And, h, set_in(z, parts.y));
  Theorem ex =
      fol_rewrite(logic_and_right(logic_assume(last)), set_iunion_membership(z, iu.x, iu.y));
  Symbol i = fol_witness(get_thm(ex)->y, true),
         j = unary(require_natural_successor(topology_state), i),
         apply = require_graph_apply(topology_state), a = term(apply, p->f, i),
         b = term(apply, p->f, j), segment = term(require_axis_trace(topology_state), a, b);
  Theorem chosen = fol_exists_eliminate(ex),
          bound = ear_rewrite(logic_and_left(chosen),
                              topology_guarded_argument(
                                  sets.In,
                                  topology_walk_fixed_natural(p->n, logic_weaken(last, p->natural)),
                                  i, true)),
          facts = ear_at(p->w, ear_external_body(env), logic_weaken(last, external), i, bound),
          contact = topology_implication(
              "grid-edge-external-contact", term(boolean.Pair, a, b),
              term(boolean.Pair, p->env.boundary, p->env.grid),
              bool_implications_conjoin(
                  logic_and_left(facts),
                  bool_implications_conjoin(logic_weaken(last, p->family),
                                            logic_and_right(logic_and_right(facts))))),
          on = fol_rewrite_reverse(
              bool_implications_conjoin(ear_match(logic_and_right(chosen), set_in(z, segment)),
                                        logic_weaken(last, logic_and_right(both))),
              set_intersection_membership(z, segment, p->support)),
          endpoint = fol_rewrite(topology_subset_member(z, set_intersect2(segment, p->support),
                                                        set_upair(a, b), contact, on),
                                 set_upair_membership(z, a, b)),
          answer[2];
  Symbol values[] = {a, b}, ids[] = {i, j};
  for (unsigned k = 0; k < 2; ++k) {
    Symbol local = term(boolean.And, last, eq_value(z, values[k]));
    Theorem same = logic_and_right(logic_assume(local)),
            onOld = ear_member_move(logic_weaken(local, logic_and_right(both)), same, p->support),
            ib = marked_closed_bound(p, i, logic_weaken(local, bound), k != 0),
            atEnd = marked_contact_at(p, ids[k], ib, onOld);
    answer[k] = ear_member_move(atEnd, logic_eq_symmetry(same), p->ends);
  }
  Theorem forward = set_subset_intro(
              inter, p->ends,
              logic_curry(logic_or_cases(cases, firstResult,
                                         logic_or_cases(endpoint, answer[0], answer[1])))),
          startOn = logic_and_right(
              fol_rewrite(p->va, topology_opened(require_grid_family_vertex(topology_state), p->a,
                                                 p->env.vertices))),
          endOn = logic_and_right(
              fol_rewrite(p->vb, topology_opened(require_grid_family_vertex(topology_state), p->b,
                                                 p->env.vertices))),
          back = ear_endpoint_set_back(p->w, p->support, p->valid, startOn, endOn);
  return fol_rewrite(bool_implications_conjoin(forward, back), set_extensionality(inter, p->ends));
}
PROFILE_STATIC_PROOF(grid_component_crosscut, (void), ()) {
  const char *deps[] = {"grid-component-shortest-bridge",
                        "walk-boundary-vertices",
                        "grid-family-edge-joined",
                        "grid-family-joined-reflexive",
                        "grid-family-joined-symmetric",
                        "grid-edge-endpoints",
                        "grid-edge-distinct",
                        "grid-edge-external-contact",
                        "walk-start-in-trace",
                        "walk-end-in-trace"};
  for (unsigned i = 0; i < 10; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  EarScopes s;
  ear_scopes(&s);
  FolFold folds[2];
  FolOperator ops[] = {{require_grid_component_bridge(topology_state), 0, 2},
                       {require_grid_family_joined(topology_state), 0, 2}};
  fol_operators_begin(folds, 2, ops);
  ThmBody law = conn_law("grid-component-crosscut");
  Symbol g = law.x;
  Theorem given = logic_assume(g),
          ex = topology_implication("grid-component-shortest-bridge", X, Y, logic_and_left(given)),
          chosen = fol_exists_eliminate(ex), cw = logic_and_left(chosen);
  MarkedPath p = {0};
  p.env = marked_env(Y);
  p.w = fol_witness(get_thm(ex)->y, true);
  p.n = topology_walk_count( p.w);
  p.f = ( p.w);
  p.a = unary(require_walk_start(topology_state), p.w);
  p.b = unary(require_walk_end(topology_state), p.w);
  p.support = set_bigunion(p.env.boundary);
  p.ends = set_upair(p.a, p.b);
  p.family = logic_and_left(logic_and_right(given));
  p.overlap = logic_and_right(logic_and_right(given));
  Theorem details = fol_rewrite(
              cw, topology_opened(require_grid_component_bridge(topology_state), p.w, Y)),
          rest = logic_and_right(details);
  p.simple = logic_and_left(details);
  p.valid = ear_valid(p.w, p.simple);
  p.natural = ear_natural(p.w, p.valid);
  p.edges = logic_and_left(rest);
  rest = logic_and_right(rest);
  p.va = logic_and_left(rest);
  p.vb = logic_and_left(logic_and_right(rest));
  p.separate = logic_and_right(logic_and_right(rest));
  p.contacts = topology_implication("walk-boundary-vertices", p.w, p.support,
                                    bool_implications_conjoin(p.valid, logic_and_right(chosen)));
  EarEnv env = {.E = p.env.available, .H = p.env.boundary, .grid = p.env.grid, .family = p.family};
  Theorem external = marked_external_edges(&p, &env),
          contact = marked_trace_contact(&p, &env, external);
  Symbol h = term(boolean.And, g, eq_value(p.a, p.b));
  Theorem grid = logic_and_left(fol_rewrite(
              logic_weaken(h, p.va),
              topology_opened(require_grid_family_vertex(topology_state), p.a, p.env.vertices))),
          typed = logic_and_left(fol_rewrite(
              grid, topology_opened(require_grid_vertex(topology_state), p.a, p.env.grid))),
          self = topology_implication("grid-family-joined-reflexive", p.a, p.env.oldEnv, typed),
          same =
              topology_guarded_argument(boolean.Pair, logic_and_right(logic_assume(h)), p.a, true),
          joined = ear_rewrite(self,
                               topology_guarded_argument(require_grid_family_joined(topology_state),
                                                         same, p.env.oldEnv, false)),
          different = topology_negate_after_contradiction(
              ear_contradiction(joined, logic_weaken(h, p.separate), boolean.False));
  Symbol es = unary(require_walk_edge_set(topology_state), p.w),
         z = set_subset_witness(es, p.env.available);
  h = term(boolean.And, g, set_in(z, es));
  Theorem facts = bool_implications_conjoin(p.simple, external),
          property = ear_edge_image_at(p.w, &env, facts, z, logic_and_right(logic_assume(h))),
          sub = set_subset_intro(es, p.env.available, logic_curry(logic_and_left(property))),
          dd = set_disjoint_definition(es, p.env.boundary);
  Symbol all = get_thm(dd)->f, k = fol_witness(all, false);
  ThmBody at =
      topology_application(get_thm(fol_evaluate(k, fol_body(all, false)))->f, boolean.Impl);
  h = term(boolean.And, g, at.x);
  Theorem absent = logic_and_right(
              ear_edge_image_at(p.w, &env, facts, k, logic_and_right(logic_assume(h)))),
          disjoint =
              fol_rewrite_reverse(fol_all_intro(all, logic_curry(ear_match(absent, at.y))), dd),
          result = fol_exists_intro(
              law.y, p.w,
              bool_implications_conjoin(
                  cw, bool_implications_conjoin(
                          different, bool_implications_conjoin(
                                         contact, bool_implications_conjoin(sub, disjoint)))));
  fol_operators_end(folds, 2);
  ear_end(&s);
  return result;
}
/* Index-to-image introduction is shared by all uses of family edge predicates. */
static Theorem marked_index_edge_member(Symbol w, Symbol i, Theorem natural, Theorem bound) {
  Symbol g = get_thm(bound)->x, f = w,
         apply = require_graph_apply(topology_state),
         segment = term(require_axis_trace(topology_state), term(apply, f, i),
                        term(apply, f, unary(require_natural_successor(topology_state), i)));
  Theorem def = topology_opened(require_walk_edge_set(topology_state), w, w);
  ThmBody im = topology_application(get_thm(def)->f, sets.Image);
  Theorem law = topology_chain(proof_congruence(sets.In, proof_refl(segment), def),
                               set_image_membership(segment, im.x, im.y)),
          ib = ear_rewrite(bound, topology_guarded_argument(
                                      sets.In,
                                      logic_eq_symmetry(topology_walk_fixed_natural(
                                          topology_walk_count(w),
                                          ear_match(natural, unary(require_natural(topology_state),
                                                                   topology_walk_count(w))))),
                                      i, true)),
          ex = fol_exists_intro(get_thm(law)->f, i,
                                bool_implications_conjoin(ib, same_under(g, segment)));
  return fol_rewrite_reverse(ex, law);
}
PROFILE_STATIC_PROOF(grid_walk_family_edges, (void), ()) {
  EarScopes s;
  ear_scopes(&s);
  ThmBody law = conn_law("grid-walk-family-edges");
  Symbol g = law.x;
  Theorem given = logic_assume(g), nn = logic_and_left(given), rest = logic_and_right(given),
          edges = logic_and_left(rest), sub = logic_and_right(rest);
  Symbol body = marked_edge_body(Y), old = term(require_grid_edge(topology_state), context.Bvar0,
                                                ctx_lift(unary(boolean.P1, Y)));
  Theorem def = topology_opened(require_walk_edges(topology_state), X, body);
  Symbol all = get_thm(def)->f, k = fol_witness(all, false);
  ThmBody at =
      topology_application(get_thm(fol_evaluate(k, fol_body(all, false)))->f, boolean.Impl);
  Symbol h = term(boolean.And, g, at.x);
  Theorem bound = logic_and_right(logic_assume(h)),
          inside = marked_index_edge_member(X, k, logic_weaken(h, nn), bound);
  ThmBody member = topology_application(get_thm(inside)->y, sets.In);
  Theorem target = topology_subset_member(member.x, unary(require_walk_edge_set(topology_state), X),
                                          unary(boolean.P0, Y), logic_weaken(h, sub), inside),
          edge = ear_at(X, old, logic_weaken(h, edges), k, bound),
          result = fol_rewrite_reverse(
              fol_all_intro(all,
                            logic_curry(ear_match(bool_implications_conjoin(edge, target), at.y))),
              def);
  ear_end(&s);
  return result;
}
