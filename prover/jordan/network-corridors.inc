#include "definitions/jordan/corridors.h"

/* A finite literal family is checked through its balanced union tree. Its
 * host-side indices only select proved membership/equality facts. */
typedef struct {
  Symbol set;
  Theorem finite, all;
} EmbeddingLiteral;
static EmbeddingLiteral em_literal(Symbol g, Symbol *pairs, Theorem *facts,
                                   unsigned n, Symbol predicate) {
  EmbeddingLiteral result;
  if (n == 1) {
    result.set = set_singleton(pairs[0]);
    result.finite = logic_from_truth(
        g, topology_cardinal_truth("finite-singleton", pairs[0], pairs[0]));
    Theorem law = set_all_singleton(pairs[0], predicate);
    Theorem at =
        fol_rewrite_reverse(facts[0], fol_evaluate(pairs[0], predicate));
    result.all =
        bool_implication_transitive(topology_matched(at, get_thm(law)->x), law);
  } else {
    EmbeddingLiteral a = em_literal(g, pairs, facts, n / 2, predicate),
                     b = em_literal(g, pairs + n / 2, facts + n / 2, n - n / 2,
                                    predicate);
    result.set = set_union2(a.set, b.set);
    result.finite = fol_apply_bounded(
        logic_from_truth(g,
                         topology_cardinal_truth("finite-union", a.set, b.set)),
        bool_implications_conjoin(a.finite, b.finite), NULL);
    result.all =
        bool_implication_transitive(bool_implications_conjoin(a.all, b.all),
                                    set_all_union(a.set, b.set, predicate));
  }
  return result;
}
static Theorem cr_absent_singleton_schema(Symbol a, Symbol p, Symbol unused) {
  (void)unused;
  Symbol g = unary(boolean.Not, set_in(p, a)), s = set_singleton(p);
  Theorem def = set_disjoint_definition(s, a);
  Symbol all = get_thm(def)->f, z = fol_witness(all, false),
         h = term(boolean.And, g, set_in(z, s));
  Theorem same = fol_rewrite(logic_and_right(logic_assume(h)),
                             set_singleton_membership(z, p)),
          no = fol_eq_rewrite_bounded(
              logic_weaken(h, logic_assume(g)),
              fol_predicate_congruence(
                  logic_eq_symmetry(same),
                  unary(boolean.Not, set_in(context.Bvar0, ctx_lift(a)))),
              NULL);
  Theorem result =
      fol_rewrite_reverse(fol_all_intro(all, logic_curry(no)), def);
  return fol_rewrite(result, set_disjoint_symmetric(s, a));
}
static Theorem cr_absent_singleton(Symbol a, Symbol p, Theorem absent) {
  static const ProofRecipe r = {
      .library = true,
      .name = "excluded point gives disjoint singleton.v1",
      .arity = 2,
      .derive = cr_absent_singleton_schema};
  return bool_implication_transitive(absent, proof_recipe_apply(&r, a, p, p));
}
static Theorem cr_pair(Symbol a, Symbol b, Theorem ac, Theorem bc,
                       Theorem apart) {
  return fol_rewrite_reverse(
      bool_implications_conjoin(ac, bool_implications_conjoin(bc, apart)),
      topology_opened(require_compact_disjoint_pair(topology_state),
                      term(boolean.Pair, a, b), term(boolean.Pair, a, b)));
}
static Theorem cr_pair_result(Symbol g, EmbeddingLiteral family, Symbol pair,
                              Symbol r, Theorem all) {
  Theorem in = logic_from_truth(
      g, proof_equation(proof_symm(set_singleton_contains(pair))));
  in = cc_union_member(pair, family.set, set_singleton(pair), in);
  Theorem p = fol_apply_bounded(fol_all_eliminate(all, pair), in, NULL);
  return fol_rewrite(
      p,
      topology_opened(require_metric_corridor_pair(topology_state), pair, r));
}
static Theorem cr_family(Symbol g, JordanNetworkTerms *v, Embedding *embedding,
                         Symbol data, Symbol r, Theorem *midValues,
                         Theorem *values) {
  Symbol named = term(require_k33_corridor_family(topology_state), X, data),
         fn = require_function(topology_state),
         dom = require_function_domain(topology_state),
         at = require_graph_apply(topology_state);
  Theorem def =
      topology_opened(require_k33_corridor_family(topology_state), X, data);
  ThmBody graph = topology_application(get_thm(def)->f,
                                       require_function_graph(topology_state));
  Symbol raw = term(require_function_graph(topology_state), graph.x, graph.y);
  Theorem function =
      fol_rewrite(fol_rewrite_reverse(
                      logic_from_truth(g, fun_graph_function(topology_state,
                                                             graph.x, graph.y)),
                      topology_opened(fn, raw, raw)),
                  proof_diagonal_congruence(fn, proof_symm(def)));
  Theorem domain = fol_rewrite(
      logic_from_truth(g, fun_graph_domain(topology_state, graph.x, graph.y)),
      proof_congruence(
          equality_axioms.Eq,
          topology_chain(proof_symm(topology_opened(dom, raw, raw)),
                         proof_diagonal_congruence(dom, proof_symm(def))),
          proof_refl(graph.x)));
  Symbol three = unary(require_successor(topology_state), sets.Two);
  for (unsigned e = 0; e < 9; ++e) {
    Symbol ix = v->index[e];
    Theorem in = fol_rewrite_reverse(
        bool_implications_conjoin(
            logic_from_truth(g, proof_equation(eq_reflexive(ix))),
            bool_implications_conjoin(embedding->bounds[e / 3],
                                      embedding->bounds[e % 3])),
        set_product_membership(ix, three, three));
    Theorem value = topology_finite_label_value(graph.x, graph.y, ix, in);
    value = topology_equal_chain(
        value, topology_guarded_argument(require_metric_tube(topology_state),
                                         midValues[e], r, false));
    values[e] = fol_rewrite(
        value,
        proof_congruence(equality_axioms.Eq,
                         proof_congruence(at, proof_symm(def), proof_refl(ix)),
                         proof_refl(term(require_metric_tube(topology_state),
                                         v->middle[e], r))));
  }
  (void)named;
  return bool_implications_conjoin(function, domain);
}
static Theorem k33_disjoint_corridors(void) {
  const char *deps[] = {"k33-straight-ended-network",
                        "finite-compact-corridors", "axis-trace-compact",
                        "compact-singleton", "edge-walk-trace"};
  for (unsigned i = 0; i < 5; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  require_cardinal_theorem(topology_state,
                           cardinal_challenge("finite-singleton"));
  require_cardinal_theorem(topology_state, cardinal_challenge("finite-union"));
  (void)fun_graph_value(topology_state, X, Y, X);
  (void)cr_absent_singleton(X, Y,
                            logic_assume(unary(boolean.Not, set_in(Y, X))));
  CollarScopes scopes;
  FolFold extra[14], folds[5];
  nw_begin(&scopes, extra);
  FolOperator ops[] = {{require_k33_corridors(topology_state), 0, 2},
                       {require_k33_corridor_family(topology_state), 0, 2},
                       {require_metric_tube(topology_state), 0, 2},
                       {require_compact_disjoint_pair(topology_state), 0, 1},
                       {require_metric_corridor_pair(topology_state), 0, 2}};
  fol_operators_begin(folds, 5, ops);
  ThmBody law = cc_law("k33-disjoint-corridors");
  Symbol g = law.x;
  Embedding em;
  em_prepare(&em, g, false);
  Theorem ex =
      topology_implication("k33-straight-ended-network", X, Y, logic_assume(g));
  Symbol w = fol_witness(get_thm(ex)->y, true), env = term(boolean.Pair, Y, w);
  Theorem network = fol_exists_eliminate(ex),
          parts = fol_rewrite(
              network,
              topology_opened(require_k33_straight_network(topology_state), X,
                              env));
  JordanNetworkTerms v;
  jordan_network_terms(topology_state, X, Y, unary(boolean.P0, w),
                       unary(boolean.P1, w), &v);
  Theorem mids[9], spokes[18], points[6], midValues[9], midFacts[9];
  for (unsigned e = 0; e < 9; ++e) {
    midFacts[e] = cc_conjunct(parts, 2 + e, 434);
    midValues[e] = logic_and_left(midFacts[e]);
    mids[e] = logic_and_left(logic_and_left(logic_and_right(midFacts[e])));
  }
  proof_profile_enter("corridor compact obstacles");
  Theorem assignment = fol_rewrite(
      cc_conjunct(parts, 0, 434),
      topology_opened(require_k33_fan_assignment(topology_state), X, env));
  for (unsigned a = 0; a < 6; ++a) {
    Theorem fan = logic_and_left(cc_conjunct(assignment, a + 1, 7)),
            arms = logic_and_left(fol_rewrite(
                fan, topology_opened(require_square_fan(topology_state),
                                     v.geometry[a], v.fan[a])));
    points[a] = fol_eq_rewrite_bounded(
        logic_from_truth(
            g, topology_truth("compact-singleton", v.point[a], v.point[a])),
        fol_predicate_congruence(cc_complex_fixed(v.point[a], em.typed[a]),
                                 unary(require_plane_compact(topology_state),
                                       unary(sets.Singleton, context.Bvar0))),
        NULL);
    for (unsigned j = 0; j < 3; ++j) {
      unsigned e = a < 3 ? 3 * a + j : 3 * j + a - 3, k = 2 * e + (a >= 3);
      Theorem arm = cc_conjunct(arms, j, 3),
              axes = logic_and_left(logic_and_right(fol_rewrite(
                  arm, topology_opened(require_square_fan_arm(topology_state),
                                       v.geometry[a], v.arm[k]))));
      Theorem eq = topology_implication("edge-walk-trace", v.point[a],
                                        v.port[k], logic_and_left(axes));
      spokes[k] = fol_eq_rewrite_bounded(
          logic_from_truth(
              g, topology_truth("axis-trace-compact", v.point[a], v.port[k])),
          fol_predicate_congruence(
              logic_eq_symmetry(eq),
              unary(require_plane_compact(topology_state), context.Bvar0)),
          NULL);
    }
  }
  proof_profile_leave();
  Symbol pairs[234];
  Theorem pairFacts[234];
  unsigned n = 0;
  proof_profile_enter("corridor finite constraints");
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned d = e + 1; d < 9; ++d) {
      pairs[n] = term(boolean.Pair, v.middle[e], v.middle[d]);
      pairFacts[n] = cr_pair(v.middle[e], v.middle[d], mids[e], mids[d],
                             cc_conjunct(parts, 29 + n, 434));
      ++n;
    }
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned a = 0; a < 6; ++a) {
      Symbol single = set_singleton(v.point[a]);
      pairs[n] = term(boolean.Pair, v.middle[e], single);
      pairFacts[n] =
          cr_pair(v.middle[e], single, mids[e], points[a],
                  cr_absent_singleton(v.middle[e], v.point[a],
                                      cc_conjunct(parts, 65 + 6 * e + a, 434)));
      ++n;
    }
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned k = 0; k < 18; ++k)
      if (k / 2 != e) {
        pairs[n] = term(boolean.Pair, v.middle[e], v.spoke_trace[k]);
        pairFacts[n] =
            cr_pair(v.middle[e], v.spoke_trace[k], mids[e], spokes[k],
                    cc_conjunct(parts, 119 + 18 * e + k, 434));
        ++n;
      }
  theory_require(n == 234, "corridor constraint count");
  EmbeddingLiteral family = em_literal(
      g, pairs, pairFacts, n,
      unary(require_compact_disjoint_pair(topology_state), context.Bvar0));
  proof_profile_leave();
  ex = topology_implication(
      "finite-compact-corridors", family.set, family.set,
      bool_implications_conjoin(family.finite, family.all));
  Symbol r = fol_witness(get_thm(ex)->y, true),
         data = term(boolean.Pair, env, r),
         tube = require_metric_tube(topology_state);
  Theorem chosen = fol_exists_eliminate(ex), positive = logic_and_left(chosen),
          all = logic_and_right(chosen), pairResults[234], props[9] = {0},
          out[250];
  unsigned count = 0;
  proof_profile_enter("corridor simultaneous exclusions");
  for (unsigned i = 0; i < 234; ++i)
    pairResults[i] = cr_pair_result(g, family, pairs[i], r, all);
  n = 0;
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned d = e + 1; d < 9; ++d) {
      if (!props[e])
        props[e] = logic_and_left(pairResults[n]);
      if (!props[d])
        props[d] = logic_and_left(logic_and_right(pairResults[n]));
      ++n;
    }
  out[count++] = network;
  out[count++] = positive;
  Theorem values[9];
  out[count++] = cr_family(g, &v, &em, data, r, midValues, values);
  for (unsigned e = 0; e < 9; ++e) {
    Symbol u = term(tube, v.middle[e], r);
    Theorem endpoints = logic_and_right(logic_and_right(midFacts[e])), hit[2];
    for (unsigned side = 0; side < 2; ++side)
      hit[side] = topology_subset_member(
          v.port[2 * e + side], v.middle[e], u, logic_and_right(props[e]),
          side ? logic_and_right(endpoints) : logic_and_left(endpoints));
    out[count++] = bool_implications_conjoin(
        values[e], bool_implications_conjoin(
                       logic_and_left(props[e]),
                       bool_implications_conjoin(
                           logic_and_right(props[e]),
                           bool_implications_conjoin(hit[0], hit[1]))));
  }
  for (unsigned i = 0; i < 36; ++i)
    out[count++] = logic_and_right(logic_and_right(pairResults[i]));
  n = 36;
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned a = 0; a < 6; ++a) {
      Symbol u = term(tube, v.middle[e], r), s = set_singleton(v.point[a]),
             us = term(tube, s, r);
      Theorem p = pairResults[n++], apart = logic_and_right(logic_and_right(p)),
              sub = logic_and_right(logic_and_left(logic_and_right(p))),
              hit = topology_subset_member(
                  v.point[a], s, us, sub,
                  logic_from_truth(
                      g, proof_equation(
                             proof_symm(set_singleton_contains(v.point[a])))));
      out[count++] = set_disjoint_member(
          us, u, v.point[a], fol_rewrite(apart, set_disjoint_symmetric(u, us)),
          hit);
    }
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned k = 0; k < 18; ++k)
      if (k / 2 != e) {
        Theorem p = pairResults[n++],
                apart = logic_and_right(logic_and_right(p)),
                sub = logic_and_right(logic_and_left(logic_and_right(p)));
        out[count++] = bool_implication_transitive(
            bool_implications_conjoin(apart, sub),
            set_disjoint_subset(term(tube, v.middle[e], r),
                                term(tube, v.spoke_trace[k], r),
                                v.spoke_trace[k]));
      }
  theory_require(count == 246, "corridor conclusion count");
  Theorem result = fol_rewrite_reverse(
      cc_combine(out, count),
      topology_opened(require_k33_corridors(topology_state), X, data));
  result = fol_exists_intro(law.y, term(boolean.Pair, w, r), result);
  proof_profile_leave();
  fol_operators_end(folds, 5);
  nw_end(&scopes, extra);
  return result;
}
