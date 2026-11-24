#include "definitions/jordan/trimming.h"
/* From a collar's exclusion of the whole obstacle, expose only the selected
 * leaf. Traversing the balanced union chooses proved inclusions. */
static Theorem et_avoid(Symbol g, Symbol collar, Symbol obstacle, Symbol leaf,
                        Theorem exclusion) {
  Theorem def = set_disjoint_definition(leaf, collar);
  Symbol all = get_thm(def)->f, q = fol_witness(all, false);
  Symbol h = term(boolean.And, g, set_in(q, leaf)),
         bad = term(boolean.And, h, set_in(q, collar));
  Theorem inObstacle =
      cc_union_member(q, obstacle, leaf, logic_extract(bad, set_in(q, leaf)));
  Theorem comp = topology_subset_member(
      q, collar, unary(require_plane_complement(topology_state), obstacle),
      logic_weaken(bad, exclusion), logic_and_right(logic_assume(bad)));
  Theorem absent = logic_and_right(
      fol_rewrite(comp, topology_complement_member(q, obstacle)));
  Theorem no = topology_negate_after_contradiction(
      logic_contradiction(inObstacle, absent, boolean.False));
  return fol_rewrite_reverse(fol_all_intro(all, logic_curry(no)), def);
}
static Theorem et_member_value(Theorem member, Theorem equal, Symbol set) {
  return fol_eq_rewrite_bounded(
      member, topology_guarded_argument(sets.In, equal, set, false), NULL);
}
static Theorem k33_trimmed_middles_exist(void) {
  const char *deps[] = {"k33-vertex-collars", "arc-trimmed-middle",
                        "square-neighborhood", "curve-endpoints",
                        "unit-midpoint"};
  for (unsigned i = 0; i < 5; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  (void)fun_graph_value(topology_state, X, Y, X);
  CollarScopes scope;
  cc_begin(&scope);
  FolFold extra[6];
  FolOperator ops[] = {{require_open_square(topology_state), 0, 2},
                       {require_arc_trim_parameters(topology_state), 0, 2},
                       {require_arc_trimmed_middle(topology_state), 0, 2},
                       {require_arc_trimmed_properties(topology_state), 0, 2},
                       {require_k33_trimmed_family(topology_state), 0, 2},
                       {require_k33_trimmed_middles(topology_state), 0, 2}};
  fol_operators_begin(extra, 6, ops);
  ThmBody law = cc_law("k33-trimmed-middles");
  Symbol g = law.x;
  Embedding v;
  em_prepare(&v, g, false);
  Theorem ex =
      topology_implication("k33-vertex-collars", X, Y, logic_assume(g));
  Symbol radius = fol_witness(get_thm(ex)->y, true);
  Theorem collars = fol_exists_eliminate(ex);
  Symbol env = term(boolean.Pair, Y, radius),
         square = require_closed_square(topology_state),
         open = require_open_square(topology_state),
         imageOp = require_curve_image(topology_state),
         at = require_graph_apply(topology_state),
         on = require_curve_image_on(topology_state),
         interval = require_real_interval(topology_state),
         middle = require_arc_trimmed_middle(topology_state),
         props = require_arc_trimmed_properties(topology_state);
  Theorem cs = fol_rewrite(
              collars, topology_opened(
                           require_k33_vertex_collars(topology_state), X, env)),
          positive = cc_conjunct(cs, 0, 22), boxFacts[6], exclusions[6],
          outside[6][9];
  Symbol boxes[6], opens[6], obstacles[6], leaves[6][14];
  Theorem mid = logic_from_truth(g, topology_truth("unit-midpoint", X, Y));
  Symbol half = topology_application(get_thm(logic_and_left(mid))->y,
                                     require_real(topology_state))
                    .x;
  Symbol obs = require_k33_vertex_obstacles(topology_state), rest = obs;
  Theorem obsDef = topology_opened(obs, X, Y);
  Symbol raw = get_thm(obsDef)->f;
  proof_profile_enter("K33 trimming collar applications");
  for (unsigned i = 0; i < 6; ++i) {
    boxes[i] = term(square, v.point[i], radius);
    opens[i] = term(open, v.point[i], radius);
    boxFacts[i] =
        topology_implication("square-neighborhood", v.point[i], radius,
                             bool_implications_conjoin(v.typed[i], positive));
    Theorem alias =
        i == 5 ? obsDef : proof_diagonal_congruence(boolean.P0, obsDef);
    Symbol body = i == 5 ? raw : unary(boolean.P0, raw),
           named = i == 5 ? rest : unary(boolean.P0, rest);
    if (i != 5) {
      rest = unary(boolean.P1, rest);
      raw = unary(boolean.P1, raw);
      obsDef = proof_diagonal_congruence(boolean.P1, obsDef);
    }
    unsigned n = 0;
    for (unsigned e = 0; e < 9; ++e) {
      EmbeddingPath *p = &v.paths[e];
      leaves[i][n++] =
          i == p->first
              ? term(on, p->w, term(interval, half, boolean.True))
              : (i == p->last
                     ? term(on, p->w, term(interval, boolean.False, half))
                     : p->trace);
    }
    for (unsigned j = 0; j < 6; ++j)
      if (i != j)
        leaves[i][n++] = set_singleton(v.point[j]);
    obstacles[i] = cc_union_nodes(leaves[i], n);
    alias = topology_chain(alias, fol_equal(body, obstacles[i]));
    Theorem sub = cc_conjunct(cs, 1 + i, 22);
    sub = em_match(
        sub,
        set_subset(boxes[i],
                   unary(require_plane_complement(topology_state), named)));
    exclusions[i] = fol_rewrite(
        sub,
        proof_congruence(sets.Subset, proof_refl(boxes[i]),
                         proof_diagonal_congruence(
                             require_plane_complement(topology_state), alias)));
    for (unsigned e = 0; e < 9; ++e)
      outside[i][e] =
          et_avoid(g, boxes[i], obstacles[i], leaves[i][e], exclusions[i]);
  }
  proof_profile_leave();
  Symbol family = term(require_k33_trimmed_family(topology_state), X, env);
  Theorem familyDef =
      topology_opened(require_k33_trimmed_family(topology_state), X, env);
  ThmBody graph = topology_application(get_thm(familyDef)->f,
                                       require_function_graph(topology_state));
  Symbol rawGraph =
      term(require_function_graph(topology_state), graph.x, graph.y);
  Theorem function =
      fol_rewrite(fol_rewrite_reverse(
                      logic_from_truth(g, fun_graph_function(topology_state,
                                                             graph.x, graph.y)),
                      topology_opened(require_function(topology_state),
                                      rawGraph, rawGraph)),
                  proof_diagonal_congruence(require_function(topology_state),
                                            proof_symm(familyDef)));
  Theorem domain = fol_rewrite(
      logic_from_truth(g, fun_graph_domain(topology_state, graph.x, graph.y)),
      proof_congruence(
          equality_axioms.Eq,
          topology_chain(
              proof_symm(topology_opened(
                  require_function_domain(topology_state), rawGraph, rawGraph)),
              proof_diagonal_congruence(require_function_domain(topology_state),
                                        proof_symm(familyDef))),
          proof_refl(graph.x)));
  Symbol curves[9], traces[9], endpoints[9][2];
  Theorem facts[9], inOriginal[9][2], boundary[9][2];
  proof_profile_enter("K33 trimming nine middles");
  for (unsigned e = 0; e < 9; ++e) {
    EmbeddingPath *p = &v.paths[e];
    unsigned a = p->first, b = p->last;
    Symbol local = term(boolean.Pair, term(boolean.Pair, boxes[a], opens[a]),
                        term(boolean.Pair, boxes[b], opens[b]));
    Theorem side[2];
    unsigned vertices[] = {a, b};
    for (unsigned j = 0; j < 2; ++j) {
      unsigned k = vertices[j];
      Theorem openProof = logic_and_left(boxFacts[k]),
              r = logic_and_right(boxFacts[k]), closed = logic_and_left(r);
      r = logic_and_right(r);
      Theorem center = logic_and_left(r), sub = logic_and_right(r);
      center = et_member_value(center, logic_eq_symmetry(j ? p->end : p->start),
                               opens[k]);
      side[j] = bool_implications_conjoin(
          closed, bool_implications_conjoin(
                      openProof, bool_implications_conjoin(sub, center)));
    }
    Theorem data = bool_implications_conjoin(
        p->simple,
        bool_implications_conjoin(
            side[0], bool_implications_conjoin(
                         side[1], bool_implications_conjoin(outside[a][e],
                                                            outside[b][e]))));
    data = fol_rewrite_reverse(
        em_match(data, get_thm(topology_opened(
                                   require_arc_collar_data(topology_state),
                                   p->w, local))
                           ->f),
        topology_opened(require_arc_collar_data(topology_state), p->w, local));
    Theorem trimmed =
        topology_implication("arc-trimmed-middle", p->w, local, data);
    Theorem detail = fol_rewrite(trimmed, topology_opened(props, p->w, local));
    Theorem r = logic_and_right(detail), endsBoundary = logic_and_left(r);
    r = logic_and_right(r);
    r = logic_and_right(r);
    Theorem ends = logic_and_left(r);
    r = logic_and_right(r);
    Theorem contained = logic_and_right(logic_and_left(r));
    curves[e] = term(middle, p->w, local);
    traces[e] = unary(imageOp, curves[e]);
    Theorem originalEndpoints = logic_from_truth(
        g, topology_truth("curve-endpoints", curves[e], curves[e]));
    for (unsigned j = 0; j < 2; ++j) {
      endpoints[e][j] = term(at, curves[e], j ? boolean.True : boolean.False);
      inOriginal[e][j] = topology_subset_member(
          endpoints[e][j], traces[e], p->trace, contained,
          j ? logic_and_right(originalEndpoints)
            : logic_and_left(originalEndpoints));
      Theorem bd = logic_and_right(j ? logic_and_right(endsBoundary)
                                     : logic_and_left(endsBoundary));
      boundary[e][j] = fol_eq_rewrite_bounded(
          bd,
          em_not_congruence(topology_guarded_argument(
              sets.In,
              logic_eq_symmetry(j ? logic_and_right(ends)
                                  : logic_and_left(ends)),
              opens[vertices[j]], false)),
          NULL);
    }
    Theorem other[4];
    unsigned n = 0;
    for (unsigned j = 0; j < 6; ++j)
      if (j != a && j != b) {
        Theorem symmetric = fol_rewrite(
            outside[j][e], set_disjoint_symmetric(p->trace, boxes[j]));
        Theorem smaller = bool_implication_transitive(
            bool_implications_conjoin(symmetric, contained),
            set_disjoint_subset(boxes[j], p->trace, traces[e]));
        other[n++] =
            fol_rewrite(smaller, set_disjoint_symmetric(boxes[j], traces[e]));
      }
    Symbol index = term(boolean.Pair, v.index[e / 3], v.index[e % 3]);
    Theorem indexMember = fol_rewrite_reverse(
        bool_implications_conjoin(
            logic_from_truth(g, proof_equation(eq_reflexive(index))),
            bool_implications_conjoin(v.bounds[e / 3], v.bounds[e % 3])),
        set_product_membership(
            index, unary(require_successor(topology_state), sets.Two),
            unary(require_successor(topology_state), sets.Two)));
    Theorem value =
        topology_finite_label_value(graph.x, graph.y, index, indexMember);
    value = fol_rewrite(
        value, proof_congruence(equality_axioms.Eq,
                                proof_congruence(at, proof_symm(familyDef),
                                                 proof_refl(index)),
                                proof_refl(curves[e])));
    value = em_match(value, eq_value(term(at, family, index), curves[e]));
    facts[e] = bool_implications_conjoin(
        trimmed, bool_implications_conjoin(value, cc_combine(other, 4)));
  }
  proof_profile_leave();
  proof_profile_enter("K33 trimming distinct contacts");
  Theorem apart[18];
  unsigned n = 0;
  for (unsigned vertex = 0; vertex < 6; ++vertex)
    for (unsigned i = 0; i < 3; ++i)
      for (unsigned j = 0; j < i; ++j) {
        unsigned e = vertex < 3 ? 3 * vertex + i : 3 * i + vertex - 3,
                 d = vertex < 3 ? 3 * vertex + j : 3 * j + vertex - 3,
                 side = vertex >= 3;
        Symbol p = endpoints[d][side], q = endpoints[e][side],
               bad = term(boolean.And, g, eq_value(p, q));
        Theorem qm = et_member_value(
            logic_weaken(bad, inOriginal[e][side]),
            logic_eq_symmetry(logic_and_right(logic_assume(bad))),
            v.paths[e].trace);
        Theorem single =
            em_contact(&v, &v.paths[d], &v.paths[e], p,
                       logic_weaken(bad, inOriginal[d][side]), qm, &vertex, 1);
        Theorem eq =
            fol_rewrite(single, set_singleton_membership(p, v.point[vertex]));
        Theorem center =
            logic_and_left(logic_and_right(logic_and_right(boxFacts[vertex])));
        Theorem pin = et_member_value(logic_weaken(bad, center),
                                      logic_eq_symmetry(eq), opens[vertex]);
        apart[n++] = topology_negate_after_contradiction(logic_contradiction(
            pin, logic_weaken(bad, boundary[d][side]), boolean.False));
      }
  Theorem result = bool_implications_conjoin(
      collars, bool_implications_conjoin(
                   bool_implications_conjoin(function, domain),
                   bool_implications_conjoin(cc_combine(facts, 9),
                                             cc_combine(apart, 18))));
  Theorem def =
      topology_opened(require_k33_trimmed_middles(topology_state), X, env);
  result = fol_rewrite_reverse(em_align(result, get_thm(def)->f), def);
  result = fol_exists_intro(law.y, radius, result);
  proof_profile_leave();
  fol_operators_end(extra, 6);
  cc_end(&scope);
  return result;
}
