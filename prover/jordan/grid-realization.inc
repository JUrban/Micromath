/* Refine a finite collection on its single coordinate grid. The generic
 * reduction preserves that grid's edge predicate; no new grid is selected
 * when loops are erased. The indexed-family machinery is shared with 3.9. */
static Theorem k33_grid_realization(void) {
  const char *deps[] = {"k33-rectilinear-realization",
                        "walk-family-simple-grid-refinement",
                        "walk-family-vertices-finite", "coordinate-grid-finite",
                        "coordinate-grid-real"};
  for (unsigned i = 0; i < 5; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  require_cardinal_theorem(topology_state,
                           cardinal_challenge("finite-singleton"));
  require_cardinal_theorem(topology_state, cardinal_challenge("finite-union"));
  CollarScopes scopes;
  FolFold extra[14], folds[15];
  nw_begin(&scopes, extra);
  FolOperator ops[] = {{require_rectilinear_k33(topology_state), 0, 2},
                       {require_grid_k33(topology_state), 0, 2},
                       {require_rectilinear_walk(topology_state), 0, 1},
                       {require_vertex_simple_walk(topology_state), 0, 1},
                       {require_walk_in(topology_state), 0, 2},
                       {require_walk_start(topology_state), 0, 1},
                       {require_walk_end(topology_state), 0, 1},
                       {require_walk_trace(topology_state), 0, 1},
                       {require_function_graph(topology_state), 2, 2},
                       {require_walk_edges(topology_state), 2, 2},
                       {require_grid_edge(topology_state), 0, 2},
                       {require_coordinate_grid(topology_state), 0, 1},
                       {require_walk_family_vertices(topology_state), 0, 1},
                       {require_finite(topology_state), 0, 1},
                       {require_function_image(topology_state), 0, 1}};
  fol_operators_begin(folds, 15, ops);
  ThmBody goal = cc_law("k33-grid-realization");
  Realization v = {.g = goal.x};
  em_prepare(&v.embedding, v.g, false);
  Theorem ex = topology_implication("k33-rectilinear-realization", X, Y,
                                    logic_assume(v.g));
  Symbol oldFamily = fol_witness(get_thm(ex)->y, true);
  Theorem old = fol_rewrite(
      fol_exists_eliminate(ex),
      topology_opened(require_rectilinear_k33(topology_state), X, oldFamily));
  Theorem vertices = logic_and_left(old),
          oldAll = logic_and_right(logic_and_right(old));
  v.embedding.all_edges = logic_and_left(oldAll);
  v.embedding.contacts = logic_and_right(oldAll);
  Symbol walks[9], at = require_graph_apply(topology_state),
                   trace = require_walk_trace(topology_state);
  Theorem valid[9], ends[9];
  for (unsigned i = 0; i < 6; ++i)
    v.t.point[i] = v.embedding.point[i];
  proof_profile_enter("grid realization common finite family");
  for (unsigned e = 0; e < 9; ++e) {
    v.t.index[e] =
        term(boolean.Pair, v.embedding.index[e / 3], v.embedding.index[e % 3]);
    walks[e] = term(at, oldFamily, v.t.index[e]);
    Theorem shape = fol_apply_bounded(
        fol_all_eliminate(v.embedding.all_edges, v.t.index[e]),
        bool_implications_conjoin(v.embedding.bounds[e / 3],
                                  v.embedding.bounds[e % 3]),
        NULL);
    valid[e] = logic_and_left(shape);
    ends[e] = logic_and_right(shape);
    v.cover[e] = unary(trace, walks[e]);
  }
  EmbeddingLiteral family = em_literal(
      v.g, walks, valid, 9,
      unary(require_rectilinear_walk(topology_state), context.Bvar0));
  Theorem finiteValid = bool_implications_conjoin(family.finite, family.all);
  Symbol points =
      unary(require_walk_family_vertices(topology_state), family.set);
  v.grid = unary(require_coordinate_grid(topology_state), points);
  Theorem finitePoints = topology_implication(
      "walk-family-vertices-finite", family.set, family.set, finiteValid);
  Theorem finiteGrid = topology_implication("coordinate-grid-finite", points,
                                            points, finitePoints),
          realGrid = logic_from_truth(
              v.g, topology_truth("coordinate-grid-real", points, points));
  Theorem reductions =
      topology_implication("walk-family-simple-grid-refinement", family.set,
                           family.set, finiteValid);
  proof_profile_leave();
  proof_profile_enter("grid realization nine simple refinements");
  for (unsigned e = 0; e < 9; ++e) {
    Theorem member = logic_from_truth(
        v.g, proof_equation(proof_symm(set_singleton_contains(walks[e]))));
    member =
        cc_union_member(walks[e], family.set, set_singleton(walks[e]), member);
    ex = fol_apply_bounded(fol_all_eliminate(reductions, walks[e]), member,
                           NULL);
    v.walk[e] = fol_witness(get_thm(ex)->y, true);
    v.trace[e] = unary(trace, v.walk[e]);
    Theorem chosen = fol_exists_eliminate(ex),
            inside =
                fol_rewrite(logic_and_left(chosen),
                            topology_opened(require_walk_in(topology_state),
                                            v.walk[e], v.cover[e]));
    v.contains[e] = logic_and_right(inside);
    Theorem tail = logic_and_right(chosen), newEnds = logic_and_left(tail),
            edgeSimple = logic_and_right(tail);
    v.edges[e] = logic_and_left(edgeSimple);
    v.shape[e] = bool_implications_conjoin(
        logic_and_right(edgeSimple),
        bool_implications_conjoin(
            topology_equal_chain(logic_and_left(newEnds),
                                 logic_and_left(ends[e])),
            topology_equal_chain(logic_and_right(newEnds),
                                 logic_and_right(ends[e]))));
  }
  proof_profile_leave();
  proof_profile_enter("grid realization inherited incidence");
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned d = e + 1; d < 9; ++d) {
      Theorem included = bool_implication_transitive(
          bool_implications_conjoin(v.contains[e], v.contains[d]),
          set_intersection_monotone(v.trace[e], v.trace[d], v.cover[e],
                                    v.cover[d]));
      Theorem bound = em_contact_law(&v.embedding, e, d);
      Symbol target =
          set_intersect2(set_upair(v.t.point[e / 3], v.t.point[3 + e % 3]),
                         set_upair(v.t.point[d / 3], v.t.point[3 + d % 3]));
      v.contacts[e][d] = topology_subset_chain(
          set_intersect2(v.trace[e], v.trace[d]),
          set_intersect2(v.cover[e], v.cover[d]), target, included, bound);
    }
  proof_profile_leave();
  proof_profile_enter("grid realization indexed family");
  Theorem data = rl_graph(&v);
  rl_graph_contacts(&v);
  proof_profile_leave();
  proof_profile_enter("grid realization quantified incidence");
  Symbol payload = term(boolean.Pair, v.grid, v.family);
  Theorem def = topology_opened(require_grid_k33(topology_state), X, payload);
  ThmBody top = topology_application(get_thm(def)->f, boolean.And),
          tail = topology_application(top.y, boolean.And),
          alls = topology_application(tail.y, boolean.And);
  data = bool_implications_conjoin(
      data, bool_implications_conjoin(finiteGrid, realGrid));
  Theorem shapes = rl_all_shape(&v, alls.x),
          contacts = rl_all_contacts(&v, alls.y);
  Theorem result = fol_rewrite_reverse(
      bool_implications_conjoin(
          vertices, bool_implications_conjoin(
                        data, bool_implications_conjoin(shapes, contacts))),
      def);
  result = fol_exists_intro(goal.y, payload, result);
  proof_profile_leave();
  fol_operators_end(folds, 15);
  nw_end(&scopes, extra);
  return result;
}
