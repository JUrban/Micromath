/* One connected-set joining schema supplies all nine replacement walks. The
 * remaining proof is finite incidence algebra and checked index tabulation. */
typedef struct {
  Embedding embedding;
  JordanNetworkTerms t;
  bool continuous; /* The same finite incidence assembler also accepts arcs. */
  Symbol vertices; /* zero denotes the original X vertex pair */
  Symbol g, family, grid, walk[9], trace[9], cover[9], corridor[9];
  Theorem contains[9], shape[9], edges[9], values[9], contacts[9][9];
  Theorem corridorPair[9][9], corridorSpoke[9][18], spokePair[18][18];
} Realization;
static Symbol rl_valid_op(Realization *v) {
  return v->continuous ? require_plane_arc(topology_state)
                       : (v->grid ? require_vertex_simple_walk(topology_state)
                                  : require_rectilinear_walk(topology_state));
}
static Symbol rl_endpoint(Realization *v, Symbol f, bool end) {
  return v->continuous ? term(require_graph_apply(topology_state), f,
                              end ? boolean.True : boolean.False)
                       : unary(end ? require_walk_end(topology_state)
                                   : require_walk_start(topology_state),
                               f);
}
static Symbol rl_trace_op(Realization *v) {
  return v->continuous ? require_curve_image(topology_state)
                       : require_walk_trace(topology_state);
}
static void rl_unpack(Theorem tree, Theorem *out, unsigned n) {
  if (n == 1) {
    *out = tree;
    return;
  }
  rl_unpack(logic_and_left(tree), out, n / 2);
  rl_unpack(logic_and_right(tree), out + n / 2, n - n / 2);
}
static Theorem rl_union_meet(Symbol a, Symbol b, Symbol c, Symbol target,
                             Theorem first, Theorem second) {
  return bool_implication_transitive(
      bool_implications_conjoin(first, second),
      set_intersection_union_bound(a, b, c, target));
}
static Theorem rl_point_pair(Symbol p, Symbol a, Symbol b, bool right,
                             Symbol g) {
  Theorem eq = logic_from_truth(g, proof_equation(eq_reflexive(p)));
  return fol_rewrite_reverse(
      logic_or_intro(eq, eq_value(p, right ? a : b), right),
      set_upair_membership(p, a, b));
}
static Theorem rl_leaf_bound(Realization *v, unsigned e, unsigned d, unsigned i,
                             unsigned j, Symbol target, Theorem single) {
  Symbol left[] = {v->t.spoke_trace[2 * e], v->corridor[e],
                   v->t.spoke_trace[2 * e + 1]},
         right[] = {v->t.spoke_trace[2 * d], v->corridor[d],
                    v->t.spoke_trace[2 * d + 1]};
  Symbol a = left[i], b = right[j];
  Theorem apart;
  if (i == 1 && j == 1)
    apart = v->corridorPair[e][d];
  else if (i == 1)
    apart = v->corridorSpoke[e][2 * d + (j == 2)];
  else if (j == 1)
    apart = fol_rewrite(v->corridorSpoke[d][2 * e + (i == 2)],
                        set_disjoint_symmetric(b, a));
  else {
    unsigned k = 2 * e + (i == 2), l = 2 * d + (j == 2);
    if (nw_vertex(k) == nw_vertex(l))
      return fol_eq_rewrite_bounded(
          single,
          topology_guarded_argument(sets.Subset,
                                    logic_eq_symmetry(v->spokePair[k][l]),
                                    target, false),
          NULL);
    apart = v->spokePair[k][l];
  }
  return bool_implication_transitive(
      apart, set_disjoint_intersection_subset(a, b, target));
}
static Theorem rl_contact(Realization *v, unsigned e, unsigned d) {
  Symbol a = set_upair(v->t.point[e / 3], v->t.point[3 + e % 3]),
         b = set_upair(v->t.point[d / 3], v->t.point[3 + d % 3]),
         target = set_intersect2(a, b);
  Theorem single = 0;
  if (e / 3 == d / 3 || e % 3 == d % 3) {
    bool last = e % 3 == d % 3;
    unsigned vertex = last ? 3 + e % 3 : e / 3;
    Symbol p = v->t.point[vertex];
    Theorem member = fol_rewrite_reverse(
        bool_implications_conjoin(
            rl_point_pair(p, v->t.point[e / 3], v->t.point[3 + e % 3], last,
                          v->g),
            rl_point_pair(p, v->t.point[d / 3], v->t.point[3 + d % 3], last,
                          v->g)),
        set_intersection_membership(p, a, b));
    single = bool_implication_transitive(
        member, set_singleton_subset_member(p, target));
  }
  Symbol left[] = {v->t.spoke_trace[2 * e], v->corridor[e],
                   v->t.spoke_trace[2 * e + 1]},
         right[] = {v->t.spoke_trace[2 * d], v->corridor[d],
                    v->t.spoke_trace[2 * d + 1]};
  Theorem column[3];
  for (unsigned j = 0; j < 3; ++j) {
    Theorem rows[3];
    for (unsigned i = 0; i < 3; ++i)
      rows[i] = rl_leaf_bound(v, e, d, i, j, target, single);
    Theorem tail =
        rl_union_meet(left[1], left[2], right[j], target, rows[1], rows[2]);
    column[j] = rl_union_meet(left[0], set_union2(left[1], left[2]), right[j],
                              target, rows[0], tail);
    column[j] = fol_rewrite(
        column[j],
        proof_congruence(sets.Subset,
                         set_lattice_commutative(false, v->cover[e], right[j]),
                         proof_refl(target)));
  }
  Theorem tail = rl_union_meet(right[1], right[2], v->cover[e], target,
                               column[1], column[2]),
          bound = rl_union_meet(right[0], set_union2(right[1], right[2]),
                                v->cover[e], target, column[0], tail);
  bound = fol_rewrite(
      bound,
      proof_congruence(sets.Subset,
                       set_lattice_commutative(false, v->cover[d], v->cover[e]),
                       proof_refl(target)));
  Theorem included = bool_implication_transitive(
      bool_implications_conjoin(v->contains[e], v->contains[d]),
      set_intersection_monotone(v->trace[e], v->trace[d], v->cover[e],
                                v->cover[d]));
  return topology_subset_chain(set_intersect2(v->trace[e], v->trace[d]),
                               set_intersect2(v->cover[e], v->cover[d]), target,
                               included, bound);
}
static Theorem rl_graph(Realization *v) {
  Symbol b = context.Bvar0, body = ctx_lift(v->walk[8]),
         ite = definition_symbol(topology_state, "ite.Ite"),
         three = unary(require_successor(topology_state), sets.Two),
         domain = term(sets.CartProd, three, three),
         at = require_graph_apply(topology_state);
  for (int e = 7; e >= 0; --e)
    body = term(ite, eq_value(b, ctx_lift(v->t.index[e])),
                term(boolean.Pair, ctx_lift(v->walk[e]), body));
  v->family = fun_graph(topology_state, domain, body);
  Theorem function = fol_rewrite_reverse(
      logic_from_truth(v->g, fun_graph_function(topology_state, domain, body)),
      topology_opened(require_function(topology_state), v->family, v->family));
  Theorem dom = fol_rewrite_reverse(
      logic_from_truth(v->g, fun_graph_domain(topology_state, domain, body)),
      proof_congruence(equality_axioms.Eq,
                       topology_opened(require_function_domain(topology_state),
                                       v->family, v->family),
                       proof_refl(domain)));
  for (unsigned e = 0; e < 9; ++e) {
    Symbol index = v->t.index[e];
    Theorem in = fol_rewrite_reverse(
        bool_implications_conjoin(
            logic_from_truth(v->g, proof_equation(eq_reflexive(index))),
            bool_implications_conjoin(v->embedding.bounds[e / 3],
                                      v->embedding.bounds[e % 3])),
        set_product_membership(index, three, three));
    Theorem value = topology_finite_label_value(domain, body, index, in);
    for (unsigned j = 0; j < 8; ++j) {
      ThmBody eq = topology_application(get_thm(value)->y, equality_axioms.Eq),
              test = topology_application(eq.y, ite),
              arms = topology_application(test.y, boolean.Pair);
      Theorem condition;
      if (e == j)
        condition = logic_from_truth(v->g, proof_equation(eq_reflexive(index)));
      else {
        Symbol h = term(boolean.And, v->g, eq_value(index, v->t.index[j]));
        unsigned coord = e / 3 != j / 3 ? 0 : 1;
        Theorem equal = fol_object_congruence(
                    logic_and_right(logic_assume(h)),
                    unary(coord ? boolean.P1 : boolean.P0, b)),
                no = logic_weaken(h, em_index_unequal(&v->embedding,
                                                      coord ? e % 3 : e / 3,
                                                      coord ? j % 3 : j / 3));
        condition = topology_negate_after_contradiction(
            logic_contradiction(equal, no, boolean.False));
      }
      value = topology_equal_chain(
          value, bool_implication_transitive(
                     condition,
                     topology_paste_selection(test.x, arms.x, arms.y, e == j)));
      if (e == j)
        break;
    }
    v->values[e] = value;
    Symbol eval = term(at, v->family, index), valid = rl_valid_op(v);
    Theorem old = v->shape[e], ends = logic_and_right(old);
    Theorem ok = fol_eq_rewrite_bounded(
                logic_and_left(old),
                fol_predicate_congruence(logic_eq_symmetry(value),
                                         unary(valid, b)),
                NULL),
            first = topology_equal_chain(
                fol_object_congruence(value, rl_endpoint(v, b, false)),
                logic_and_left(ends)),
            last = topology_equal_chain(
                fol_object_congruence(value, rl_endpoint(v, b, true)),
                logic_and_right(ends));
    v->shape[e] =
        bool_implications_conjoin(ok, bool_implications_conjoin(first, last));
    if (v->grid) {
      Symbol predicate = term(require_grid_edge(topology_state), context.Bvar0,
                              ctx_lift(v->grid));
      Symbol body = term(require_walk_edges(topology_state), b,
                         ctx_comp(predicate, ctx_keep(context.Tail)));
      Theorem edge = fol_eq_rewrite_bounded(
          v->edges[e], fol_predicate_congruence(logic_eq_symmetry(value), body),
          NULL);
      v->shape[e] = bool_implications_conjoin(v->shape[e], edge);
    }
    (void)eval;
  }
  return bool_implications_conjoin(function, dom);
}
/* Enumerate bounded coordinates, never arbitrary objects. Pair eta is not
 * used: every target below depends only on the named projections. */
static Theorem rl_three_cases(Symbol z, Theorem member) {
  Theorem result =
      fol_rewrite(member, topology_exact_truth(topology_walk_set_truth(
                              "successor-membership", sets.Two, z)));
  Theorem two = topology_chain(
      proof_congruence(sets.In, proof_refl(z), topology_opened(sets.Two, X, Y)),
      set_upair_membership(z, boolean.False, boolean.True));
  return fol_rewrite(
      result,
      proof_congruence(boolean.Or, two, proof_refl(eq_value(z, sets.Two))));
}
static Symbol rl_formula(Realization *v, Symbol *ix, bool contact, bool lift) {
  Symbol f = lift ? ctx_lift(v->family) : v->family,
         a0 = v->vertices ? unary(boolean.P0, v->vertices) : boolean.P0,
         b0 = v->vertices ? unary(boolean.P1, v->vertices) : boolean.P1,
         a = lift ? ctx_lift(a0) : a0, b = lift ? ctx_lift(b0) : b0,
         at = require_graph_apply(topology_state),
         first = term(at, f, term(boolean.Pair, ix[0], ix[1]));
  if (!contact) {
    Symbol result =
        term(boolean.And, unary(rl_valid_op(v), first),
             term(boolean.And,
                  eq_value(rl_endpoint(v, first, false), term(at, a, ix[0])),
                  eq_value(rl_endpoint(v, first, true), term(at, b, ix[1]))));
    if (v->grid) {
      Symbol grid = lift ? ctx_lift(v->grid) : v->grid;
      result = term(boolean.And, result,
                    term(require_walk_edges(topology_state), first,
                         term(require_grid_edge(topology_state), context.Bvar0,
                              ctx_lift(grid))));
    }
    return result;
  }
  Symbol second = term(at, f, term(boolean.Pair, ix[2], ix[3])),
         ends0 = set_upair(term(at, a, ix[0]), term(at, b, ix[1])),
         ends1 = set_upair(term(at, a, ix[2]), term(at, b, ix[3])),
         different =
             unary(boolean.Not, term(boolean.And, eq_value(ix[0], ix[2]),
                                     eq_value(ix[1], ix[3])));
  return term(boolean.Impl, different,
              set_subset(set_intersect2(unary(rl_trace_op(v), first),
                                        unary(rl_trace_op(v), second)),
                         set_intersect2(ends0, ends1)));
}
static unsigned rl_digit(Symbol z) {
  return z == boolean.False ? 0 : z == boolean.True ? 1 : 2;
}
static Theorem rl_table(Realization *v, Symbol h, Symbol *ix, Theorem *bounds,
                        unsigned pos, bool contact) {
  unsigned count = contact ? 4 : 2;
  if (pos == count) {
    unsigned e = 3 * rl_digit(ix[0]) + rl_digit(ix[1]);
    if (!contact)
      return logic_weaken(h, v->shape[e]);
    unsigned d = 3 * rl_digit(ix[2]) + rl_digit(ix[3]);
    Symbol formula = rl_formula(v, ix, true, false);
    ThmBody imp = topology_application(formula, boolean.Impl);
    Symbol k = term(boolean.And, h, imp.x);
    Theorem answer;
    if (e != d)
      answer = logic_weaken(k, v->contacts[e][d]);
    else {
      Theorem same = bool_implications_conjoin(
          logic_from_truth(k, proof_equation(eq_reflexive(ix[0]))),
          logic_from_truth(k, proof_equation(eq_reflexive(ix[1]))));
      answer =
          logic_contradiction(same, logic_and_right(logic_assume(k)), imp.y);
    }
    return logic_curry(answer);
  }
  Symbol z = ix[pos], digits[] = {boolean.False, boolean.True, sets.Two},
         left =
             term(boolean.Or, eq_value(z, digits[0]), eq_value(z, digits[1])),
         hl = term(boolean.And, h, left);
  Theorem cases = rl_three_cases(z, logic_weaken(h, bounds[pos])), branches[3];
  for (unsigned j = 0; j < 3; ++j) {
    Symbol k = term(boolean.And, j < 2 ? hl : h, eq_value(z, digits[j]));
    ix[pos] = digits[j];
    Theorem concrete = rl_table(v, k, ix, bounds, pos + 1, contact);
    Symbol vars[4];
    for (unsigned n = 0; n < count; ++n)
      vars[n] = n == pos ? context.Bvar0 : ctx_lift(ix[n]);
    Symbol predicate = rl_formula(v, vars, contact, true);
    Theorem equality = logic_eq_symmetry(logic_and_right(logic_assume(k)));
    branches[j] = fol_eq_rewrite_bounded(
        concrete, fol_predicate_congruence(equality, predicate), NULL);
  }
  ix[pos] = z;
  return logic_or_cases(cases,
                        logic_or_cases(logic_and_right(logic_assume(hl)),
                                       branches[0], branches[1]),
                        branches[2]);
}
static Theorem rl_all_shape(Realization *v, Symbol all) {
  Symbol w = fol_witness(all, false);
  ThmBody at = topology_application(
      get_thm(fol_evaluate(w, fol_body(all, false)))->f, boolean.Impl);
  Symbol h = term(boolean.And, v->g, at.x),
         ix[] = {unary(boolean.P0, w), unary(boolean.P1, w)};
  Theorem given = logic_and_right(logic_assume(h)),
          bounds[] = {logic_and_left(given), logic_and_right(given)};
  return fol_all_intro(all, logic_curry(topology_matched(
                                rl_table(v, h, ix, bounds, 0, false), at.y)));
}
static Theorem rl_all_contacts(Realization *v, Symbol all) {
  Symbol w = fol_witness(all, false);
  ThmBody at = topology_application(
      get_thm(fol_evaluate(w, fol_body(all, false)))->f, boolean.Impl);
  Symbol h = term(boolean.And, v->g, at.x), p = unary(boolean.P0, w),
         q = unary(boolean.P1, w),
         ix[] = {unary(boolean.P0, p), unary(boolean.P1, p),
                 unary(boolean.P0, q), unary(boolean.P1, q)};
  Theorem given = logic_and_right(logic_assume(h)),
          limits = logic_and_left(given), a = logic_and_left(limits),
          b = logic_and_right(limits),
          bounds[] = {logic_and_left(a), logic_and_right(a), logic_and_left(b),
                      logic_and_right(b)};
  Theorem result = fol_apply_bounded(rl_table(v, h, ix, bounds, 0, true),
                                     logic_and_right(given), NULL);
  return fol_all_intro(all, logic_curry(topology_matched(result, at.y)));
}
/* Transport the finite incidence table to the indexed function graph once. */
static void rl_graph_contacts(Realization *v) {
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned d = e + 1; d < 9; ++d) {
      Symbol target =
          set_intersect2(set_upair(v->t.point[e / 3], v->t.point[3 + e % 3]),
                         set_upair(v->t.point[d / 3], v->t.point[3 + d % 3]));
      Theorem paired =
          logic_eq_congruence(boolean.Pair, v->values[e], v->values[d]);
      Theorem eq = fol_object_congruence(
          paired, set_intersect2(
                      unary(rl_trace_op(v), unary(boolean.P0, context.Bvar0)),
                      unary(rl_trace_op(v), unary(boolean.P1, context.Bvar0))));
      v->contacts[e][d] = fol_eq_rewrite_bounded(
          v->contacts[e][d],
          topology_guarded_argument(sets.Subset, logic_eq_symmetry(eq), target,
                                    false),
          NULL);
      Symbol t0 =
                 unary(rl_trace_op(v), term(require_graph_apply(topology_state),
                                            v->family, v->t.index[e])),
             t1 =
                 unary(rl_trace_op(v), term(require_graph_apply(topology_state),
                                            v->family, v->t.index[d]));
      v->contacts[d][e] = fol_rewrite(
          v->contacts[e][d],
          proof_congruence(
              sets.Subset, set_lattice_commutative(false, t0, t1),
              set_lattice_commutative(
                  false, set_upair(v->t.point[e / 3], v->t.point[3 + e % 3]),
                  set_upair(v->t.point[d / 3], v->t.point[3 + d % 3]))));
    }
}
static Theorem k33_rectilinear_realization(void) {
  const char *deps[] = {"k33-disjoint-corridors",
                        "protected-rectilinear-joining"};
  for (unsigned i = 0; i < 2; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  (void)set_intersection_union_bound(X, Y, boolean.P0, boolean.P1);
  (void)set_intersection_monotone(X, Y, X, Y);
  (void)set_disjoint_intersection_subset(X, Y, boolean.P0);
  (void)set_singleton_subset_member(X, Y);
  CollarScopes scopes;
  FolFold extra[14], folds[9];
  nw_begin(&scopes, extra);
  FolOperator ops[] = {{require_k33_corridors(topology_state), 0, 2},
                       {require_metric_tube(topology_state), 0, 2},
                       {require_rectilinear_k33(topology_state), 0, 2},
                       {require_rectilinear_walk(topology_state), 0, 1},
                       {require_walk_in(topology_state), 0, 2},
                       {require_walk_start(topology_state), 0, 1},
                       {require_walk_end(topology_state), 0, 1},
                       {require_walk_trace(topology_state), 0, 1},
                       {require_function_graph(topology_state), 2, 2}};
  fol_operators_begin(folds, 9, ops);
  ThmBody law = cc_law("k33-rectilinear-realization");
  Realization v = {.g = law.x};
  em_prepare(&v.embedding, v.g, false);
  Theorem ex =
      topology_implication("k33-disjoint-corridors", X, Y, logic_assume(v.g));
  Symbol payload = fol_witness(get_thm(ex)->y, true),
         w = unary(boolean.P0, payload), rho = unary(boolean.P1, payload),
         env = term(boolean.Pair, Y, w), data = term(boolean.Pair, env, rho);
  Theorem corridor = fol_exists_eliminate(ex),
          cd = fol_rewrite(
              corridor,
              topology_opened(require_k33_corridors(topology_state), X, data)),
          cp[246], np[434];
  rl_unpack(cd, cp, 246);
  Theorem nd = fol_rewrite(
      cp[0],
      topology_opened(require_k33_straight_network(topology_state), X, env));
  rl_unpack(nd, np, 434);
  jordan_network_terms(topology_state, X, Y, unary(boolean.P0, w),
                       unary(boolean.P1, w), &v.t);
  proof_profile_enter("realization nine protected joins");
  for (unsigned e = 0; e < 9; ++e) {
    Symbol a = v.t.spoke[2 * e], b = v.t.spoke[2 * e + 1], m = v.t.middle[e],
           u = term(require_metric_tube(topology_state), m, rho);
    v.corridor[e] = u;
    v.cover[e] = set_union2(v.t.spoke_trace[2 * e],
                            set_union2(u, v.t.spoke_trace[2 * e + 1]));
    Theorem s0 = np[11 + 2 * e], s1 = np[12 + 2 * e],
            mids = logic_and_right(np[2 + e]), members = logic_and_right(mids),
            conn = logic_and_right(logic_and_left(mids)),
            cprops = logic_and_right(cp[3 + e]), open = logic_and_left(cprops),
            sub = logic_and_left(logic_and_right(cprops));
    Theorem ss[2] = {s0, s1}, member[2], starts[2];
    for (unsigned k = 0; k < 2; ++k) {
      Theorem tail = logic_and_right(logic_and_right(ss[k]));
      starts[k] = logic_and_left(tail);
      Theorem end = logic_and_left(logic_and_right(tail));
      member[k] = fol_eq_rewrite_bounded(
          k ? logic_and_right(members) : logic_and_left(members),
          topology_guarded_argument(sets.In, logic_eq_symmetry(end), m, false),
          NULL);
    }
    Theorem premise = bool_implications_conjoin(
        bool_implications_conjoin(logic_and_left(s0), logic_and_left(s1)),
        bool_implications_conjoin(
            open, bool_implications_conjoin(
                      conn, bool_implications_conjoin(
                                sub, bool_implications_conjoin(member[0],
                                                               member[1])))));
    ex = topology_implication("protected-rectilinear-joining",
                              term(boolean.Pair, a, b),
                              term(boolean.Pair, m, u), premise);
    Symbol walk = fol_witness(get_thm(ex)->y, true);
    Theorem chosen = fol_exists_eliminate(ex),
            inside =
                fol_rewrite(logic_and_left(chosen),
                            topology_opened(require_walk_in(topology_state),
                                            walk, v.cover[e])),
            ends = logic_and_right(chosen);
    v.walk[e] = walk;
    v.trace[e] = unary(require_walk_trace(topology_state), walk);
    v.contains[e] = logic_and_right(inside);
    v.shape[e] = bool_implications_conjoin(
        logic_and_left(inside),
        bool_implications_conjoin(
            topology_equal_chain(logic_and_left(ends), starts[0]),
            topology_equal_chain(logic_and_right(ends), starts[1])));
  }
  proof_profile_leave();
  unsigned n = 12;
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned d = e + 1; d < 9; ++d) {
      v.corridorPair[e][d] = cp[n++];
      v.corridorPair[d][e] =
          fol_rewrite(v.corridorPair[e][d],
                      set_disjoint_symmetric(v.corridor[e], v.corridor[d]));
    }
  n = 102;
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned k = 0; k < 18; ++k)
      if (k / 2 != e)
        v.corridorSpoke[e][k] = cp[n++];
  n = 281;
  for (unsigned k = 0; k < 18; ++k)
    for (unsigned l = k + 1; l < 18; ++l) {
      v.spokePair[k][l] = np[n++];
      if (nw_vertex(k) == nw_vertex(l))
        v.spokePair[l][k] = fol_rewrite(
            v.spokePair[k][l],
            proof_congruence(
                equality_axioms.Eq,
                set_lattice_commutative(false, v.t.spoke_trace[k],
                                        v.t.spoke_trace[l]),
                proof_refl(set_singleton(v.t.point[nw_vertex(k)]))));
      else
        v.spokePair[l][k] = fol_rewrite(
            v.spokePair[k][l],
            set_disjoint_symmetric(v.t.spoke_trace[k], v.t.spoke_trace[l]));
    }
  proof_profile_enter("realization finite incidence");
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned d = e + 1; d < 9; ++d)
      v.contacts[e][d] = rl_contact(&v, e, d);
  proof_profile_leave();
  proof_profile_enter("realization indexed family");
  Theorem family = rl_graph(&v);
  rl_graph_contacts(&v);
  proof_profile_leave();
  proof_profile_enter("realization quantified incidence");
  Theorem def =
      topology_opened(require_rectilinear_k33(topology_state), X, v.family);
  ThmBody top = topology_application(get_thm(def)->f, boolean.And),
          tail = topology_application(top.y, boolean.And),
          alls = topology_application(tail.y, boolean.And);
  Theorem vertices = logic_and_left(fol_rewrite(
              logic_assume(v.g),
              topology_opened(require_k33_embedding(topology_state), X, Y))),
          shapes = rl_all_shape(&v, alls.x),
          contacts = rl_all_contacts(&v, alls.y);
  Theorem result = fol_rewrite_reverse(
      bool_implications_conjoin(
          vertices, bool_implications_conjoin(
                        family, bool_implications_conjoin(shapes, contacts))),
      def);
  result = fol_exists_intro(law.y, v.family, result);
  proof_profile_leave();
  fol_operators_end(folds, 9);
  nw_end(&scopes, extra);
  return result;
}
