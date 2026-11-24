static Theorem nw_middle_disjoint(Network *v, unsigned e, unsigned d) {
  unsigned es[] = {9 + 2 * e, e, 9 + 2 * e + 1},
           ds[] = {9 + 2 * d, d, 9 + 2 * d + 1};
  Theorem rows[3];
  Symbol right = set_union2(nw_leaf(v, ds[1]), nw_leaf(v, ds[2]));
  for (unsigned i = 0; i < 3; ++i) {
    Symbol a = nw_leaf(v, es[i]);
    Theorem first = fol_rewrite(nw_leaf_disjoint(v, es[i], ds[1]),
                                set_disjoint_symmetric(a, nw_leaf(v, ds[1]))),
            second = fol_rewrite(nw_leaf_disjoint(v, es[i], ds[2]),
                                 set_disjoint_symmetric(a, nw_leaf(v, ds[2]))),
            tail = nw_union_disjoint(nw_leaf(v, ds[1]), nw_leaf(v, ds[2]), a,
                                     first, second),
            head = fol_rewrite(nw_leaf_disjoint(v, es[i], ds[0]),
                               set_disjoint_symmetric(a, nw_leaf(v, ds[0])));
    rows[i] =
        fol_rewrite(nw_union_disjoint(nw_leaf(v, ds[0]), right, a, head, tail),
                    set_disjoint_symmetric(v->t.middle[d], a));
  }
  Theorem tail = nw_union_disjoint(nw_leaf(v, es[1]), nw_leaf(v, es[2]),
                                   v->t.middle[d], rows[1], rows[2]);
  return nw_union_disjoint(nw_leaf(v, es[0]),
                           set_union2(nw_leaf(v, es[1]), nw_leaf(v, es[2])),
                           v->t.middle[d], rows[0], tail);
}
static Theorem nw_middle_prefix_disjoint(Network *v, unsigned e, unsigned k) {
  Symbol c0 = v->t.connector_trace[2 * e], t = v->t.trace[e],
         c1 = v->t.connector_trace[2 * e + 1], p = v->t.prefix_trace[k];
  Theorem tail = nw_union_disjoint(t, c1, p, nw_trim_prefix(v, e, k),
                                   nw_connector_prefix(v, 2 * e + 1, k));
  return nw_union_disjoint(c0, set_union2(t, c1), p,
                           nw_connector_prefix(v, 2 * e, k), tail);
}
static Theorem nw_middle_port_member(Network *v, unsigned k) {
  return cc_union_member(v->t.port[k], v->t.middle[k / 2],
                         v->t.connector_trace[k], v->portC[k]);
}
static Theorem nw_own_point(Network *v, unsigned e, unsigned k, unsigned leaf,
                            Symbol z, Theorem member, Theorem pm) {
  Symbol h = get_thm(member)->x;
  unsigned connector = leaf == 0 ? 2 * e : 2 * e + 1;
  if (leaf != 1 && connector == k) {
    Theorem bound = v->geom[k];
    for (unsigned i = 0; i < 5; ++i)
      bound = logic_and_right(bound);
    Symbol meet = term(require_intersection(topology_state),
                       v->t.prefix_trace[k], v->t.connector_trace[k]);
    Theorem both = fol_rewrite_reverse(
        bool_implications_conjoin(pm, member),
        set_intersection_membership(z, v->t.prefix_trace[k],
                                    v->t.connector_trace[k]));
    return topology_subset_member(z, meet, set_singleton(v->t.port[k]),
                                  logic_weaken(h, bound), both);
  }
  Symbol set = leaf == 1 ? v->t.trace[e] : v->t.connector_trace[connector];
  Theorem dis = leaf == 1 ? nw_trim_prefix(v, e, k)
                          : nw_connector_prefix(v, connector, k),
          no = set_disjoint_member(set, v->t.prefix_trace[k], z,
                                   logic_weaken(h, dis), member);
  return logic_contradiction(pm, no, set_in(z, set_singleton(v->t.port[k])));
}
static Theorem nw_middle_own_prefix(Network *v, unsigned k) {
  unsigned e = k / 2;
  Symbol m = v->t.middle[e], p = v->t.prefix_trace[k],
         meet = term(require_intersection(topology_state), m, p),
         single = set_singleton(v->t.port[k]),
         z = set_subset_witness(meet, single),
         h = term(boolean.And, v->g, set_in(z, meet)),
         a = v->t.connector_trace[2 * e], b = v->t.trace[e],
         c = v->t.connector_trace[2 * e + 1], tail = set_union2(b, c);
  Theorem parts = fol_rewrite(logic_and_right(logic_assume(h)),
                              set_intersection_membership(z, m, p)),
          pm = logic_and_right(parts),
          cases = fol_rewrite(logic_and_left(parts),
                              set_union2_membership(z, a, tail));
  Symbol first = term(boolean.And, h, set_in(z, a)),
         rest = term(boolean.And, h, set_in(z, tail));
  Theorem left =
              nw_own_point(v, e, k, 0, z, logic_and_right(logic_assume(first)),
                           logic_weaken(first, pm)),
          inner = fol_rewrite(logic_and_right(logic_assume(rest)),
                              set_union2_membership(z, b, c)),
          branches[2];
  Symbol leaves[] = {b, c};
  for (unsigned i = 0; i < 2; ++i) {
    Symbol local = term(boolean.And, rest, set_in(z, leaves[i]));
    branches[i] =
        nw_own_point(v, e, k, i + 1, z, logic_and_right(logic_assume(local)),
                     logic_weaken(local, pm));
  }
  Theorem result = logic_or_cases(
              cases, left, logic_or_cases(inner, branches[0], branches[1])),
          bound = set_subset_intro(meet, single, logic_curry(result));
  return nw_exact_meet(m, p, v->t.port[k], bound, nw_middle_port_member(v, k),
                       v->portP[k]);
}
static Theorem nw_spokes(Network *v, unsigned k, unsigned l) {
  unsigned a = nw_vertex(k), b = nw_vertex(l);
  Symbol p = v->t.prefix_trace[k], q = v->t.prefix_trace[l];
  Theorem result;
  if (a == b) {
    result = nw_exact_meet(p, q, v->t.point[a],
                           nw_piece_bound(v, k, l, false, false), v->centerP[k],
                           v->centerP[l]);
    Theorem changed = topology_equal_chain(
        topology_guarded_argument(require_intersection(topology_state),
                                  logic_eq_symmetry(v->spokeEq[k]), q, false),
        topology_guarded_argument(require_intersection(topology_state),
                                  logic_eq_symmetry(v->spokeEq[l]),
                                  v->t.spoke_trace[k], true));
    return topology_equal_chain(logic_eq_symmetry(changed), result);
  }
  result = nw_sub_disjoint(v->t.box[a], v->t.box[b], p, q, v->boxes[a][b],
                           v->pBox[k], v->pBox[l]);
  Theorem changed = topology_equal_chain(
      topology_guarded_argument(sets.Disjoint, logic_eq_symmetry(v->spokeEq[k]),
                                q, false),
      topology_guarded_argument(sets.Disjoint, logic_eq_symmetry(v->spokeEq[l]),
                                v->t.spoke_trace[k], true));
  return fol_eq_rewrite_bounded(result, changed, NULL);
}
static Theorem nw_family(Network *v, Theorem values[9]) {
  Symbol f = term(require_k33_network_family(topology_state), X, v->data),
         fn = require_function(topology_state),
         dom = require_function_domain(topology_state),
         at = require_graph_apply(topology_state);
  Theorem def =
      topology_opened(require_k33_network_family(topology_state), X, v->data);
  ThmBody graph = topology_application(get_thm(def)->f,
                                       require_function_graph(topology_state));
  Symbol raw = term(require_function_graph(topology_state), graph.x, graph.y);
  Theorem function = fol_rewrite(
              fol_rewrite_reverse(
                  logic_from_truth(v->g, fun_graph_function(topology_state,
                                                            graph.x, graph.y)),
                  topology_opened(fn, raw, raw)),
              proof_diagonal_congruence(fn, proof_symm(def))),
          domain = fol_rewrite(
              logic_from_truth(
                  v->g, fun_graph_domain(topology_state, graph.x, graph.y)),
              proof_congruence(
                  equality_axioms.Eq,
                  topology_chain(
                      proof_symm(topology_opened(dom, raw, raw)),
                      proof_diagonal_congruence(dom, proof_symm(def))),
                  proof_refl(graph.x)));
  Symbol three = unary(require_successor(topology_state), sets.Two);
  for (unsigned e = 0; e < 9; ++e) {
    Symbol index = v->t.index[e];
    Theorem in = fol_rewrite_reverse(
                bool_implications_conjoin(
                    logic_from_truth(v->g, proof_equation(eq_reflexive(index))),
                    bool_implications_conjoin(v->embedding.bounds[e / 3],
                                              v->embedding.bounds[e % 3])),
                set_product_membership(index, three, three)),
            value = topology_finite_label_value(graph.x, graph.y, index, in);
    for (unsigned j = 0; j < 8; ++j) {
      ThmBody eq = topology_application(get_thm(value)->y, equality_axioms.Eq),
              ite = topology_application(
                  eq.y, definition_symbol(topology_state, "ite.Ite")),
              arms = topology_application(ite.y, boolean.Pair);
      Theorem test;
      if (e == j)
        test = logic_from_truth(v->g, proof_equation(eq_reflexive(index)));
      else {
        Symbol h = term(boolean.And, v->g, eq_value(index, v->t.index[j]));
        unsigned coord = e / 3 != j / 3 ? 0 : 1, from = coord ? e % 3 : e / 3,
                 to = coord ? j % 3 : j / 3;
        Theorem equal = fol_object_congruence(
                    logic_and_right(logic_assume(h)),
                    unary(coord ? boolean.P1 : boolean.P0, context.Bvar0)),
                no = logic_contradiction(
                    equal,
                    logic_weaken(h, em_index_unequal(&v->embedding, from, to)),
                    boolean.False);
        test = topology_negate_after_contradiction(no);
      }
      Theorem chosen = bool_implication_transitive(
          test, topology_paste_selection(ite.x, arms.x, arms.y, e == j));
      value = topology_equal_chain(value, chosen);
      if (e == j)
        break;
    }
    values[e] = fol_rewrite(
        value, proof_congruence(
                   equality_axioms.Eq,
                   proof_congruence(at, proof_symm(def), proof_refl(index)),
                   proof_refl(v->t.middle[e])));
    (void)f;
  }
  return bool_implications_conjoin(function, domain);
}
static Theorem k33_straight_ended_network(void) {
  const char *deps[] = {
      "k33-fan-assignment",   "square-fan-arm-geometry", "square-neighborhood",
      "curve-endpoints",      "edge-walk-valid",         "edge-walk-endpoints",
      "edge-walk-length",     "edge-walk-trace",         "axis-trace-complex",
      "axis-trace-endpoints", "compact-union",           "connected-union"};
  for (unsigned i = 0; i < 12; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  (void)set_disjoint_union(X, Y, boolean.P0);
  (void)set_singleton_upper_equal(X, Y);
  (void)set_disjoint_point(X, Y, boolean.P0);
  (void)fun_graph_value(topology_state, X, Y, X);
  CollarScopes sc;
  FolFold extra[14];
  nw_begin(&sc, extra);
  ThmBody law = cc_law("k33-straight-ended-network");
  Symbol g = law.x;
  Theorem ex =
      topology_implication("k33-fan-assignment", X, Y, logic_assume(g));
  Symbol payload = fol_witness(get_thm(ex)->y, true);
  Network v;
  proof_profile_enter("network input and spoke contracts");
  nw_prepare(&v, g, payload, fol_exists_eliminate(ex));
  proof_profile_leave();
  Theorem facts[450], values[9];
  unsigned n = 0;
  facts[n++] = v.assignment;
  proof_profile_enter("network indexed family");
  facts[n++] = nw_family(&v, values);
  proof_profile_leave();
  proof_profile_enter("network compact connected middles");
  for (unsigned e = 0; e < 9; ++e) {
    unsigned a = 2 * e, b = a + 1;
    Symbol ca = v.t.connector_trace[a], t = v.t.trace[e],
           cb = v.t.connector_trace[b], tail = set_union2(t, cb);
    Theorem tailCompact = topology_implication(
                "compact-union", t, cb,
                bool_implications_conjoin(v.compact[e], v.compact[9 + b])),
            compact = topology_implication(
                "compact-union", ca, tail,
                bool_implications_conjoin(v.compact[9 + a], tailCompact)),
            tailConnected = nw_union_connected(
                t, cb, v.t.contact[b], v.connected[e], v.connected[9 + b],
                v.contactIn[b], nw_connector_endpoint(&v, b)),
            inTail = cc_union_member(v.t.contact[a], tail, t, v.contactIn[a]),
            connected = nw_union_connected(
                ca, tail, v.t.contact[a], v.connected[9 + a], tailConnected,
                nw_connector_endpoint(&v, a), inTail);
    facts[n++] = bool_implications_conjoin(
        values[e],
        bool_implications_conjoin(
            bool_implications_conjoin(compact, connected),
            bool_implications_conjoin(nw_middle_port_member(&v, a),
                                      nw_middle_port_member(&v, b))));
  }
  proof_profile_leave();
  for (unsigned k = 0; k < 18; ++k)
    facts[n++] = v.spokeFacts[k];
  proof_profile_enter("network middle disjointness");
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned d = e + 1; d < 9; ++d)
      facts[n++] = nw_middle_disjoint(&v, e, d);
  proof_profile_leave();
  proof_profile_enter("network vertex avoidance");
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned vertex = 0; vertex < 6; ++vertex) {
      Symbol z = v.t.point[vertex], a = v.t.connector_trace[2 * e],
             b = v.t.trace[e], c = v.t.connector_trace[2 * e + 1];
      facts[n++] = nw_union_absent(
          z, a, set_union2(b, c), nw_connector_vertex(&v, 2 * e, vertex),
          nw_union_absent(z, b, c, v.trimVertex[e][vertex],
                          nw_connector_vertex(&v, 2 * e + 1, vertex)));
    }
  proof_profile_leave();
  proof_profile_enter("network middle-spoke contacts");
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned k = 0; k < 18; ++k) {
      if (k / 2 == e) {
        Theorem equal = nw_middle_own_prefix(&v, k),
                changed = topology_guarded_argument(
                    require_intersection(topology_state), v.spokeEq[k],
                    v.t.middle[e], true);
        facts[n++] = topology_equal_chain(changed, equal);
      } else {
        Theorem dis = nw_middle_prefix_disjoint(&v, e, k);
        facts[n++] = fol_eq_rewrite_bounded(
            dis,
            topology_guarded_argument(sets.Disjoint,
                                      logic_eq_symmetry(v.spokeEq[k]),
                                      v.t.middle[e], true),
            NULL);
      }
    }
  proof_profile_leave();
  proof_profile_enter("network spoke-spoke contacts");
  for (unsigned k = 0; k < 18; ++k)
    for (unsigned l = k + 1; l < 18; ++l)
      facts[n++] = nw_spokes(&v, k, l);
  proof_profile_leave();
  Theorem result = fol_rewrite_reverse(
      cc_combine(facts, n),
      topology_opened(require_k33_straight_network(topology_state), X, v.data));
  result = fol_exists_intro(law.y, payload, result);
  nw_end(&sc, extra);
  return result;
}
