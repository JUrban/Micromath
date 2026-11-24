typedef struct {
  Embedding embedding;
  JordanNetworkTerms t;
  Symbol g, data, payload;
  Theorem assignment, trimmed, geom[18], arm[18], fan[6], separated[6][3],
      radius;
  Theorem boxes[6][6], centerOpen[6], centerBox[6], openBox[6];
  Theorem pOpen[18], pBox[18], cBox[18], pFull[18], cFull[18], cCenter[18];
  Theorem compact[27], connected[27], portP[18], portC[18], centerP[18],
      endC[18], spokeEq[18], spokeFacts[18];
  Theorem trimSub[9], trimContact[18], contactBoundary[18], contactIn[18],
      trimBox[9][6], trimOpen[9][6], trimVertex[9][6];
  Theorem leafDisjoint[27][27], cpDisjoint[18][18];
} Network;
static Symbol nw_leaf(Network *v, unsigned i) {
  return i < 9 ? v->t.trace[i] : v->t.connector_trace[i - 9];
}
static Theorem nw_in_full(Network *v, unsigned k, bool connector) {
  Symbol a = v->t.prefix_trace[k], b = v->t.connector_trace[k],
         leaf = connector ? b : a,
         full = term(require_square_fan_trace(topology_state),
                     v->t.geometry[nw_vertex(k)], v->t.arm[k]),
         z = set_subset_witness(leaf, full),
         h = term(boolean.And, v->g, set_in(z, leaf));
  Theorem member = fol_rewrite_reverse(
      logic_or_intro(logic_and_right(logic_assume(h)),
                     set_in(z, connector ? a : b), connector),
      set_union2_membership(z, a, b));
  member = fol_rewrite_reverse(
      member, proof_congruence(
                  sets.In, proof_refl(z),
                  topology_opened(require_square_fan_trace(topology_state),
                                  v->t.geometry[nw_vertex(k)], v->t.arm[k])));
  return set_subset_intro(leaf, full, logic_curry(member));
}
static Theorem nw_piece_bound(Network *v, unsigned k, unsigned l, bool ck,
                              bool cl) {
  bool flip = nw_slot(k) > nw_slot(l);
  unsigned a = flip ? l : k, b = flip ? k : l, vertex = nw_vertex(k),
           i = nw_slot(a), j = nw_slot(b), n = i == 0 ? (j == 1 ? 0 : 1) : 2;
  bool ca = flip ? cl : ck, cb = flip ? ck : cl;
  Symbol x = ca ? v->t.connector_trace[a] : v->t.prefix_trace[a],
         y = cb ? v->t.connector_trace[b] : v->t.prefix_trace[b];
  Theorem bound =
      nw_fan_bound(v->t.geometry[vertex], v->t.arm[a], v->t.arm[b], x, y,
                   v->separated[vertex][n], ca ? v->cFull[a] : v->pFull[a],
                   cb ? v->cFull[b] : v->pFull[b]);
  if (flip)
    bound = fol_rewrite(
        bound,
        proof_congruence(sets.Subset, set_lattice_commutative(false, x, y),
                         proof_refl(set_singleton(v->t.point[vertex]))));
  return bound;
}
static Theorem nw_trim_box_point(Network *v, unsigned e, unsigned vertex,
                                 Symbol z, Theorem trim, Theorem box) {
  unsigned k = 2 * e + (vertex >= 3);
  Symbol meet = term(require_intersection(topology_state), v->t.trace[e],
                     v->t.box[vertex]);
  Theorem both = fol_rewrite_reverse(
      bool_implications_conjoin(trim, box),
      set_intersection_membership(z, v->t.trace[e], v->t.box[vertex]));
  both = fol_eq_rewrite_bounded(
      both,
      topology_guarded_argument(
          sets.In, logic_weaken(get_thm(both)->x, v->trimContact[k]), z, true),
      NULL);
  (void)meet;
  return fol_rewrite(both, set_singleton_membership(z, v->t.contact[k]));
}
static void nw_prepare(Network *v, Symbol g, Symbol payload,
                       Theorem assignment) {
  memset(v, 0, sizeof(*v));
  v->g = g;
  v->payload = payload;
  v->data = term(boolean.Pair, Y, payload);
  v->assignment = assignment;
  em_prepare(&v->embedding, g, false);
  Symbol radius = unary(boolean.P0, payload), fans = unary(boolean.P1, payload);
  jordan_network_terms(topology_state, X, Y, radius, fans, &v->t);
  Theorem all = fol_rewrite(
      assignment,
      topology_opened(require_k33_fan_assignment(topology_state), X, v->data));
  v->trimmed = cc_conjunct(all, 0, 7);
  Theorem td = fol_rewrite(
              v->trimmed,
              topology_opened(require_k33_trimmed_middles(topology_state), X,
                              v->t.env)),
          collars = fol_rewrite(
              logic_and_left(td),
              topology_opened(require_k33_vertex_collars(topology_state), X,
                              v->t.env)),
          edgefacts = logic_and_left(logic_and_right(logic_and_right(td)));
  v->radius = cc_conjunct(collars, 0, 22);
  unsigned n = 7;
  for (unsigned i = 0; i < 6; ++i)
    for (unsigned j = 0; j < i; ++j) {
      v->boxes[j][i] = cc_conjunct(collars, n++, 22);
      v->boxes[i][j] = fol_rewrite(
          v->boxes[j][i], set_disjoint_symmetric(v->t.box[j], v->t.box[i]));
    }
  for (unsigned vertex = 0; vertex < 6; ++vertex) {
    Theorem fan = cc_conjunct(all, vertex + 1, 7);
    v->fan[vertex] = logic_and_left(fan);
    Theorem fd = fol_rewrite(v->fan[vertex],
                             topology_opened(require_square_fan(topology_state),
                                             v->t.geometry[vertex],
                                             v->t.fan[vertex])),
            arms = logic_and_left(fd), pairs = logic_and_right(fd);
    for (unsigned j = 0; j < 3; ++j)
      v->separated[vertex][j] = cc_conjunct(pairs, j, 3);
    Theorem nb = topology_implication(
                "square-neighborhood", v->t.point[vertex], radius,
                bool_implications_conjoin(v->embedding.typed[vertex],
                                          v->radius)),
            rest = logic_and_right(logic_and_right(nb));
    v->centerOpen[vertex] = logic_and_left(rest);
    v->openBox[vertex] = logic_and_right(rest);
    v->centerBox[vertex] = topology_subset_member(
        v->t.point[vertex], v->t.open[vertex], v->t.box[vertex],
        v->openBox[vertex], v->centerOpen[vertex]);
    for (unsigned j = 0; j < 3; ++j) {
      unsigned e = vertex < 3 ? 3 * vertex + j : 3 * j + vertex - 3,
               k = 2 * e + (vertex >= 3);
      v->arm[k] = cc_conjunct(arms, j, 3);
      v->endC[k] = cc_conjunct(logic_and_right(fan), j, 3);
      Theorem geo =
          topology_implication("square-fan-arm-geometry", v->t.geometry[vertex],
                               v->t.arm[k], v->arm[k]);
      v->geom[k] = geo;
      v->pOpen[k] = logic_and_left(geo);
      geo = logic_and_right(geo);
      v->cBox[k] = logic_and_left(geo);
      geo = logic_and_right(geo);
      v->cCenter[k] = logic_and_left(geo);
      geo = logic_and_right(geo);
      v->compact[9 + k] = logic_and_left(logic_and_left(geo));
      v->connected[9 + k] = logic_and_right(logic_and_left(geo));
      geo = logic_and_right(geo);
      v->portP[k] = logic_and_left(logic_and_left(geo));
      v->portC[k] = logic_and_right(logic_and_left(geo));
      v->pBox[k] = topology_subset_chain(v->t.prefix_trace[k],
                                         v->t.open[vertex], v->t.box[vertex],
                                         v->pOpen[k], v->openBox[vertex]);
      v->pFull[k] = nw_in_full(v, k, false);
      v->cFull[k] = nw_in_full(v, k, true);
      Theorem ad = fol_rewrite(
                  v->arm[k],
                  topology_opened(require_square_fan_arm(topology_state),
                                  v->t.geometry[vertex], v->t.arm[k])),
              axes = logic_and_left(logic_and_right(ad)),
              aligned = logic_and_left(axes), alias = logic_and_right(axes),
              valid = topology_implication(
                  "edge-walk-valid", v->t.point[vertex], v->t.port[k], aligned),
              we = logic_from_truth(g, topology_truth("edge-walk-endpoints",
                                                      v->t.point[vertex],
                                                      v->t.port[k]));
      v->spokeEq[k] = topology_equal_chain(
          topology_implication("edge-walk-trace", v->t.point[vertex],
                               v->t.port[k], aligned),
          logic_eq_symmetry(alias));
      Theorem sub = fol_eq_rewrite_bounded(
                  logic_from_truth(g, topology_truth("axis-trace-complex",
                                                     v->t.point[vertex],
                                                     v->t.port[k])),
                  topology_guarded_argument(
                      sets.Subset, logic_eq_symmetry(alias),
                      require_complex_set(topology_state), false),
                  NULL),
              qm = topology_subset_member(v->t.port[k], v->t.prefix_trace[k],
                                          require_complex_set(topology_state),
                                          sub, v->portP[k]),
              start = topology_equal_chain(
                  logic_and_left(we),
                  cc_complex_fixed(v->t.point[vertex],
                                   v->embedding.typed[vertex])),
              end = topology_equal_chain(logic_and_right(we),
                                         cc_complex_fixed(v->t.port[k], qm));
      Theorem axisEnds = topology_implication(
          "axis-trace-endpoints", v->t.point[vertex], v->t.port[k], aligned);
      v->centerP[k] = et_member_value(
          logic_and_left(axisEnds),
          cc_complex_fixed(v->t.point[vertex], v->embedding.typed[vertex]),
          term(require_axis_trace(topology_state), v->t.point[vertex],
               v->t.port[k]));
      v->centerP[k] = fol_eq_rewrite_bounded(
          v->centerP[k],
          topology_guarded_argument(sets.In, logic_eq_symmetry(alias),
                                    v->t.point[vertex], true),
          NULL);
      Symbol h =
          term(boolean.And, g, eq_value(v->t.port[k], v->t.point[vertex]));
      Theorem hit = et_member_value(logic_weaken(h, v->portC[k]),
                                    logic_and_right(logic_assume(h)),
                                    v->t.connector_trace[k]),
              different =
                  topology_negate_after_contradiction(logic_contradiction(
                      hit, logic_weaken(h, v->cCenter[k]), boolean.False));
      v->spokeFacts[k] = bool_implications_conjoin(
          valid, bool_implications_conjoin(
                     logic_from_truth(g, topology_truth("edge-walk-length",
                                                        v->t.point[vertex],
                                                        v->t.port[k])),
                     bool_implications_conjoin(
                         start, bool_implications_conjoin(
                                    end, bool_implications_conjoin(
                                             v->spokeEq[k], different)))));
    }
  }
  for (unsigned e = 0; e < 9; ++e) {
    Theorem row = cc_conjunct(edgefacts, e, 9),
            prop = fol_rewrite(
                logic_and_left(row),
                topology_opened(require_arc_trimmed_properties(topology_state),
                                v->t.curve[e], v->t.local[e])),
            rest = logic_and_right(prop), bd = logic_and_left(rest);
    rest = logic_and_right(rest);
    Theorem geometry = logic_and_left(rest);
    v->compact[e] = logic_and_left(logic_and_right(geometry));
    v->connected[e] = logic_and_right(logic_and_right(geometry));
    rest = logic_and_right(rest);
    Theorem ends = logic_and_left(rest);
    rest = logic_and_right(rest);
    v->trimSub[e] = logic_and_right(logic_and_left(rest));
    Theorem contacts = logic_and_right(rest),
            endpointMembers =
                logic_from_truth(g, topology_truth("curve-endpoints",
                                                   v->t.trim[e], v->t.trim[e]));
    for (unsigned side = 0; side < 2; ++side) {
      unsigned k = 2 * e + side, vertex = nw_vertex(k);
      Theorem value = side ? logic_and_right(ends) : logic_and_left(ends),
              boundary = side ? logic_and_right(bd) : logic_and_left(bd),
              eq = side ? logic_and_right(contacts) : logic_and_left(contacts);
      v->trimContact[k] = topology_equal_chain(
          eq, fol_object_congruence(logic_eq_symmetry(value),
                                    set_singleton(context.Bvar0)));
      v->contactBoundary[k] = fol_eq_rewrite_bounded(
          logic_and_right(boundary),
          em_not_congruence(topology_guarded_argument(
              sets.In, logic_eq_symmetry(value), v->t.open[vertex], false)),
          NULL);
      v->contactIn[k] = side ? logic_and_right(endpointMembers)
                             : logic_and_left(endpointMembers);
    }
    unsigned idx = 0;
    for (unsigned vertex = 0; vertex < 6; ++vertex) {
      if (vertex != e / 3 && vertex != 3 + e % 3)
        v->trimBox[e][vertex] =
            cc_conjunct(logic_and_right(logic_and_right(row)), idx++, 4);
      Theorem def = set_disjoint_definition(v->t.trace[e], v->t.open[vertex]);
      Symbol all = get_thm(def)->f, z = fol_witness(all, false),
             h = term(boolean.And, g, set_in(z, v->t.trace[e])),
             bad = term(boolean.And, h, set_in(z, v->t.open[vertex]));
      Theorem trim = logic_extract(bad, set_in(z, v->t.trace[e])),
              open = logic_and_right(logic_assume(bad)),
              box = topology_subset_member(
                  z, v->t.open[vertex], v->t.box[vertex],
                  logic_weaken(bad, v->openBox[vertex]), open),
              no;
      if (v->trimBox[e][vertex])
        no = logic_contradiction(
            box,
            set_disjoint_member(v->t.trace[e], v->t.box[vertex], z,
                                logic_weaken(bad, v->trimBox[e][vertex]), trim),
            boolean.False);
      else {
        unsigned k = 2 * e + (vertex >= 3);
        Theorem eq = nw_trim_box_point(v, e, vertex, z, trim, box),
                hit = et_member_value(open, eq, v->t.open[vertex]);
        no = logic_contradiction(hit, logic_weaken(bad, v->contactBoundary[k]),
                                 boolean.False);
      }
      v->trimOpen[e][vertex] = fol_rewrite_reverse(
          fol_all_intro(all,
                        logic_curry(topology_negate_after_contradiction(no))),
          def);
      Theorem rev =
          fol_rewrite(v->trimOpen[e][vertex],
                      set_disjoint_symmetric(v->t.trace[e], v->t.open[vertex]));
      v->trimVertex[e][vertex] =
          set_disjoint_member(v->t.open[vertex], v->t.trace[e],
                              v->t.point[vertex], rev, v->centerOpen[vertex]);
    }
  }
}
static Theorem nw_connector_endpoint(Network *v, unsigned k) {
  Theorem end = logic_and_right(logic_from_truth(
      v->g,
      topology_truth("curve-endpoints", v->t.connector[k], v->t.connector[k])));
  return et_member_value(end, v->endC[k], v->t.connector_trace[k]);
}
static Theorem nw_leaf_disjoint(Network *v, unsigned a, unsigned b) {
  if (v->leafDisjoint[a][b])
    return v->leafDisjoint[a][b];
  Symbol A = nw_leaf(v, a), B = nw_leaf(v, b), g = v->g;
  Theorem result;
  if (a > b)
    return v->leafDisjoint[a][b] = fol_rewrite(nw_leaf_disjoint(v, b, a),
                                               set_disjoint_symmetric(B, A));
  if (a >= 9) {
    unsigned k = a - 9, l = b - 9, i = nw_vertex(k), j = nw_vertex(l);
    if (i != j)
      result = nw_sub_disjoint(v->t.box[i], v->t.box[j], A, B, v->boxes[i][j],
                               v->cBox[k], v->cBox[l]);
    else
      result = nw_disjoint_excluding_point(A, B, v->t.point[i],
                                           nw_piece_bound(v, k, l, true, true),
                                           v->cCenter[l]);
  } else if (b >= 9) {
    unsigned k = b - 9, vertex = nw_vertex(k);
    if (vertex != a / 3 && vertex != 3 + a % 3)
      result = bool_implication_transitive(
          bool_implications_conjoin(v->trimBox[a][vertex], v->cBox[k]),
          set_disjoint_subset(A, v->t.box[vertex], B));
    else {
      unsigned own = 2 * a + (vertex >= 3);
      Theorem dis = nw_leaf_disjoint(v, 9 + own, b),
              def = set_disjoint_definition(A, B);
      Symbol all = get_thm(def)->f, z = fol_witness(all, false),
             h = term(boolean.And, g, set_in(z, A)),
             bad = term(boolean.And, h, set_in(z, B));
      Theorem ma = logic_extract(bad, set_in(z, A)),
              mb = logic_and_right(logic_assume(bad)),
              box = topology_subset_member(z, B, v->t.box[vertex],
                                           logic_weaken(bad, v->cBox[k]), mb),
              equal = nw_trim_box_point(v, a, vertex, z, ma, box),
              ownMember = et_member_value(
                  logic_weaken(bad, nw_connector_endpoint(v, own)),
                  logic_eq_symmetry(equal), v->t.connector_trace[own]),
              no = set_disjoint_member(v->t.connector_trace[own], B, z,
                                       logic_weaken(bad, dis), ownMember);
      result = fol_rewrite_reverse(
          fol_all_intro(all, logic_curry(topology_negate_after_contradiction(
                                 logic_contradiction(mb, no, boolean.False)))),
          def);
    }
  } else {
    Theorem def = set_disjoint_definition(A, B);
    Symbol all = get_thm(def)->f, z = fol_witness(all, false),
           h = term(boolean.And, g, set_in(z, A)),
           bad = term(boolean.And, h, set_in(z, B));
    Theorem ma = logic_extract(bad, set_in(z, A)),
            mb = logic_and_right(logic_assume(bad)),
            oa = topology_subset_member(z, A, v->embedding.paths[a].trace,
                                        logic_weaken(bad, v->trimSub[a]), ma),
            ob = topology_subset_member(z, B, v->embedding.paths[b].trace,
                                        logic_weaken(bad, v->trimSub[b]), mb);
    unsigned shared = 0, n = 0;
    if (a / 3 == b / 3) {
      shared = a / 3;
      n = 1;
    } else if (a % 3 == b % 3) {
      shared = 3 + a % 3;
      n = 1;
    }
    Theorem hit = em_contact(&v->embedding, &v->embedding.paths[a],
                             &v->embedding.paths[b], z, oa, ob, &shared, n),
            no;
    if (!n)
      no = fol_rewrite(hit, set_empty(z));
    else {
      Theorem eq =
          fol_rewrite(hit, set_singleton_membership(z, v->t.point[shared]));
      no = logic_contradiction(et_member_value(ma, eq, A),
                               logic_weaken(bad, v->trimVertex[a][shared]),
                               boolean.False);
    }
    result = fol_rewrite_reverse(
        fol_all_intro(all,
                      logic_curry(topology_negate_after_contradiction(no))),
        def);
  }
  return v->leafDisjoint[a][b] = result;
}
static Theorem nw_connector_prefix(Network *v, unsigned k, unsigned l) {
  if (v->cpDisjoint[k][l])
    return v->cpDisjoint[k][l];
  unsigned a = nw_vertex(k), b = nw_vertex(l);
  Symbol c = v->t.connector_trace[k], p = v->t.prefix_trace[l];
  Theorem result;
  if (a != b)
    result = nw_sub_disjoint(v->t.box[a], v->t.box[b], c, p, v->boxes[a][b],
                             v->cBox[k], v->pBox[l]);
  else {
    Theorem reverse = nw_disjoint_excluding_point(
        p, c, v->t.point[a], nw_piece_bound(v, l, k, false, true),
        v->cCenter[k]);
    result = fol_rewrite(reverse, set_disjoint_symmetric(p, c));
  }
  return v->cpDisjoint[k][l] = result;
}
static Theorem nw_trim_prefix(Network *v, unsigned e, unsigned k) {
  unsigned vertex = nw_vertex(k);
  return bool_implication_transitive(
      bool_implications_conjoin(v->trimOpen[e][vertex], v->pOpen[k]),
      set_disjoint_subset(v->t.trace[e], v->t.open[vertex],
                          v->t.prefix_trace[k]));
}
static Theorem nw_connector_vertex(Network *v, unsigned k, unsigned vertex) {
  unsigned own = nw_vertex(k);
  if (own == vertex)
    return v->cCenter[k];
  Symbol c = v->t.connector_trace[k];
  Theorem d = bool_implication_transitive(
      bool_implications_conjoin(v->boxes[vertex][own], v->cBox[k]),
      set_disjoint_subset(v->t.box[vertex], v->t.box[own], c));
  return set_disjoint_member(v->t.box[vertex], c, v->t.point[vertex], d,
                             v->centerBox[vertex]);
}
