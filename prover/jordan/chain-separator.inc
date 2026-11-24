/* Small Boolean reductions keep the graph argument outside definitions. */
static Theorem chain_boolean_equal(Theorem condition, Symbol a, Symbol b,
                                   size_t n, const Symbol *atoms) {
  Symbol g = get_thm(condition)->x, c = get_thm(condition)->y;
  Theorem ways[2];
  Symbol sides[] = {a, b};
  for (unsigned i = 0; i < 2; ++i)
    ways[i] = logic_apply(
        logic_from_truth(g, boolean_tautology(term(boolean.Impl, c,
                                                   term(boolean.Impl, sides[i],
                                                        sides[1 - i])),
                                              n, atoms)),
        condition);
  return logic_equivalence(ways[0], ways[1]);
}
static Theorem chain_endpoint_vertex(Symbol edge, Symbol G, Symbol E,
                                     bool right, Theorem valid,
                                     Theorem member) {
  Symbol p = unary(right ? boolean.P1 : boolean.P0, edge),
         axis = term(require_axis_trace(topology_state),
                     unary(boolean.P0, edge), unary(boolean.P1, edge));
  Theorem vertices = topology_implication("grid-edge-vertices", edge, G, valid),
          ends = topology_implication("grid-edge-endpoints", edge, G, valid),
          v = right ? logic_and_right(vertices) : logic_and_left(vertices),
          on = right ? logic_and_right(ends) : logic_and_left(ends);
  return fol_rewrite_reverse(
      bool_implications_conjoin(
          v,
          ear_into_support(p, axis, E, on, ear_match(member, set_in(axis, E)))),
      topology_opened(require_grid_family_vertex(topology_state), p,
                      term(boolean.Pair, E, G)));
}
static Theorem chain_vertex_support(Symbol p, Symbol E, Symbol G, Theorem v) {
  return logic_and_right(
      fol_rewrite(ear_match(v, family_vertex(p, E, G)),
                  topology_opened(require_grid_family_vertex(topology_state), p,
                                  term(boolean.Pair, E, G))));
}
static Theorem chain_index_member(Symbol c, Symbol k, Theorem bound) {
  Symbol g = get_thm(bound)->x,
         t = term(require_polygon_edge_trace(topology_state), c, k);
  Theorem def = topology_opened(require_polygon_edge_set(topology_state), c, c);
  ThmBody im = topology_application(get_thm(def)->f, sets.Image);
  Theorem member = set_image_membership(t, im.x, im.y),
          ex = fol_exists_intro(
              get_thm(member)->f, k,
              bool_implications_conjoin(ear_match(bound, set_in(k, im.x)),
                                        same_under(g, t)));
  return fol_rewrite_reverse(fol_rewrite_reverse(ex, member),
                             proof_congruence(sets.In, proof_refl(t), def));
}
/* On the left support the auxiliary cut agrees with S (or its negation). */
static Theorem chain_cut_on(Symbol p, Symbol L, Symbol S, bool negative,
                            Theorem on) {
  Symbol l = set_in(p, L), s = set_in(p, S),
         target = negative ? unary(boolean.Not, s) : s;
  Theorem shape = negative ? set_difference_membership(p, L, S)
                           : set_intersection_membership(p, L, S);
  Theorem reduced =
      chain_boolean_equal(on, get_thm(shape)->f, target, 2, (Symbol[]){l, s});
  return topology_equal_chain(topology_exact_under(get_thm(on)->x, shape),
                              reduced);
}
static Theorem chain_cut_off(Symbol p, Symbol L, Symbol S, bool negative,
                             Theorem off) {
  Symbol l = set_in(p, L), s = set_in(p, S);
  Theorem shape = negative ? set_difference_membership(p, L, S)
                           : set_intersection_membership(p, L, S);
  Theorem reduced = chain_boolean_equal(off, get_thm(shape)->f, boolean.False,
                                        2, (Symbol[]){l, s});
  return topology_equal_chain(topology_exact_under(get_thm(off)->x, shape),
                              reduced);
}
PROFILE_STATIC_PROOF(grid_cycle_separator_contacts, (void), ()) {
  const char *deps[] = {"grid-cycle-single-cut-impossible",
                        "grid-edge-label-congruence",
                        "grid-polygon-indexed-edges", "grid-edge-endpoints",
                        "grid-edge-vertices"};
  for (unsigned i = 0; i < sizeof(deps) / sizeof(*deps); ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  SurroundScopes scopes;
  surround_scopes(&scopes);
  FolFold localFolds[2];
  FolOperator localOps[] = {{require_polygon_edge_trace(topology_state), 0, 2},
                            {require_polygon_edge(topology_state), 0, 2}};
  fol_operators_begin(localFolds, 2, localOps);
  ThmBody law = conn_law("grid-cycle-separator-contacts");
  Symbol g = law.x, c = boolean.P0, mark = boolean.P1, G = unary(boolean.P0, Y),
         r = unary(boolean.P1, Y), L = unary(boolean.P0, r),
         r1 = unary(boolean.P1, r), B = unary(boolean.P0, r1),
         r2 = unary(boolean.P1, r1), R = unary(boolean.P0, r2),
         r3 = unary(boolean.P1, r2), f = unary(boolean.P0, r3),
         S = unary(boolean.P1, r3), axis = require_axis_trace(topology_state),
         e = term(axis, unary(boolean.P0, mark), unary(boolean.P1, mark)),
         F = unary(require_polygon_edge_set(topology_state), c),
         supportL = set_bigunion(L), supportR = set_bigunion(R),
         whole = set_union2(L, set_union2(B, R)),
         dom = unary(require_natural_successor(topology_state),
                     topology_walk_count(c));
  Theorem rest = logic_assume(g), facts[9];
  for (unsigned i = 0; i < 8; ++i) {
    facts[i] = logic_and_left(rest);
    rest = logic_and_right(rest);
  }
  facts[8] = rest;
  /* polygon, containment, disjoint supports, marked grid edge, e in L,
   * e in F, f in R, marked label change, retained-label equality. */
  Theorem indexed = topology_implication("grid-polygon-indexed-edges", c, G,
                                         facts[0]),
          answers[2];
  ThmBody goals = topology_application(law.y, boolean.And);
  Symbol exs[] = {goals.x, goals.y};
  for (unsigned negative = 0; negative < 2; ++negative) {
    Symbol Q = negative ? set_difference(supportL, S)
                        : set_intersect2(supportL, S),
           no = unary(boolean.Not, exs[negative]), h = term(boolean.And, g, no),
           param = term(boolean.Pair, G, term(boolean.Pair, Q, e));
    Theorem cutLaw = proof_equation(proof_instantiate(
        require_topology_theorem(
            topology_state,
            jordan_challenge("grid-cycle-single-cut-impossible")),
        c, param));
    cutLaw = topology_chain(
        cutLaw,
        topology_opened(
            definition_require(
                topology_state,
                &jordan_challenge("grid-cycle-single-cut-impossible")->recipe),
            c, param));
    ThmBody target = topology_application(get_thm(cutLaw)->f, boolean.Impl),
            tail = topology_application(target.x, boolean.And),
            tail2 = topology_application(tail.y, boolean.And);
    Symbol all = tail2.y, k = fol_witness(all, false);
    ThmBody at = topology_application(
        get_thm(fol_evaluate(k, fol_body(all, false)))->f, boolean.Impl);
    Symbol local = term(boolean.And, h, at.x),
           pair = term(require_polygon_edge(topology_state), c, k),
           pts[] = {unary(boolean.P0, pair), unary(boolean.P1, pair)},
           t = term(axis, pts[0], pts[1]),
           tk = term(require_polygon_edge_trace(topology_state), c, k),
           isE = eq_value(tk, e);
    Theorem bound =
                ear_match(logic_and_right(logic_assume(local)), set_in(k, dom)),
            edge = fol_apply_bounded(
                fol_all_eliminate(logic_weaken(local, indexed), k), bound,
                NULL),
            inF = chain_index_member(c, k, bound);
    Theorem traceShape = topology_polygon_trace_as_axis(c, k);
    inF =
        fol_rewrite(inF, proof_congruence(sets.In, traceShape, proof_refl(F)));
    Theorem branches[2];
    for (unsigned unequal = 0; unequal < 2; ++unequal) {
      Symbol branch =
          term(boolean.And, local, unequal ? unary(boolean.Not, isE) : isE);
      Theorem relation = logic_and_right(logic_assume(branch));
      if (!unequal) {
        Theorem axisRelation = fol_rewrite(
                    relation, proof_congruence(equality_axioms.Eq, traceShape,
                                               proof_refl(e))),
                inL = ear_member_move(logic_weaken(branch, facts[4]),
                                      logic_eq_symmetry(axisRelation), L),
                on[2];
        for (unsigned j = 0; j < 2; ++j) {
          Theorem v = chain_endpoint_vertex(pair, G, L, j,
                                            logic_weaken(branch, edge), inL);
          on[j] = chain_cut_on(pts[j], supportL, S, negative,
                               chain_vertex_support(pts[j], L, G, v));
        }
        Theorem change = topology_implication(
                    "grid-edge-label-congruence",
                    term(boolean.Pair, pair, mark), term(boolean.Pair, G, S),
                    bool_implications_conjoin(
                        bool_implications_conjoin(
                            logic_weaken(branch, edge),
                            logic_weaken(branch, facts[3])),
                        axisRelation)),
                toggle = ear_rewrite(logic_weaken(branch, facts[7]),
                                     logic_eq_symmetry(change));
        Symbol a = set_in(pts[0], S), b = set_in(pts[1], S),
               d = term(require_xor(topology_state),
                        negative ? unary(boolean.Not, a) : a,
                        negative ? unary(boolean.Not, b) : b);
        Theorem yes =
            chain_boolean_equal(toggle, d, boolean.True, 2, (Symbol[]){a, b});
        yes = topology_equal_chain(
            logic_eq_congruence(require_xor(topology_state), on[0], on[1]),
            yes);
        Theorem eqYes =
            chain_boolean_equal(relation, isE, boolean.True, 1, &isE);
        branches[unequal] = topology_equal_chain(yes, logic_eq_symmetry(eqYes));
      } else {
        Theorem contained = topology_subset_member(
                    t, F, whole, logic_weaken(branch, facts[1]),
                    logic_weaken(branch, inF)),
                cases = fol_rewrite(
                    contained, set_union2_membership(t, L, set_union2(B, R)));
        Symbol families[] = {L, B, R};
        Theorem choices[3];
        for (unsigned family = 0; family < 3; ++family) {
          Symbol outer = family ? term(boolean.And, branch,
                                       set_in(t, set_union2(B, R)))
                                : branch,
                 subguard =
                     term(boolean.And, outer, set_in(t, families[family]));
          Theorem member = logic_and_right(logic_assume(subguard)), endpoint[2];
          for (unsigned j = 0; j < 2; ++j) {
            Theorem vertex = chain_endpoint_vertex(pair, G, families[family], j,
                                                   logic_weaken(subguard, edge),
                                                   member),
                    on = chain_vertex_support(pts[j], families[family], G,
                                              vertex);
            if (family == 0)
              endpoint[j] = chain_cut_on(pts[j], supportL, S, negative, on);
            else if (family == 2) {
              Theorem reversed = fol_rewrite(
                          logic_weaken(subguard, facts[2]),
                          set_disjoint_symmetric(supportL, supportR)),
                      off = set_disjoint_member(supportR, supportL, pts[j],
                                                reversed, on);
              endpoint[j] = chain_cut_off(pts[j], supportL, S, negative, off);
            } else {
              Symbol wanted = negative ? unary(boolean.Not, set_in(pts[j], S))
                                       : set_in(pts[j], S),
                     bad = term(boolean.And, subguard, wanted);
              Theorem fv = chain_endpoint_vertex(pair, G, F, j,
                                                 logic_weaken(bad, edge),
                                                 logic_weaken(bad, inF)),
                      exists = fol_exists_intro(
                          exs[negative], pts[j],
                          bool_implications_conjoin(
                              bool_implications_conjoin(
                                  fv, logic_weaken(bad, vertex)),
                              logic_and_right(logic_assume(bad)))),
                      off =
                          topology_negate_after_contradiction(ear_contradiction(
                              exists,
                              logic_weaken(bad,
                                           logic_and_right(logic_assume(h))),
                              boolean.False));
              Theorem shape =
                  negative ? set_difference_membership(pts[j], supportL, S)
                           : set_intersection_membership(pts[j], supportL, S);
              Symbol atoms[] = {set_in(pts[j], supportL), set_in(pts[j], S)};
              endpoint[j] = topology_equal_chain(
                  topology_exact_under(subguard, shape),
                  chain_boolean_equal(off, get_thm(shape)->f, boolean.False, 2,
                                      atoms));
            }
          }
          Theorem reduced = logic_eq_congruence(require_xor(topology_state),
                                                endpoint[0], endpoint[1]);
          if (family == 0) {
            Symbol eqf = eq_value(tk, f),
                   bad = term(boolean.And, subguard, eqf);
            Theorem tf = ear_member_move(
                        logic_weaken(bad, facts[6]),
                        logic_eq_symmetry(fol_rewrite(
                            logic_and_right(logic_assume(bad)),
                            proof_congruence(equality_axioms.Eq, traceShape,
                                             proof_refl(f)))),
                        R),
                    vl = chain_endpoint_vertex(pair, G, L, false,
                                               logic_weaken(bad, edge),
                                               logic_weaken(bad, member)),
                    vr = chain_endpoint_vertex(pair, G, R, false,
                                               logic_weaken(bad, edge), tf),
                    absent = set_disjoint_member(
                        supportL, supportR, pts[0], logic_weaken(bad, facts[2]),
                        chain_vertex_support(pts[0], L, G, vl)),
                    notf =
                        topology_negate_after_contradiction(ear_contradiction(
                            chain_vertex_support(pts[0], R, G, vr), absent,
                            boolean.False));
            Theorem same = fol_apply_bounded(
                fol_all_eliminate(logic_weaken(subguard, facts[8]), k),
                bool_implications_conjoin(
                    logic_weaken(subguard, bound),
                    bool_implications_conjoin(logic_weaken(subguard, relation),
                                              notf)),
                NULL);
            if (negative)
              same = logic_eq_congruence(boolean.Not, same, same);
            Symbol left = negative ? unary(boolean.Not, set_in(pts[0], S))
                                   : set_in(pts[0], S),
                   right = negative ? unary(boolean.Not, set_in(pts[1], S))
                                    : set_in(pts[1], S);
            Theorem both = logic_eq_congruence(require_xor(topology_state),
                                               same_under(subguard, left),
                                               logic_eq_symmetry(same));
            both = topology_equal_chain(
                both,
                topology_exact_under(
                    subguard, boolean_equation(
                                  term(require_xor(topology_state), left, left),
                                  boolean.False, 1, &left)));
            reduced = topology_equal_chain(reduced, both);
            (void)right;
          } else
            reduced = topology_equal_chain(
                reduced,
                topology_exact_under(
                    subguard,
                    bool_evaluate(term(require_xor(topology_state),
                                       boolean.False, boolean.False))));
          Theorem noEq = chain_boolean_equal(logic_weaken(subguard, relation),
                                             isE, boolean.False, 1, &isE);
          choices[family] =
              topology_equal_chain(reduced, logic_eq_symmetry(noEq));
          choices[family] = ear_match(choices[family], at.y);
        }
        Symbol unionGuard =
            term(boolean.And, branch, set_in(t, set_union2(B, R)));
        Theorem others = fol_rewrite(logic_and_right(logic_assume(unionGuard)),
                                     set_union2_membership(t, B, R));
        branches[unequal] = logic_or_cases(
            cases, choices[0], logic_or_cases(others, choices[1], choices[2]));
      }
      branches[unequal] = ear_match(branches[unequal], at.y);
    }
    Theorem result = logic_or_cases(
                logic_from_truth(local, proof_symm(bool_or_complement(isE))),
                branches[0], branches[1]),
            every = fol_all_intro(all, logic_curry(result)),
            prem = bool_implications_conjoin(
                logic_weaken(h, facts[0]),
                bool_implications_conjoin(logic_weaken(h, facts[5]), every)),
            absurd = fol_apply_bounded(logic_from_truth(h, cutLaw), prem, NULL),
            doubleNot = topology_negate_after_contradiction(absurd);
    answers[negative] = fol_rewrite(
        doubleNot,
        boolean_equation(unary(boolean.Not, unary(boolean.Not, exs[negative])),
                         exs[negative], 1, exs + negative));
  }
  Theorem result = bool_implications_conjoin(answers[0], answers[1]);
  fol_operators_end(localFolds, 2);
  surround_end(&scopes);
  return result;
}
static Theorem chain_vertex_complex(Symbol p, Symbol E, Symbol G,
                                    Theorem vertex) {
  Theorem v = logic_and_left(
      fol_rewrite(ear_match(vertex, family_vertex(p, E, G)),
                  topology_opened(require_grid_family_vertex(topology_state), p,
                                  term(boolean.Pair, E, G))));
  return logic_and_left(fol_rewrite(
      v, topology_opened(require_grid_vertex(topology_state), p, G)));
}
PROFILE_STATIC_PROOF(grid_cycle_separated_bridge, (void), ()) {
  const char *deps[] = {"grid-cycle-separator-contacts",
                        "grid-cycle-two-edge-cut",
                        "grid-joined-class-transport",
                        "grid-family-joined-reflexive",
                        "grid-family-edge-joined",
                        "grid-two-connected-joined",
                        "grid-polygon-indexed-edges",
                        "grid-edge-endpoints",
                        "grid-edge-vertices"};
  for (unsigned i = 0; i < sizeof(deps) / sizeof(*deps); ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  SurroundScopes scopes;
  surround_scopes(&scopes);
  FolFold folds[5];
  FolOperator ops[] = {{require_grid_family_joined(topology_state), 0, 2},
                       {require_grid_joined_class(topology_state), 0, 2},
                       {require_grid_component_bridge(topology_state), 0, 2},
                       {require_polygon_edge(topology_state), 0, 2},
                       {require_polygon_edge_trace(topology_state), 0, 2}};
  fol_operators_begin(folds, 5, ops);
  ThmBody law = conn_law("grid-cycle-separated-bridge");
  Symbol g = law.x, c = boolean.P0, mark = boolean.P1,
         u = unary(boolean.P0, mark), v = unary(boolean.P1, mark),
         G = unary(boolean.P0, Y), r = unary(boolean.P1, Y),
         L = unary(boolean.P0, r), r1 = unary(boolean.P1, r),
         B = unary(boolean.P0, r1), r2 = unary(boolean.P1, r1),
         R = unary(boolean.P0, r2), f = unary(boolean.P1, r2),
         axis = require_axis_trace(topology_state), e = term(axis, u, v),
         F = unary(require_polygon_edge_set(topology_state), c),
         H = set_difference(F, set_upair(e, f)),
         envH = term(boolean.Pair, H, G),
         S = term(require_grid_joined_class(topology_state), u, envH),
         envB = term(boolean.Pair, B, G),
         data = term(boolean.Pair, B,
                     term(boolean.Pair, F, term(boolean.Pair, G, H)));
  Theorem rest = logic_assume(g), facts[8];
  for (unsigned i = 0; i < 7; ++i) {
    facts[i] = logic_and_left(rest);
    rest = logic_and_right(rest);
  }
  facts[7] = rest;
  /* polygon, conn B, containment, disjoint, marked edge,
   * (e in F,e in L), (f in F,f in R), (e not B,f not B). */
  Theorem uL = chain_endpoint_vertex(mark, G, L, false, facts[4],
                                     logic_and_right(facts[5])),
          uC = chain_vertex_complex(u, L, G, uL);
  Symbol bad = term(boolean.And, g, eq_value(e, f));
  Theorem inR = ear_member_move(
              logic_weaken(bad, logic_and_right(facts[6])),
              logic_eq_symmetry(logic_and_right(logic_assume(bad))), R),
          uR = chain_endpoint_vertex(mark, G, R, false,
                                     logic_weaken(bad, facts[4]), inR),
          off = set_disjoint_member(
              set_bigunion(L), set_bigunion(R), u, logic_weaken(bad, facts[3]),
              chain_vertex_support(u, L, G, logic_weaken(bad, uL))),
          different = topology_negate_after_contradiction(ear_contradiction(
              chain_vertex_support(u, R, G, uR), off, boolean.False));
  Theorem separated = topology_implication(
              "grid-cycle-two-edge-cut",
              term(boolean.Pair, c, term(boolean.Pair, u, v)),
              term(boolean.Pair, G, f),
              bool_implications_conjoin(
                  facts[0],
                  bool_implications_conjoin(
                      ear_edge_pair(mark, G, facts[4]),
                      bool_implications_conjoin(
                          logic_and_left(facts[5]),
                          bool_implications_conjoin(logic_and_left(facts[6]),
                                                    different))))),
          self =
              topology_implication("grid-family-joined-reflexive", u, envH, uC),
          inS = fol_rewrite_reverse(bool_implications_conjoin(uC, self),
                                    chain_class_member(u, envH, u));
  bad = term(boolean.And, g, set_in(v, S));
  Theorem vMember = fol_rewrite(logic_and_right(logic_assume(bad)),
                                chain_class_member(u, envH, v)),
          notS = topology_negate_after_contradiction(
              ear_contradiction(logic_and_right(vMember),
                                logic_weaken(bad, separated), boolean.False));
  Symbol atoms[] = {set_in(u, S), set_in(v, S)},
         toggle = term(require_xor(topology_state), atoms[0], atoms[1]);
  Theorem changed = logic_apply(
      logic_from_truth(
          g, boolean_tautology(
                 term(boolean.Impl,
                      term(boolean.And, atoms[0], unary(boolean.Not, atoms[1])),
                      toggle),
                 2, atoms)),
      bool_implications_conjoin(inS, notS));
  Symbol param =
             term(boolean.Pair, G,
                  term(boolean.Pair, L,
                       term(boolean.Pair, B,
                            term(boolean.Pair, R, term(boolean.Pair, f, S))))),
         challenge = definition_require(
             topology_state,
             &jordan_challenge("grid-cycle-separator-contacts")->recipe);
  ThmBody contactLaw = topology_application(
      get_thm(topology_opened(challenge, X, param))->f, boolean.Impl);
  Symbol all = contactLaw.x;
  for (unsigned i = 0; i < 8; ++i)
    all = topology_application(all, boolean.And).y;
  Symbol k = fol_witness(all, false);
  ThmBody at = topology_application(
      get_thm(fol_evaluate(k, fol_body(all, false)))->f, boolean.Impl);
  Symbol local = term(boolean.And, g, at.x),
         pair = term(require_polygon_edge(topology_state), c, k),
         a = unary(boolean.P0, pair), b = unary(boolean.P1, pair),
         t = term(axis, a, b);
  Theorem given = logic_and_right(logic_assume(local)),
          bound = logic_and_left(given), neqs = logic_and_right(given),
          indexed = topology_implication("grid-polygon-indexed-edges", c, G,
                                         logic_weaken(local, facts[0])),
          edge = fol_apply_bounded(fol_all_eliminate(indexed, k), bound, NULL),
          traceShape = topology_polygon_trace_as_axis(c, k),
          tf = chain_index_member(c, k, bound);
  tf = fol_rewrite(tf, proof_congruence(sets.In, traceShape, proof_refl(F)));
  Theorem ne[2];
  Symbol marks[] = {e, f};
  for (unsigned i = 0; i < 2; ++i)
    ne[i] = fol_rewrite(
        i ? logic_and_right(neqs) : logic_and_left(neqs),
        proof_diagonal_congruence(
            boolean.Not, proof_congruence(equality_axioms.Eq, traceShape,
                                          proof_refl(marks[i]))));
  Theorem notMarked = logic_apply(
      logic_from_truth(
          local, boolean_tautology(
                     term(boolean.Impl,
                          term(boolean.And, unary(boolean.Not, eq_value(t, e)),
                               unary(boolean.Not, eq_value(t, f))),
                          unary(boolean.Not, term(boolean.Or, eq_value(t, e),
                                                  eq_value(t, f)))),
                     2, (Symbol[]){eq_value(t, e), eq_value(t, f)})),
      bool_implications_conjoin(ne[0], ne[1]));
  notMarked = fol_rewrite_reverse(
      notMarked,
      proof_diagonal_congruence(boolean.Not, set_upair_membership(t, e, f)));
  Theorem inH = fol_rewrite_reverse(
              bool_implications_conjoin(tf, notMarked),
              set_difference_membership(t, F, set_upair(e, f))),
          joined = topology_implication("grid-family-edge-joined", pair, envH,
                                        bool_implications_conjoin(edge, inH)),
          ac = chain_vertex_complex(
              a, F, G, chain_endpoint_vertex(pair, G, F, false, edge, tf)),
          bc = chain_vertex_complex(
              b, F, G, chain_endpoint_vertex(pair, G, F, true, edge, tf)),
          transport = topology_implication(
              "grid-joined-class-transport", term(boolean.Pair, a, b),
              term(boolean.Pair, u, envH),
              bool_implications_conjoin(bool_implications_conjoin(ac, bc),
                                        joined)),
          every = fol_all_intro(all, logic_curry(ear_match(transport, at.y)));
  Theorem prem = bool_implications_conjoin(
              facts[0],
              bool_implications_conjoin(
                  facts[2],
                  bool_implications_conjoin(
                      facts[3],
                      bool_implications_conjoin(
                          facts[4], bool_implications_conjoin(
                                        logic_and_right(facts[5]),
                                        bool_implications_conjoin(
                                            logic_and_left(facts[5]),
                                            bool_implications_conjoin(
                                                logic_and_right(facts[6]),
                                                bool_implications_conjoin(
                                                    changed, every)))))))),
          contacts = topology_implication("grid-cycle-separator-contacts", X,
                                          param, prem),
          xs[] = {logic_and_left(contacts), logic_and_right(contacts)},
          atContact[2];
  Symbol points[2];
  for (unsigned i = 0; i < 2; ++i) {
    points[i] = fol_witness(get_thm(xs[i])->y, true);
    atContact[i] = fol_exists_eliminate(xs[i]);
  }
  Symbol p = points[0], q = points[1], pairPQ = term(boolean.Pair, p, q);
  Theorem pv = logic_and_left(atContact[0]), qv = logic_and_left(atContact[1]),
          pq = topology_implication(
              "grid-two-connected-joined", pairPQ, envB,
              bool_implications_conjoin(
                  facts[1], bool_implications_conjoin(logic_and_right(pv),
                                                      logic_and_right(qv))));
  bad = term(boolean.And, g, marked_join(p, q, envH));
  Theorem same = topology_implication(
              "grid-joined-class-transport", pairPQ,
              term(boolean.Pair, u, envH),
              bool_implications_conjoin(
                  bool_implications_conjoin(
                      chain_vertex_complex(
                          p, F, G, logic_weaken(bad, logic_and_left(pv))),
                      chain_vertex_complex(
                          q, F, G, logic_weaken(bad, logic_and_left(qv)))),
                  logic_and_right(logic_assume(bad)))),
          other = ear_rewrite(logic_weaken(bad, logic_and_right(atContact[0])),
                              same),
          apart = topology_negate_after_contradiction(ear_contradiction(
              other, logic_weaken(bad, logic_and_right(atContact[1])),
              boolean.False));
  Theorem walk = marked_join_open(p, q, envB, pq),
          simple = logic_and_left(walk);
  Symbol w = topology_application(get_thm(simple)->y,
                                  require_vertex_simple_walk(topology_state))
                 .x;
  rest = logic_and_right(walk);
  Theorem ends = logic_and_left(rest), edges = logic_and_right(rest),
          first = ear_rewrite(logic_and_left(pv),
                              topology_guarded_argument(
                                  require_grid_family_vertex(topology_state),
                                  logic_eq_symmetry(logic_and_left(ends)),
                                  term(boolean.Pair, F, G), false)),
          last = ear_rewrite(logic_and_left(qv),
                             topology_guarded_argument(
                                 require_grid_family_vertex(topology_state),
                                 logic_eq_symmetry(logic_and_right(ends)),
                                 term(boolean.Pair, F, G), false)),
          endsPair = logic_eq_congruence(boolean.Pair, logic_and_left(ends),
                                         logic_and_right(ends));
  apart = ear_not_rewrite(apart, topology_guarded_argument(
                                     require_grid_family_joined(topology_state),
                                     logic_eq_symmetry(endsPair), envH, false));
  Theorem candidate = marked_candidate_intro(w, data, simple, edges, first,
                                             last, apart),
          result = fol_exists_intro(law.y, w, candidate);
  fol_operators_end(folds, 5);
  surround_end(&scopes);
  return result;
}
