static Theorem primal_vacuous(Symbol all, Symbol g) {
  Symbol x = fol_witness(all,false), empty = set_in(x,boolean.False), h = both(g,empty);
  ThmBody shape = topology_application(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Theorem witness = logic_and_right(logic_assume(h));
  Theorem falsehood = fol_rewrite(witness,set_empty(x));
  Theorem truth = logic_from_truth(h,proof_symm(bool_evaluate(neg(boolean.False))));
  Theorem result = logic_contradiction(falsehood,truth,shape.y);
  return fol_all_intro(all,logic_curry(result));
}

static Theorem drawn_empty_primal_map(void) {
  DefinitionState *s = topology_state;
  require_topology_theorem(s,jordan_challenge("drawn-primal-map-from-incidence"));
  const char *names[] = {"map-empty-valid","map-euler-empty","map-planarity-euler","to-finite-map-identity"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(names[j]));
  FolOperator operators[] = {{require_simple_graph(s),0,1},{require_graph_edge_on(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_darts(s),0,1},{require_to_finite_map(s),0,1},
    {require_empty_finite_map(s),0,0},
    {require_drawn_darts(s),0,2},{require_drawn_primal_map(s),0,2},{require_map_planar(s),0,1},
    {require_map_euler_left(s),0,1},{require_map_euler_right(s),0,1},{require_finite_orbit(s),0,2},
    {require_graph_apply(s),0,2},{require_select(s),2,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  Symbol challenge = definition_require(s,&jordan_challenge("drawn-empty-primal-map")->recipe);
  Symbol target = get_thm(topology_opened(challenge,X,Y))->f;
  Symbol g = boolean.True, zero = boolean.False, emptyOp = require_empty_finite_map(s);
  Symbol map = unary(emptyOp,zero), graph = pair(X,zero), d = fst(map), v = X, blank = drawn_dart_set(v,zero);
  Theorem rawMap = topology_exact_under(g,topology_opened(emptyOp,zero,zero));
  Theorem carrierEmpty = topology_matched(fol_object_congruence(rawMap,fst(context.Bvar0)),eq_value(d,zero));
  Symbol x = set_subset_witness(blank,zero), h = both(g,set_in(x,blank));
  Theorem raw = fol_rewrite(logic_and_right(logic_assume(h)),drawn_dart_member(x,v,zero));
  Theorem impossible = fol_rewrite(logic_and_right(raw),set_empty(dart_edge(x)));
  Theorem no = fol_rewrite_reverse(impossible,set_empty(x));
  Theorem contained = set_subset_intro(blank,zero,logic_curry(no));
  Theorem other = logic_from_truth(g,proof_equation(set_empty_subset(blank)));
  Theorem eq = fol_rewrite(conjoin(other,contained),set_extensionality(zero,blank));
  Theorem carrier = topology_equal_chain(carrierEmpty,eq);
  Theorem opened = topology_opened(require_simple_graph(s),graph,graph);
  Theorem simple = fol_rewrite_reverse(primal_vacuous(get_thm(opened)->f,g),opened);
  Theorem valid = logic_from_truth(g,four_color_finitary_fact(s,"map-empty-valid",X,Y));
  Symbol row = cycle_incidence(d,fst(snd(map)),fst(snd(snd(map))),snd(snd(snd(map))));
  Theorem rows;
  {
    Symbol k = context.Bvar0;
    Symbol body = cycle_incidence(k,ctx_lift(fst(snd(map))),ctx_lift(fst(snd(snd(map)))),ctx_lift(snd(snd(snd(map)))));
    Theorem moved = fol_predicate_congruence(logic_eq_symmetry(carrierEmpty),body);
    Symbol emptyRows = cycle_incidence(zero,fst(snd(map)),fst(snd(snd(map))),snd(snd(snd(map))));
    rows = topology_matched(rewrite(primal_vacuous(emptyRows,g),moved),row);
  }
  Theorem primal = topology_implication("drawn-primal-map-from-incidence",graph,map,
      conjoin(simple,conjoin(valid,conjoin(carrier,rows))));
  Theorem normal = node_named_law("to-finite-map-identity",map,map,valid);
  Theorem normalDarts = primal_field(require_map_darts(s),fst(context.Bvar0),map,normal);
  Theorem scores = node_named_law("map-euler-empty",map,map,topology_equal_chain(normalDarts,carrierEmpty));
  Theorem equal = topology_equal_chain(logic_and_right(scores),logic_eq_symmetry(logic_and_left(scores)));
  Theorem planarity = logic_from_truth(g,four_color_finitary_fact(s,"map-planarity-euler",map,map));
  Theorem planar = rewrite(equal,logic_eq_symmetry(planarity));
  Theorem result = logic_close(topology_matched(conjoin(primal,planar),target));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  return result;
}

static Theorem primal_single_edge_connected(Symbol active, Symbol kept, Symbol edge, Symbol a, Symbol b,
                                             Theorem activePair, Theorem edgeEq, Theorem simple) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(simple)->x, graph = pair(active,kept), pairEnds = set_upair(a,b), op = require_graph_connected(s);
  Theorem def = topology_opened(op,graph,graph);
  Symbol all = get_thm(def)->f, z = fol_witness(all,false), u = fst(z), v = snd(z), test = eq_value(u,v);
  ThmBody row = topology_application(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x), same = both(h,test), apart = both(h,neg(test));
  Theorem points = topology_matched(logic_and_right(logic_assume(h)),both(set_in(u,active),set_in(v,active)));
  Theorem self = topology_implication("graph-component-self",graph,u,logic_and_left(points));
  Symbol comp = term(require_graph_vertex_component(s),graph,u);
  Theorem reaches = rewrite(logic_weaken(same,self),
      topology_guarded_argument(sets.In,logic_and_right(logic_assume(same)),comp,false));
  Theorem first = replace_set(u,logic_weaken(apart,logic_and_left(points)),logic_weaken(apart,activePair));
  Theorem second = replace_set(v,logic_weaken(apart,logic_and_right(points)),logic_weaken(apart,activePair));
  Symbol selected = set_upair(u,v);
  Theorem forward = apply(conjoin(first,second),set_upair_subset(u,v,pairEnds));
  Theorem backward = apply(conjoin(first,conjoin(second,logic_and_right(logic_assume(apart)))),set_upair_exhaust(a,b,u,v));
  Theorem equals = fol_rewrite(conjoin(forward,backward),set_extensionality(selected,pairEnds));
  Theorem alias = topology_equal_chain(equals,logic_eq_symmetry(logic_weaken(apart,edgeEq)));
  Theorem found = fol_rewrite_reverse(alias,set_singleton_membership(selected,edge));
  Theorem form = topology_implication("graph-component-closed",graph,u,logic_weaken(apart,simple));
  Theorem closure = fol_rewrite(logic_and_right(form),topology_opened(require_graph_closed_vertices(s),kept,comp));
  Theorem connected = guarded_all_at(closure,pair(u,v),conjoin(found,logic_weaken(apart,self)));
  Theorem cases = logic_from_truth(h,proof_symm(bool_or_complement(test)));
  Theorem result = fol_all_intro(all,logic_curry(logic_or_cases(cases,reaches,topology_matched(connected,row.y))));
  return fol_rewrite_reverse(result,def);
}

static Theorem drawn_single_edge_primal_map(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"single-drawn-edge-map","graph-active-edge-subgraph","graph-component-self",
    "graph-component-closed","drawn-primal-map-from-incidence","drawn-primal-map-euler"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_topology_theorem(s,jordan_challenge(names[j]));
  const char *mapLaws[] = {"orbit-equal","orbit-fixed-singleton","permutation-closed-carrier"};
  for (unsigned j = 0; j < sizeof mapLaws / sizeof *mapLaws; ++j)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(mapLaws[j]));
  const char *cardinals[] = {"finite-singleton","cardinality-singleton","finite-cardinality","finite-insert"};
  for (unsigned j = 0; j < sizeof cardinals / sizeof *cardinals; ++j)
    require_cardinal_theorem(s,cardinal_challenge(cardinals[j]));
  require_set_theory_theorem(s,set_theory_challenge("singleton-union"));
  FolOperator operators[] = {{require_simple_graph(s),0,1},{require_graph_edge_on(s),0,2},
    {require_graph_connected(s),0,1},{require_graph_vertex_component(s),0,2},{require_graph_closed_vertices(s),0,2},
    {require_drawn_darts(s),0,2},{require_drawn_primal_map(s),0,2},{require_map_planar(s),0,1},
    {require_finite(s),0,1},{require_is_finite_map(s),0,1},{require_permutation_on(s),0,2},{require_closed_under(s),0,2},
    {require_graph_apply(s),0,2},{require_select(s),2,2},{require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},
    {require_natural(s),0,1},{require_successor(s),0,1},{require_integer_add(s),0,2},
    {require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},{sets.Image,2,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-single-edge-primal-map");
  Symbol g = statement.x, edge = Y, kept = set_singleton(edge), graph = X, block = pair(fst(graph),kept);
  Symbol active = set_bigunion(kept), add = require_integer_add(s), nc = require_nat_cardinality(s);
  Theorem input = logic_assume(g), simple = logic_and_left(input), original = logic_and_right(input);
  Theorem endpoint = primal_edge_endpoints(graph,edge,original,simple);
  Symbol w = fol_witness(get_thm(endpoint)->y,true), a = fst(w), b = snd(w), ab = pair(a,b), ba = pair(b,a);
  Theorem evidence = fol_exists_eliminate(endpoint), fields = logic_and_right(evidence);
  Theorem distinct = logic_and_left(fields), edgeEq = logic_and_right(fields);
  Theorem found = topology_implication("single-drawn-edge-map",a,b,distinct);
  Symbol rotation = fol_witness(get_thm(found)->y,true), e = fst(rotation), n = snd(rotation), d = set_upair(ab,ba);
  Symbol map = pair(d,pair(e,pair(n,e)));
  Theorem theorem = fol_exists_eliminate(found), properties = logic_and_right(theorem);
  Theorem moves = logic_and_right(properties), valid = logic_and_left(theorem);
  EarMap m = ear_map_view(map,valid);
  Theorem carrier = cycle_darts_of_edge(fst(graph),edge,a,b,edgeEq,logic_and_left(evidence),distinct);
  Theorem rows = cycle_edge_rows(&m,a,b,distinct,logic_and_left(properties),logic_and_left(moves));
  Theorem subset = apply(original,set_singleton_subset_member(edge,snd(graph)));
  Theorem restricted = primal_restricted_simple(graph,kept,simple,subset);
  Theorem primal = topology_implication("drawn-primal-map-from-incidence",block,map,
      conjoin(restricted,conjoin(valid,conjoin(carrier,rows))));
  Theorem support = logic_from_truth(g,topology_walk_set_truth("singleton-union",edge,edge));
  Theorem vertexPair = topology_equal_chain(support,edgeEq);
  Theorem activeTyped = topology_implication("graph-active-edge-subgraph",graph,kept,conjoin(simple,subset));
  Theorem connected = primal_single_edge_connected(active,kept,edge,a,b,vertexPair,edgeEq,logic_and_left(activeTyped));
  Theorem root = subarc_pair_member(ab,ab,ba,eq_under(g,ab),false);
  Theorem family = ear_single_face_family(&m,ab,root,logic_and_right(moves));
  Symbol x = context.Bvar0;
  Theorem vertices = topology_equal_chain(fol_object_congruence(vertexPair,unary(nc,x)),cycle_pair_count(a,b,distinct));
  Theorem faces = topology_equal_chain(fol_object_congruence(family,unary(nc,x)),cycle_singleton_count(d,g));
  Theorem edges = cycle_singleton_count(edge,g);
  Theorem left = fol_object_congruence(logic_eq_congruence(boolean.Pair,vertices,faces),term(add,fst(x),snd(x)));
  Theorem right = topology_guarded_argument(add,edges,sets.Two,false);
  Theorem arithmetic = topology_exact_under(g,integer_equation(s,"int-add-comm",sets.Two,boolean.True));
  Theorem count = topology_equal_chain(left,topology_equal_chain(arithmetic,logic_eq_symmetry(right)));
  Theorem nonempty = set_member_nonempty(d,ab,root);
  Theorem planar = topology_implication("drawn-primal-map-euler",block,map,
      conjoin(restricted,conjoin(primal,conjoin(connected,conjoin(nonempty,count)))));
  Theorem result = fol_exists_intro(statement.y,map,conjoin(primal,planar));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  return result;
}
