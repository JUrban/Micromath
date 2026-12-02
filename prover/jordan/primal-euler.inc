static Theorem primal_normal_count(Theorem carrier, Theorem step) {
  DefinitionState *s = topology_state;
  Symbol x = context.Bvar0;
  Theorem change = logic_eq_congruence(boolean.Pair,carrier,step);
  Symbol body = unary(require_nat_cardinality(s),term(require_orbit_family(s),fst(x),snd(x)));
  return fol_object_congruence(change,body);
}

static Theorem primal_twice(Symbol n, Symbol g) {
  DefinitionState *s = topology_state;
  Symbol x = context.Bvar0, one = boolean.True;
  Symbol mul = require_integer_mul(s), add = require_integer_add(s), succ = require_integer_successor(s);
  Symbol toInt = require_to_int(s);
  Theorem zeroNat = logic_from_truth(g,topology_walk_set_truth("nat-zero",boolean.False,boolean.False));
  Theorem nextNat = topology_walk_set_apply("nat-successor",boolean.False,boolean.False,zeroNat);
  Theorem oneNat = fol_rewrite(nextNat,proof_diagonal_congruence(require_natural(s),arithmetic_successor_zero(s)));
  const DefinitionChallenge *law = arithmetic_challenge("int-succ-natural");
  Symbol op = definition_require(s,&law->recipe);
  Theorem prop = topology_chain(proof_equation(require_arithmetic_theorem(s,law)),topology_opened(op,X,Y));
  Theorem successor = apply(oneNat,proof_template_instantiate(prop,one,one));
  Theorem intTwo = topology_equal_chain(successor,topology_exact_under(g,arithmetic_successor_one(s)));
  Theorem first = topology_guarded_argument(mul,logic_eq_symmetry(intTwo),n,true);
  Theorem second = topology_exact_under(g,integer_equation(s,"int-mul-succ-right",n,one));
  second = topology_matched(second,eq_value(term(mul,n,unary(succ,one)),term(add,term(mul,n,one),n)));
  Theorem unit = topology_exact_under(g,integer_equation(s,"int-mul-one",n,n));
  Theorem rawOne = topology_exact_under(g,arithmetic_successor_zero(s));
  Theorem canonical = topology_guarded_argument(mul,logic_eq_symmetry(rawOne),n,true);
  Theorem product = topology_equal_chain(canonical,unit);
  Theorem move = fol_object_congruence(product,term(add,x,ctx_lift(n)));
  Theorem normalized = topology_exact_under(g,integer_additive_equation(s,term(add,unary(toInt,n),n),term(add,n,n)));
  return topology_equal_chain(first,topology_equal_chain(second,topology_equal_chain(move,normalized)));
}

static Theorem drawn_primal_map_euler(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"drawn-primal-map-orbit-counts","drawn-primal-map-connected"};
  const char *mapLaws[] = {"map-plain-edge-count","map-planarity-euler","to-finite-map-identity"};
  const char *arith[] = {"int-succ-natural","int-mul-one","int-mul-succ-right","int-add-assoc","int-add-natural"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_topology_theorem(s,jordan_challenge(names[j]));
  for (unsigned j = 0; j < sizeof mapLaws / sizeof *mapLaws; ++j)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(mapLaws[j]));
  for (unsigned j = 0; j < sizeof arith / sizeof *arith; ++j)
    require_arithmetic_theorem(s,arithmetic_challenge(arith[j]));
  const char *cards[] = {"finite-singleton","finite-cardinality","cardinality-singleton"};
  for (unsigned j = 0; j < sizeof cards / sizeof *cards; ++j)
    require_cardinal_theorem(s,cardinal_challenge(cards[j]));
  require_set_theory_theorem(s,set_theory_challenge("nat-zero"));
  require_set_theory_theorem(s,set_theory_challenge("nat-successor"));
  FolOperator operators[] = {{require_simple_graph(s),0,1},{require_graph_connected(s),0,1},
    {require_drawn_primal_map(s),0,2},{require_is_finite_map(s),0,1},{require_map_plain(s),0,1},
    {require_to_finite_map(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_map_face(s),0,1},{require_map_components(s),0,1},{require_orbit_family(s),0,2},{require_map_planar(s),0,1},
    {require_map_euler_left(s),0,1},{require_map_euler_right(s),0,1},{require_nat_cardinality(s),0,1},
    {require_cardinality(s),0,1},{require_natural(s),0,1},{require_integer_add(s),0,2},{require_integer_mul(s),0,2},
    {require_integer_successor(s),0,1},{require_to_int(s),0,1},{require_successor(s),0,1}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-primal-map-euler");
  Symbol g = statement.x, map = Y, x = context.Bvar0, add = require_integer_add(s), nc = require_nat_cardinality(s);
  Symbol left = require_map_euler_left(s), right = require_map_euler_right(s);
  Symbol edgeCount = unary(nc,snd(X)), family = require_orbit_family(s), mul = require_integer_mul(s);
  Theorem input = logic_assume(g), tail = logic_and_right(input), more = logic_and_right(tail), rest = logic_and_right(more);
  Theorem simple = logic_and_left(input), primal = logic_and_left(tail), euler = logic_and_right(rest);
  Theorem opened = fol_rewrite(primal,topology_opened(require_drawn_primal_map(s),X,map));
  Theorem valid = logic_and_left(opened), plain = logic_and_left(logic_and_right(opened));
  Theorem count = topology_implication("drawn-primal-map-orbit-counts",X,map,conjoin(simple,primal));
  Theorem connected = logic_and_left(more), nonempty = logic_and_left(rest);
  Theorem oneComponent = topology_implication("drawn-primal-map-connected",X,map,
      conjoin(simple,conjoin(primal,conjoin(connected,nonempty))));
  Symbol rawDarts = fst(map), two = sets.Two;
  Theorem componentCount = fol_object_congruence(oneComponent,unary(nc,x));
  componentCount = topology_equal_chain(componentCount,cycle_singleton_count(rawDarts,g));
  Theorem normal = node_named_law("to-finite-map-identity",map,map,valid);
  Theorem darts = primal_field(require_map_darts(s),fst(x),map,normal);
  Theorem fields[] = {
    primal_field(require_map_edge(s),fst(snd(x)),map,normal),
    primal_field(require_map_node(s),fst(snd(snd(x))),map,normal),
    primal_field(require_map_face(s),snd(snd(snd(x))),map,normal)
  };
  Theorem edges = topology_equal_chain(primal_normal_count(darts,fields[0]),logic_and_left(count));
  Theorem nodes = topology_equal_chain(primal_normal_count(darts,fields[1]),logic_and_right(count));
  Theorem faces = primal_normal_count(darts,fields[2]);
  Theorem change = logic_eq_congruence(boolean.Pair,logic_eq_congruence(boolean.Pair,edges,nodes),faces);
  Symbol nested = term(add,term(add,fst(fst(x)),snd(fst(x))),snd(x));
  Theorem upper = topology_equal_chain(topology_exact_under(g,topology_opened(right,map,map)),fol_object_congruence(change,nested));
  Symbol rawFace = snd(snd(snd(map))), a = unary(nc,set_bigunion(snd(X))), f = unary(nc,term(family,rawDarts,rawFace));
  Theorem grouped = topology_exact_under(g,integer_equation(s,"int-add-assoc",pair(edgeCount,a),f));
  Theorem total = topology_guarded_argument(add,euler,edgeCount,true);
  upper = topology_equal_chain(upper,topology_equal_chain(grouped,total));
  Theorem copies = node_named_law("map-plain-edge-count",map,map,plain);
  Theorem card = topology_equal_chain(copies,topology_guarded_argument(mul,edges,two,false));
  card = topology_equal_chain(card,primal_twice(edgeCount,g));
  Theorem parts = logic_eq_congruence(boolean.Pair,card,componentCount);
  Symbol sum = term(add,fst(x),term(add,snd(x),snd(x)));
  Theorem lower = topology_equal_chain(topology_exact_under(g,topology_opened(left,map,map)),fol_object_congruence(parts,sum));
  Theorem zeroNat = logic_from_truth(g,topology_walk_set_truth("nat-zero",boolean.False,boolean.False));
  Theorem oneNat = topology_walk_set_apply("nat-successor",boolean.False,boolean.False,zeroNat);
  oneNat = fol_rewrite(oneNat,proof_diagonal_congruence(require_natural(s),arithmetic_successor_zero(s)));
  Theorem twoSum = topology_equal_chain(logic_eq_symmetry(arithmetic_natural_successor_add(s,oneNat)),
      topology_exact_under(g,arithmetic_successor_one(s)));
  Theorem last = topology_guarded_argument(add,twoSum,term(add,edgeCount,edgeCount),true);
  Theorem regroup = topology_exact_under(g,integer_equation(s,"int-add-assoc",pair(edgeCount,edgeCount),two));
  lower = topology_equal_chain(lower,topology_equal_chain(last,regroup));
  Theorem identity = topology_equal_chain(upper,logic_eq_symmetry(lower));
  Theorem form = logic_from_truth(g,four_color_finitary_fact(s,"map-planarity-euler",map,map));
  Theorem result = rewrite(identity,logic_eq_symmetry(form));
  result = topology_matched(result,statement.y);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  return result;
}

static Theorem primal_restricted_simple(Symbol graph, Symbol retained, Theorem simple, Theorem included) {
  Symbol op = require_simple_graph(topology_state), kept = pair(fst(graph),retained);
  Theorem source = fol_rewrite(simple,topology_opened(op,graph,graph));
  Theorem target = topology_opened(op,kept,kept);
  Symbol g = get_thm(simple)->x, all = get_thm(target)->f, edge = fol_witness(all,false), h = both(g,set_in(edge,retained));
  Theorem live = sub_at(edge,retained,snd(graph),included,logic_and_right(logic_assume(h)));
  Theorem type = guarded_all_at(source,edge,live);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(type)),target);
}

static Theorem drawn_two_connected_primal_map(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"drawn-two-connected-face-state","drawn-primal-map-from-incidence","drawn-primal-map-euler"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_topology_theorem(s,jordan_challenge(names[j]));
  FolOperator operators[] = {{require_finite_graph(s),0,1},{require_simple_graph(s),0,1},
    {require_plane_graph_embedding(s),0,2},{require_graph_two_connected(s),0,1},{require_graph_connected(s),0,1},
    {require_drawn_euler_face_state(s),0,2},{require_drawn_face_walk_state(s),0,2},{require_drawn_primal_map(s),0,2},
    {require_map_planar(s),0,1},{require_drawn_darts(s),0,2},{require_is_finite_map(s),0,1}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-two-connected-primal-map");
  Symbol g = statement.x, graph = fst(X), kept = Y, original = pair(fst(graph),kept), active = pair(set_bigunion(kept),kept);
  Theorem input = logic_assume(g), finite = logic_and_left(input);
  Theorem props = logic_and_right(logic_and_right(input)), includes = logic_and_left(props), two = logic_and_right(props);
  Theorem types = fol_rewrite(finite,topology_opened(require_finite_graph(s),graph,graph));
  Theorem simple = primal_restricted_simple(graph,kept,logic_and_left(types),includes);
  Theorem exists = topology_implication("drawn-two-connected-face-state",X,kept,input);
  Symbol state = fol_witness(get_thm(exists)->y,true), map = fst(state), key = pair(X,kept);
  Theorem euler = fol_rewrite(fol_exists_eliminate(exists),topology_opened(require_drawn_euler_face_state(s),key,state));
  Theorem raw = fol_rewrite(logic_and_left(euler),topology_opened(require_drawn_face_walk_state(s),key,state));
  Theorem tail = logic_and_right(raw), data = logic_and_right(tail), rows = logic_and_right(data);
  Theorem primal = topology_implication("drawn-primal-map-from-incidence",original,map,
      conjoin(simple,conjoin(logic_and_left(tail),conjoin(logic_and_left(data),logic_and_left(rows)))));
  Theorem needs = fol_rewrite(two,topology_opened(require_graph_two_connected(s),active,active));
  Theorem someVertex = logic_and_left(needs);
  Symbol v = fst(fol_witness(get_thm(someVertex)->y,true));
  Theorem vIn = logic_and_left(logic_and_left(fol_exists_eliminate(someVertex)));
  Theorem shape = fol_rewrite(primal,topology_opened(require_drawn_primal_map(s),original,map));
  for (unsigned j = 0; j < 4; ++j)
    shape = logic_and_right(shape);
  Theorem someDart = guarded_all_at(logic_and_left(shape),v,vIn);
  Symbol dart = fol_witness(get_thm(someDart)->y,true);
  Theorem member = logic_and_left(fol_exists_eliminate(someDart));
  Theorem nonempty = set_member_nonempty(fst(map),dart,member);
  Theorem connected = logic_and_left(logic_and_right(needs));
  Theorem planar = topology_implication("drawn-primal-map-euler",original,map,
      conjoin(simple,conjoin(primal,conjoin(connected,conjoin(nonempty,logic_and_right(euler))))));
  Theorem result = fol_exists_intro(statement.y,map,conjoin(primal,planar));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  return result;
}
