typedef struct {
  EarMap map;
  Symbol graph, active, root, vertices, darts, preimageBody, preimage, tailsBody, tails;
  Theorem carrier, rows, edgeDarts, normalizedDarts, normalized[3];
  Theorem vertexClosed, dartSubset, dartClosed[3];
} PrimalComponent;

static Theorem primal_active_tail(const PrimalComponent *c, Symbol dart, Theorem live, Theorem *edgeIn) {
  Symbol g = get_thm(live)->x, tail = fst(dart), edge = dart_edge(dart), e = snd(c->graph);
  Theorem inD = replace_set(dart,live,logic_weaken(g,c->carrier));
  *edgeIn = logic_and_right(fol_rewrite(inD,drawn_dart_member(dart,fst(c->graph),e)));
  Theorem there = subarc_pair_member(tail,tail,snd(dart),eq_under(g,tail),false);
  Theorem goal = set_bigunion_membership(tail,e);
  return fol_rewrite_reverse(fol_exists_intro(get_thm(goal)->f,edge,conjoin(*edgeIn,there)),goal);
}

static Theorem primal_component_fiber(const PrimalComponent *c, Symbol point, Theorem live, Theorem tailIn) {
  const EarMap *m = &c->map;
  Symbol g = get_thm(live)->x, tail = fst(point), d = c->darts;
  Theorem exists = fol_rewrite(tailIn,set_image_membership(tail,d,c->tailsBody));
  Symbol root = fol_witness(get_thm(exists)->y,true);
  Theorem core = fol_exists_eliminate(exists), start = logic_and_left(core);
  Theorem rootLive = sub_at(root,d,m->d,c->dartSubset,start);
  Theorem familyRow = guarded_all_at(c->rows,root,rootLive);
  Theorem shape = logic_and_left(logic_and_right(logic_and_right(familyRow)));
  Theorem enters = fol_rewrite_reverse(conjoin(live,logic_and_right(core)),evaluated_selection(m->d,same_tail_body(root),point));
  Theorem orbit = replace_set(point,enters,logic_eq_symmetry(shape));
  Theorem closure = logic_weaken(g,c->dartClosed[1]);
  Theorem into = node_named_law("orbit-least",pair(m->d,m->n),pair(root,d),
      conjoin(logic_weaken(g,c->dartSubset),conjoin(start,closure)));
  return sub_at(point,map_orbit(m->d,m->n,root),d,into,orbit);
}

static Theorem primal_enter_tail(const PrimalComponent *c, Symbol tail, Symbol dart, Theorem live, Theorem eq) {
  Theorem test = set_image_membership(tail,c->darts,c->tailsBody);
  return fol_rewrite_reverse(fol_exists_intro(get_thm(test)->f,dart,conjoin(live,eq)),test);
}

static Theorem primal_tail_closure(const PrimalComponent *c) {
  DefinitionState *s = topology_state;
  const EarMap *m = &c->map;
  Symbol g = get_thm(m->valid)->x, edges = snd(c->graph);
  Theorem def = topology_opened(require_graph_closed_vertices(s),edges,c->tails);
  Symbol all = get_thm(def)->f, w = fol_witness(all,false), a = fst(w), b = snd(w), x = context.Bvar0;
  ThmBody shape = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,shape.x);
  Theorem input = logic_and_right(logic_assume(h));
  Theorem edge = topology_matched(logic_and_left(input),set_in(set_upair(a,b),edges));
  Theorem drawn = guarded_all_at(c->edgeDarts,w,edge);
  Symbol point = pair(a,b), reverse = at(m->e,point);
  Theorem live = topology_matched(logic_and_left(drawn),set_in(point,m->d));
  Theorem onTail = topology_matched(logic_and_right(input),set_in(fst(point),c->tails));
  Theorem member = primal_component_fiber(c,point,live,onTail);
  Theorem step = fol_rewrite(c->dartClosed[0],topology_opened(require_closed_under(s),c->darts,m->e));
  Theorem next = guarded_all_at(step,point,member);
  Theorem row = guarded_all_at(c->rows,point,live);
  Theorem other = fol_object_congruence(logic_and_left(row),fst(x));
  Theorem result = primal_enter_tail(c,b,reverse,next,topology_matched(logic_eq_symmetry(other),eq_value(b,fst(reverse))));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(topology_matched(result,shape.y))),def);
}

static Theorem primal_tail_subset(const PrimalComponent *c) {
  const EarMap *m = &c->map;
  Symbol g = get_thm(m->valid)->x, carrier = fst(c->active), tail = set_subset_witness(c->tails,carrier);
  Symbol h = both(g,set_in(tail,c->tails));
  Theorem exists = fol_rewrite(logic_and_right(logic_assume(h)),set_image_membership(tail,c->darts,c->tailsBody));
  Symbol dart = fol_witness(get_thm(exists)->y,true);
  Theorem enters = fol_exists_eliminate(exists);
  Theorem live = sub_at(dart,c->darts,m->d,c->dartSubset,logic_and_left(enters)), edge;
  Theorem typed = primal_active_tail(c,dart,live,&edge);
  Theorem target = rewrite(typed,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(enters)),carrier,false));
  return set_subset_intro(c->tails,carrier,logic_curry(target));
}

static Theorem primal_preimage_subset(const PrimalComponent *c) {
  Symbol g = get_thm(c->map.valid)->x;
  return logic_from_truth(g,proof_equation(set_select_subset(c->map.d,c->preimageBody)));
}

static Theorem primal_preimage_closed(const PrimalComponent *c, unsigned index) {
  DefinitionState *s = topology_state;
  const EarMap *m = &c->map;
  Symbol fields[] = {m->e,m->n,m->f}, op = fields[index], data = m->d, cset = c->preimage;
  Symbol closed = require_closed_under(s), z = context.Bvar0;
  Theorem def = topology_opened(closed,cset,op);
  Symbol g = get_thm(m->valid)->x, all = get_thm(def)->f, x = fol_witness(all,false);
  Symbol h = both(g,set_in(x,cset)), next = at(op,x);
  Theorem carrierClosed = node_named_law("permutation-closed-carrier",data,op,m->fields[index]);
  Theorem carrierSteps = fol_rewrite(carrierClosed,topology_opened(closed,data,op));
  Theorem facts = fol_rewrite(logic_and_right(logic_assume(h)),evaluated_selection(data,c->preimageBody,x));
  Theorem live = logic_and_left(facts), before = logic_and_right(facts);
  Theorem actual = guarded_all_at(c->rows,x,live), newTail;
  if (index == 1) {
    Symbol orbit = map_orbit(data,op,x);
    Theorem closedOrbit = node_named_law("orbit-closed",pair(data,op),x,logic_weaken(h,carrierClosed));
    Theorem opened = fol_rewrite(closedOrbit,topology_opened(closed,orbit,op));
    Theorem center = node_named_law("orbit-self",pair(data,op),x,live);
    Theorem moved = guarded_all_at(opened,x,center);
    Theorem fiber = logic_and_left(logic_and_right(logic_and_right(actual)));
    Theorem full = replace_set(next,moved,fiber);
    Theorem atTail = logic_and_right(fol_rewrite(full,evaluated_selection(data,same_tail_body(x),next)));
    newTail = rewrite(before,topology_guarded_argument(sets.In,logic_eq_symmetry(atTail),c->vertices,false));
  } else {
    Symbol e = snd(c->graph), edge = dart_edge(x), a = fst(x), b = snd(x);
    Theorem edgeIn;
    (void)primal_active_tail(c,x,live,&edgeIn);
    Theorem source = fol_rewrite(c->vertexClosed,topology_opened(require_graph_closed_vertices(s),e,c->vertices));
    Theorem head = guarded_all_at(source,pair(a,b),topology_matched(conjoin(edgeIn,before),
        both(set_in(edge,e),set_in(a,c->vertices))));
    Theorem agrees = index ? logic_and_left(logic_and_right(actual)) : fol_object_congruence(logic_and_left(actual),fst(z));
    newTail = rewrite(head,topology_guarded_argument(sets.In,logic_eq_symmetry(agrees),c->vertices,false));
  }
  Theorem present = guarded_all_at(carrierSteps,x,live);
  Theorem member = fol_rewrite_reverse(conjoin(present,newTail),evaluated_selection(data,c->preimageBody,next));
  Theorem actualClosed = fol_rewrite_reverse(fol_all_intro(all,logic_curry(member)),def);
  Symbol predicate = term(closed,ctx_lift(cset),z);
  return rewrite(actualClosed,fol_predicate_congruence(logic_eq_symmetry(c->normalized[index]),predicate));
}

static Theorem primal_component_from_vertices(const PrimalComponent *c, Theorem rootIn) {
  DefinitionState *s = topology_state;
  const EarMap *m = &c->map;
  Symbol g = get_thm(rootIn)->x, subset = c->preimage, root = c->root;
  Theorem bound = primal_preimage_subset(c);
  bound = rewrite(bound,topology_guarded_argument(sets.Subset,logic_eq_symmetry(c->normalizedDarts),subset,true));
  Theorem self = fol_rewrite_reverse(rootIn,evaluated_selection(m->d,c->preimageBody,root));
  Theorem steps[3];
  for (unsigned j = 0; j < 3; ++j)
    steps[j] = primal_preimage_closed(c,j);
  Theorem definitions = topology_opened(require_map_closed(s),m->map,subset);
  Theorem closed = fol_rewrite_reverse(topology_matched(conjoin(steps[0],conjoin(steps[1],steps[2])),
      get_thm(definitions)->f),definitions);
  return node_named_law("component-least",m->map,pair(root,subset),logic_weaken(g,conjoin(bound,conjoin(self,closed))));
}

static Theorem primal_component_from_darts(const PrimalComponent *c, Theorem seed) {
  const EarMap *m = &c->map;
  Symbol g = get_thm(seed)->x, tail = fst(c->root), root = c->root;
  Theorem inTails = primal_enter_tail(c,tail,root,seed,eq_under(g,tail));
  Theorem bound = primal_tail_subset(c), closed = primal_tail_closure(c);
  Theorem labels = topology_implication("graph-component-least",c->active,pair(tail,c->tails),
      conjoin(conjoin(bound,inTails),closed));
  Symbol x = set_subset_witness(c->preimage,c->darts), h = both(g,set_in(x,c->preimage));
  Theorem selected = fol_rewrite(logic_and_right(logic_assume(h)),evaluated_selection(m->d,c->preimageBody,x));
  Theorem reached = sub_at(fst(x),c->vertices,c->tails,labels,logic_and_right(selected));
  Theorem member = primal_component_fiber(c,x,logic_and_left(selected),reached);
  return set_subset_intro(c->preimage,c->darts,logic_curry(member));
}

static Theorem drawn_primal_map_component(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"graph-active-edge-subgraph","graph-component-self","graph-component-closed","graph-component-least"};
  const char *mapLaws[] = {"to-finite-map-identity","permutation-closed-carrier","orbit-self","orbit-closed","orbit-least",
    "component-subset","component-self","component-least","component-closed"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_topology_theorem(s,jordan_challenge(names[j]));
  for (unsigned j = 0; j < sizeof mapLaws / sizeof *mapLaws; ++j)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(mapLaws[j]));
  FolOperator operators[] = {{require_simple_graph(s),0,1},{require_graph_apply(s),0,2},
    {require_finite(s),0,1},{require_is_finite_map(s),0,1},{require_drawn_darts(s),0,2},{require_finite_orbit(s),0,2},
    {require_drawn_primal_map(s),0,2},{require_permutation_on(s),0,2},{require_closed_under(s),0,2},{require_map_plain(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_to_finite_map(s),0,1},{require_map_component(s),0,2},{require_map_closed(s),0,2},
    {require_graph_vertex_component(s),0,2},{require_graph_closed_vertices(s),0,2},{require_select(s),2,2},{sets.Image,2,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-primal-map-component");
  Symbol g = statement.x, graph = X, map = fst(Y), root = snd(Y), x = context.Bvar0, edges = snd(graph);
  Theorem input = logic_assume(g), tail = logic_and_right(input), rootLive = logic_and_right(tail);
  Theorem simple = logic_and_left(input), primal = fol_rewrite(logic_and_left(tail),topology_opened(require_drawn_primal_map(s),graph,map));
  Theorem valid = logic_and_left(primal), core = logic_and_right(logic_and_right(primal));
  Theorem layouts = logic_and_right(core), rows = logic_and_left(layouts), ports = logic_and_right(layouts);
  PrimalComponent c = {.map=ear_map_view(map,valid),.graph=graph,.root=root,.active=pair(set_bigunion(edges),edges),
    .carrier=logic_and_left(core),.rows=rows,.edgeDarts=logic_and_right(ports)};
  c.vertices = term(require_graph_vertex_component(s),c.active,fst(root));
  c.darts = term(require_map_component(s),map,root);
  c.preimageBody = set_in(fst(x),ctx_lift(c.vertices));
  c.preimage = set_select(c.map.d,c.preimageBody);
  c.tailsBody = fst(x);
  c.tails = set_image(c.darts,c.tailsBody);
  Theorem normalize = node_named_law("to-finite-map-identity",map,map,valid);
  c.normalizedDarts = primal_field(require_map_darts(s),fst(x),map,normalize);
  Symbol projection[] = {fst(snd(x)),fst(snd(snd(x))),snd(snd(snd(x)))};
  Symbol fields[] = {require_map_edge(s),require_map_node(s),require_map_face(s)}, raw[] = {c.map.e,c.map.n,c.map.f};
  Theorem rawClosed = logic_from_truth(g,four_color_finitary_fact(s,"component-closed",map,root));
  Theorem mapClosed = fol_rewrite(rawClosed,topology_opened(require_map_closed(s),map,c.darts));
  Theorem steps[] = {logic_and_left(mapClosed),logic_and_left(logic_and_right(mapClosed)),logic_and_right(logic_and_right(mapClosed))};
  for (unsigned j = 0; j < 3; ++j) {
    c.normalized[j] = primal_field(fields[j],projection[j],map,normalize);
    Symbol clause = term(require_closed_under(s),ctx_lift(c.darts),x);
    c.dartClosed[j] = topology_matched(rewrite(steps[j],fol_predicate_congruence(c.normalized[j],clause)),
        term(require_closed_under(s),c.darts,raw[j]));
  }
  Theorem subset = logic_from_truth(g,four_color_finitary_fact(s,"component-subset",map,root));
  c.dartSubset = rewrite(subset,topology_guarded_argument(sets.Subset,c.normalizedDarts,c.darts,true));
  Theorem activeGraph = topology_implication("graph-active-edge-subgraph",graph,edges,
      conjoin(simple,logic_from_truth(g,set_subset_reflexive(edges))));
  Theorem vertexComponent = topology_implication("graph-component-closed",c.active,fst(root),logic_and_left(activeGraph));
  c.vertexClosed = logic_and_right(vertexComponent);
  Theorem edge;
  Theorem vertex = primal_active_tail(&c,root,rootLive,&edge);
  Theorem inward = topology_implication("graph-component-self",c.active,fst(root),vertex);
  Theorem live = replace_set(root,rootLive,logic_eq_symmetry(c.normalizedDarts));
  Theorem part = node_named_law("component-self",map,root,live);
  Theorem forward = primal_component_from_vertices(&c,conjoin(rootLive,inward));
  Theorem backward = primal_component_from_darts(&c,part);
  Theorem exact = fol_rewrite(conjoin(forward,backward),set_extensionality(c.darts,c.preimage));
  Theorem result = topology_matched(exact,statement.y);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  return result;
}

static Theorem drawn_primal_map_connected(void) {
  DefinitionState *s = topology_state;
  require_topology_theorem(s,jordan_challenge("drawn-primal-map-component"));
  const char *mapLaws[] = {"to-finite-map-identity","component-family-singleton"};
  for (unsigned j = 0; j < sizeof mapLaws / sizeof *mapLaws; ++j)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(mapLaws[j]));
  FolOperator operators[] = {{require_simple_graph(s),0,1},{require_graph_connected(s),0,1},
    {require_graph_vertex_component(s),0,2},{require_graph_apply(s),0,2},{require_finite(s),0,1},
    {require_is_finite_map(s),0,1},{require_permutation_on(s),0,2},{require_drawn_darts(s),0,2},
    {require_drawn_primal_map(s),0,2},{require_map_darts(s),0,1},{require_map_component(s),0,2},
    {require_map_components(s),0,1},{require_to_finite_map(s),0,1},{require_select(s),2,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-primal-map-connected");
  Symbol g = statement.x, graph = X, map = Y, d = fst(map), edges = snd(graph), k = context.Bvar0;
  Theorem input = logic_assume(g), tail = logic_and_right(input), rest = logic_and_right(tail);
  Theorem primal = logic_and_left(tail), simple = logic_and_left(input);
  Theorem details = fol_rewrite(primal,topology_opened(require_drawn_primal_map(s),graph,map));
  Theorem valid = logic_and_left(details), carrier = logic_and_left(logic_and_right(logic_and_right(details)));
  Theorem nonempty = logic_and_right(rest), rootLive = apply(nonempty,set_nonempty_member(d));
  Symbol root = set_nonempty_witness(d), active = pair(set_bigunion(edges),edges);
  Symbol vertices = term(require_graph_vertex_component(s),active,fst(root));
  Symbol body = set_in(fst(k),ctx_lift(vertices)), preimage = set_select(d,body);
  Theorem component = topology_implication("drawn-primal-map-component",graph,pair(map,root),
      conjoin(simple,conjoin(primal,rootLive)));
  PrimalComponent c = {.map={.d=d},.graph=graph,.carrier=carrier};
  Theorem edge;
  Theorem start = primal_active_tail(&c,root,rootLive,&edge);
  Theorem connected = fol_rewrite(logic_and_left(rest),topology_opened(require_graph_connected(s),active,active));
  Symbol point = set_subset_witness(d,preimage), h = both(g,set_in(point,d));
  Theorem live = logic_and_right(logic_assume(h));
  Theorem tailLive = primal_active_tail(&c,point,live,&edge);
  Theorem reached = guarded_all_at(connected,pair(fst(root),fst(point)),conjoin(logic_weaken(h,start),tailLive));
  Theorem member = fol_rewrite_reverse(topology_matched(conjoin(live,reached),both(set_in(point,d),set_in(fst(point),vertices))),
      evaluated_selection(d,body,point));
  Theorem within = set_subset_intro(d,preimage,logic_curry(member));
  Theorem bounded = logic_from_truth(g,proof_equation(set_select_subset(d,body)));
  Theorem whole = fol_rewrite(conjoin(bounded,within),set_extensionality(preimage,d));
  Theorem normalized = node_named_law("to-finite-map-identity",map,map,valid);
  Theorem normalDarts = primal_field(require_map_darts(s),fst(k),map,normalized);
  Theorem actual = topology_equal_chain(component,topology_equal_chain(whole,logic_eq_symmetry(normalDarts)));
  Theorem typed = replace_set(root,rootLive,logic_eq_symmetry(normalDarts));
  Theorem one = node_named_law("component-family-singleton",map,root,conjoin(typed,actual));
  Theorem alias = fol_object_congruence(normalDarts,set_singleton(k));
  Theorem result = topology_matched(topology_equal_chain(one,alias),statement.y);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  return result;
}
