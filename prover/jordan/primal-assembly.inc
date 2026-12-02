typedef struct {
  Symbol graph, drawing, vertexSet, edges, retained, active, block, candidate;
  Theorem finite, embed, simple, inOriginal, blockSimple, activeSimple, finiteRetained, minimal;
} PrimalAssembly;

static Symbol primal_exists(Symbol graph) {
  DefinitionState *s = topology_state;
  Symbol map = context.Bvar0;
  return quant_exists(both(term(require_drawn_primal_map(s),ctx_lift(graph),map),unary(require_map_planar(s),map)));
}

static Symbol primal_assembly_candidate(const PrimalAssembly *b) {
  Symbol edges = context.Bvar0;
  return both(set_subset(edges,ctx_lift(b->edges)),neg(primal_exists(pair(ctx_lift(b->vertexSet),edges))));
}

static Theorem primal_assembly_inclusion(Symbol edge, Symbol a, Symbol b, unsigned j, Theorem joined) {
  Symbol g = get_thm(joined)->x, source = j ? b : a;
  Theorem proof = logic_from_truth(g,proof_equation(set_union_inclusion(a,b,j != 0)));
  proof = topology_matched(proof,set_subset(source,set_union2(a,b)));
  return rewrite(proof,topology_guarded_argument(sets.Subset,joined,edge,true));
}

static Theorem primal_assembly_proper(const PrimalAssembly *v, const Symbol blocks[2], unsigned j,
                                      Theorem inclusion[2], Theorem disjoint, Theorem otherNonempty) {
  Symbol g = get_thm(disjoint)->x, larger = v->retained, small = blocks[j], other = blocks[1-j];
  Symbol eq = eq_value(small,larger), h = both(g,eq), edge = set_nonempty_witness(other);
  Theorem live = apply(logic_weaken(h,otherNonempty),set_nonempty_member(other));
  Theorem outside = j ? logic_weaken(h,disjoint) :
      fol_rewrite(logic_weaken(h,disjoint),set_disjoint_symmetric(blocks[0],blocks[1]));
  Theorem no = dir_no_point(other,small,edge,outside,live);
  Theorem present = sub_at(edge,other,larger,logic_weaken(h,inclusion[1-j]),live);
  Theorem bothOn = replace_set(edge,present,logic_eq_symmetry(logic_and_right(logic_assume(h))));
  return topology_negate_after_contradiction(refute(bothOn,no));
}

static Theorem primal_assembly_child(const PrimalAssembly *v, Symbol edges, Theorem included, Theorem proper) {
  Symbol g = get_thm(proper)->x, graph = pair(v->vertexSet,edges), exists = primal_exists(graph);
  Theorem smaller = ear_cardinal("finite-proper-subset-cardinality",edges,v->retained,
      conjoin(logic_weaken(g,v->finiteRetained),conjoin(included,proper)));
  Theorem allowed = topology_subset_chain(edges,v->retained,v->edges,included,logic_weaken(g,v->inOriginal));
  Symbol h = both(g,neg(exists));
  Theorem candidate = conjoin(logic_weaken(h,allowed),logic_and_right(logic_assume(h)));
  Theorem no = guarded_all_at(v->minimal,edges,candidate);
  Theorem failure = refute(logic_weaken(h,smaller),no);
  Theorem twice = topology_negate_after_contradiction(failure);
  return fol_rewrite(twice,proof_equation_symm(proof_instantiate(boolean.involution,exists,exists)));
}

static Theorem primal_assembly_join(const PrimalAssembly *v, Symbol sides, Theorem joined, Theorem disjoint,
                                    Theorem nonempty, Theorem marks, Theorem conn, bool cut, Symbol vertex) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(joined)->x, blocks[] = {fst(sides),snd(sides)}, maps[2];
  Theorem included[2], results[2], inhabited[] = {logic_and_left(nonempty),logic_and_right(nonempty)};
  for (unsigned j = 0; j < 2; ++j)
    included[j] = primal_assembly_inclusion(blocks[j],blocks[0],blocks[1],j,joined);
  for (unsigned j = 0; j < 2; ++j) {
    Theorem proper = primal_assembly_proper(v,blocks,j,included,disjoint,inhabited[1-j]);
    Theorem output = primal_assembly_child(v,blocks[j],included[j],proper);
    maps[j] = fol_witness(get_thm(output)->y,true);
    results[j] = fol_exists_eliminate(output);
  }
  Symbol vertices = v->vertexSet, data = pair(vertices,pair(blocks[0],blocks[1]));
  Symbol actual = set_union2(blocks[0],blocks[1]), z = context.Bvar0;
  Theorem lift = fol_predicate_congruence(logic_eq_symmetry(joined),unary(require_simple_graph(s),pair(ctx_lift(vertices),z)));
  Theorem simple = rewrite(logic_weaken(g,v->blockSimple),lift);
  Theorem plans = conjoin(results[0],results[1]), got;
  if (cut)
    got = topology_implication("drawn-primal-map-cut-join",pair(data,vertex),pair(maps[0],maps[1]),
        conjoin(simple,conjoin(disjoint,conjoin(marks,conjoin(conn,plans)))));
  else
    got = topology_implication("drawn-primal-map-disjoint-union",data,pair(maps[0],maps[1]),
        conjoin(simple,conjoin(conjoin(disjoint,marks),plans)));
  Symbol expected = primal_exists(pair(vertices,actual));
  Symbol body = primal_exists(pair(ctx_lift(vertices),context.Bvar0));
  Theorem transported = fol_predicate_congruence(joined,body);
  return rewrite(topology_matched(got,expected),transported);
}

static Theorem primal_assembly_disconnected(const PrimalAssembly *v, Theorem no) {
  Symbol g = get_thm(no)->x, active = v->active, retained = v->retained;
  Theorem result = topology_implication("graph-disconnected-edge-parts",active,active,
      conjoin(logic_weaken(g,v->activeSimple),conjoin(eq_under(g,set_bigunion(retained)),no)));
  Symbol sides = fol_witness(get_thm(result)->y,true);
  Theorem parts = fol_exists_eliminate(result), tail = logic_and_right(parts), data = logic_and_right(tail);
  return primal_assembly_join(v,sides,logic_and_left(parts),logic_and_left(tail),logic_and_left(data),
      logic_and_right(data),0,false,0);
}

static Theorem primal_assembly_cut(const PrimalAssembly *v, Theorem connected, Theorem found) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(found)->x, active = v->active, retained = v->retained, vertex = fol_witness(get_thm(found)->y,true);
  Theorem root = fol_exists_eliminate(found);
  Theorem more = conjoin(logic_weaken(g,connected),root);
  Theorem answer = topology_implication("graph-cut-edge-parts",active,vertex,
      conjoin(logic_weaken(g,v->activeSimple),conjoin(eq_under(g,set_bigunion(retained)),more)));
  Symbol sides = fol_witness(get_thm(answer)->y,true);
  Theorem parts = fol_exists_eliminate(answer), unionInfo = logic_and_left(parts), tail = logic_and_right(parts);
  Theorem data = logic_and_right(tail), overlap = logic_and_left(data), children = logic_and_right(data);
  Theorem full = logic_and_left(unionInfo);
  Symbol x = context.Bvar0;
  Symbol block = pair(set_bigunion(x),x);
  Theorem move = fol_predicate_congruence(logic_eq_symmetry(full),unary(require_graph_connected(s),block));
  Theorem joint = rewrite(logic_weaken(g,connected),move);
  Theorem connects = conjoin(logic_and_left(children),conjoin(logic_and_right(children),joint));
  return primal_assembly_join(v,sides,full,logic_and_right(unionInfo),logic_and_left(tail),overlap,connects,true,vertex);
}

static Theorem primal_assembly_single(const PrimalAssembly *v, Theorem single) {
  Symbol g = get_thm(single)->x, edge = fol_witness(get_thm(single)->y,true), singleton = set_singleton(edge);
  Theorem exact = fol_exists_eliminate(single);
  Theorem own = fol_rewrite_reverse(eq_under(g,edge),set_singleton_membership(edge,edge));
  Theorem old = replace_set(edge,own,logic_eq_symmetry(exact));
  Theorem original = sub_at(edge,v->retained,v->edges,logic_weaken(g,v->inOriginal),old);
  Theorem answer = topology_implication("drawn-single-edge-primal-map",v->graph,edge,conjoin(logic_weaken(g,v->simple),original));
  Symbol body = primal_exists(pair(ctx_lift(v->vertexSet),context.Bvar0));
  Theorem alias = fol_predicate_congruence(logic_eq_symmetry(exact),body);
  return rewrite(topology_matched(answer,primal_exists(pair(v->vertexSet,singleton))),alias);
}

static Theorem primal_assembly_connected(const PrimalAssembly *v, Theorem connected, Theorem nonempty) {
  Symbol g = get_thm(connected)->x, retained = v->retained;
  Theorem result = topology_implication("graph-connected-edge-case",v->active,v->active,
      conjoin(logic_weaken(g,v->activeSimple),conjoin(connected,logic_weaken(g,nonempty))));
  ThmBody options = topology_application(get_thm(result)->y,boolean.Or);
  ThmBody remaining = topology_application(options.y,boolean.Or);
  Symbol a = both(g,options.x), b = both(g,options.y), c = both(b,remaining.x), d = both(b,remaining.y);
  Theorem inGraph = conjoin(logic_weaken(a,v->finite),conjoin(logic_weaken(a,v->embed),
      conjoin(logic_weaken(a,v->inOriginal),logic_and_right(logic_assume(a)))));
  Theorem two = topology_implication("drawn-two-connected-primal-map",pair(v->graph,v->drawing),retained,inGraph);
  Theorem small = primal_assembly_single(v,logic_and_right(logic_assume(c)));
  Theorem cut = primal_assembly_cut(v,connected,logic_and_right(logic_assume(d)));
  Symbol expected = primal_exists(v->block);
  Theorem split = logic_or_cases(logic_and_right(logic_assume(b)),topology_matched(small,expected),topology_matched(cut,expected));
  return logic_or_cases(result,topology_matched(two,expected),split);
}

static Theorem primal_assembly_finish(PrimalAssembly *v, Theorem no) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(no)->x, x = context.Bvar0, predicate = primal_assembly_candidate(v);
  Theorem own = logic_from_truth(g,set_subset_reflexive(v->edges));
  Theorem first = fol_exists_intro(quant_exists(predicate),v->edges,conjoin(own,no));
  Symbol value = unary(require_cardinality(s),x);
  Theorem minimum = topology_walk_set_apply("minimum-value",predicate,value,first);
  v->retained = fol_witness(get_thm(minimum)->y,true);
  v->block = pair(v->vertexSet,v->retained);
  v->active = pair(set_bigunion(v->retained),v->retained);
  Theorem found = fol_exists_eliminate(minimum), candidate = logic_and_left(found);
  v->minimal = logic_and_right(found);
  v->inOriginal = logic_and_left(candidate);
  v->finite = logic_weaken(g,v->finite);
  v->embed = logic_weaken(g,v->embed);
  v->simple = logic_weaken(g,v->simple);
  v->blockSimple = primal_restricted_simple(v->graph,v->retained,v->simple,v->inOriginal);
  Theorem shell = topology_implication("graph-active-edge-subgraph",v->graph,v->retained,conjoin(v->simple,v->inOriginal));
  v->activeSimple = logic_and_left(shell);
  Theorem fin = fol_rewrite(v->finite,topology_opened(require_finite_graph(s),v->graph,v->graph));
  EarSize count = {.graph={.graph=v->graph,.vertices=v->vertexSet,.edges=v->edges,.simple=v->simple},
    .kept=v->retained,.oldVertices=set_bigunion(v->retained),.retained=v->inOriginal};
  Theorem ignored;
  ear_old_finite(&count,logic_and_right(fin),&v->finiteRetained,&ignored);
  Symbol retained = v->retained, zero = boolean.False;
  Symbol empty = eq_value(retained,zero), nonempty = both(g,neg(empty)), none = both(g,empty);
  Symbol connected = unary(require_graph_connected(s),v->active), yes = both(nonempty,connected), noConn = both(nonempty,neg(connected));
  Theorem inEmpty = logic_from_truth(none,topology_truth("drawn-empty-primal-map",v->vertexSet,v->vertexSet));
  Symbol m = require_empty_finite_map(s);
  Theorem guard = fol_exists_intro(primal_exists(pair(v->vertexSet,zero)),m,inEmpty);
  Symbol body = primal_exists(pair(ctx_lift(v->vertexSet),x));
  Theorem lifted = fol_predicate_congruence(logic_eq_symmetry(logic_and_right(logic_assume(none))),body);
  Theorem emptyBranch = rewrite(guard,lifted);
  Theorem yesBranch = primal_assembly_connected(v,logic_and_right(logic_assume(yes)),logic_extract(yes,neg(empty)));
  Theorem noBranch = primal_assembly_disconnected(v,logic_and_right(logic_assume(noConn)));
  Symbol desired = primal_exists(v->block);
  Theorem branches = logic_from_truth(nonempty,proof_symm(bool_or_complement(connected)));
  Theorem show = logic_or_cases(branches,topology_matched(yesBranch,desired),topology_matched(noBranch,desired));
  Theorem options = logic_from_truth(g,proof_symm(bool_or_complement(empty)));
  Theorem exists = logic_or_cases(options,topology_matched(emptyBranch,desired),show);
  return refute(exists,logic_and_right(candidate));
}

static Theorem primal_assembly_restrictions(Symbol all, Symbol map, Theorem valid, Theorem planar) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(valid)->x, x = fol_witness(all,false), component = term(require_map_component(s),map,x);
  ThmBody detail = topology_application(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,detail.x);
  Theorem subset = logic_from_truth(h,four_color_finitary_fact(s,"component-subset",map,x));
  Theorem closed = logic_from_truth(h,four_color_finitary_fact(s,"component-closed",map,x));
  Theorem shape = topology_opened(require_map_restriction_on(s),map,component);
  Theorem parts = conjoin(logic_weaken(h,valid),conjoin(subset,closed));
  Theorem restriction = fol_rewrite_reverse(topology_matched(parts,get_thm(shape)->f),shape);
  Theorem proof = node_named_law("map-restriction-planar",map,component,conjoin(restriction,logic_weaken(h,planar)));
  return fol_all_intro(all,logic_curry(topology_matched(proof,detail.y)));
}

static Theorem finite_drawn_graph_euler_map(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"graph-active-edge-subgraph","graph-disconnected-edge-parts","graph-connected-edge-case","graph-cut-edge-parts",
    "drawn-empty-primal-map","drawn-single-edge-primal-map","drawn-two-connected-primal-map",
    "drawn-primal-map-disjoint-union","drawn-primal-map-cut-join"};
  const char *cards[] = {"finite-powerset","finite-subset","finite-proper-subset-cardinality"};
  const char *maps[] = {"component-subset","component-closed","map-restriction-planar"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_topology_theorem(s,jordan_challenge(names[j]));
  for (unsigned j = 0; j < sizeof cards / sizeof *cards; ++j)
    require_cardinal_theorem(s,cardinal_challenge(cards[j]));
  for (unsigned j = 0; j < sizeof maps / sizeof *maps; ++j)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(maps[j]));
  require_set_theory_theorem(s,set_theory_challenge("minimum-value"));
  FolOperator operators[] = {{require_plane_graph_embedding(s),0,2},{require_finite_graph(s),0,1},{require_simple_graph(s),0,1},
    {require_graph_edge_on(s),0,2},{require_graph_connected(s),0,1},{require_graph_two_connected(s),0,1},
    {require_graph_induced_edges(s),0,2},{require_finite(s),0,1},{require_cardinality(s),0,1},
    {require_drawn_primal_map(s),0,2},{require_drawn_darts(s),0,2},{require_is_finite_map(s),0,1},
    {require_empty_finite_map(s),0,0},{require_map_planar(s),0,1},{require_map_darts(s),0,1},
    {require_map_components(s),0,1},{require_map_component(s),0,2},{require_map_closed(s),0,2},
    {require_map_restriction_on(s),0,2},{require_map_restriction(s),0,2},
    {require_select(s),2,2},{require_intersection(s),0,2},{sets.Union2,0,2},{sets.Disjoint,0,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("finite-drawn-graph-euler-map");
  Symbol g = statement.x, graph = X, e = snd(graph), vertices = fst(graph), stable = pair(vertices,e);
  Symbol primal = require_drawn_primal_map(s), desired = primal_exists(stable);
  Theorem input = logic_assume(g), finite = logic_and_left(input), embed = logic_and_right(input);
  Theorem fg = fol_rewrite(finite,topology_opened(require_finite_graph(s),graph,graph));
  PrimalAssembly v = {.graph=graph,.drawing=Y,.vertexSet=vertices,.edges=e,
    .finite=finite,.embed=embed,.simple=logic_and_left(fg)};
  Symbol negative = both(g,neg(desired)), positive = both(g,desired);
  Theorem no = logic_and_right(logic_assume(negative));
  Theorem contradiction = primal_assembly_finish(&v,no);
  Theorem falsehood = logic_from_truth(negative,proof_symm(bool_evaluate(neg(boolean.False))));
  Theorem recovery = logic_contradiction(contradiction,falsehood,desired);
  Theorem cases = logic_from_truth(g,proof_symm(bool_or_complement(desired)));
  Theorem found = logic_or_cases(cases,logic_and_right(logic_assume(positive)),recovery);
  Symbol m = fol_witness(get_thm(found)->y,true);
  Theorem ready = fol_exists_eliminate(found), opened = fol_rewrite(logic_and_left(ready),topology_opened(primal,stable,m));
  Theorem raw = topology_opened(primal,graph,m);
  Theorem exact = fol_rewrite_reverse(topology_matched(opened,get_thm(raw)->f),raw);
  Theorem valid = logic_and_left(opened), planar = logic_and_right(ready);
  Symbol target = get_thm(fol_evaluate(m,fol_body(statement.y,true)))->f;
  ThmBody head = topology_application(target,boolean.And), tail = topology_application(head.y,boolean.And);
  Theorem restrictions = primal_assembly_restrictions(tail.y,m,valid,planar);
  Theorem result = fol_exists_intro(statement.y,m,topology_matched(conjoin(exact,conjoin(planar,restrictions)),target));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  return result;
}
