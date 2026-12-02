typedef struct {
  EarMap map;
  Symbol graph;
  Theorem simple, carrier, rows, edgeClosed;
} PrimalIncidence;

static Theorem primal_pair_dart(const PrimalIncidence *p, Symbol a, Symbol b, Theorem original) {
  Symbol g = get_thm(original)->x, d = pair(a,b), vertices = fst(p->graph), edges = snd(p->graph);
  Theorem endpoints = topology_implication("graph-edge-vertices",p->graph,d,
      conjoin(logic_weaken(g,p->simple),original));
  Theorem pairLaw = set_product_membership(d,vertices,vertices);
  Theorem tuple = fol_rewrite_reverse(topology_matched(conjoin(eq_under(g,d),endpoints),get_thm(pairLaw)->f),pairLaw);
  Theorem dartLaw = drawn_dart_member(d,vertices,edges);
  Theorem canonical = fol_rewrite_reverse(topology_matched(conjoin(tuple,original),get_thm(dartLaw)->f),dartLaw);
  return replace_set(d,canonical,logic_eq_symmetry(logic_weaken(g,p->carrier)));
}

static Theorem primal_edge_endpoints(Symbol graph, Symbol edge, Theorem live, Theorem simple) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(live)->x;
  Theorem props = fol_rewrite(logic_weaken(g,simple),topology_opened(require_simple_graph(s),graph,graph));
  Theorem present = guarded_all_at(props,edge,live);
  return fol_rewrite(present,topology_opened(require_graph_edge_on(s),edge,fst(graph)));
}

static Theorem primal_dart_distinct(const PrimalIncidence *p, Symbol dart, Theorem live) {
  Symbol g = get_thm(live)->x, a = fst(dart), b = snd(dart), edge = dart_edge(dart);
  Theorem inD = replace_set(dart,live,logic_weaken(g,p->carrier));
  Theorem original = logic_and_right(fol_rewrite(inD,drawn_dart_member(dart,fst(p->graph),snd(p->graph))));
  Symbol h = both(g,eq_value(a,b));
  Theorem has = primal_edge_endpoints(p->graph,edge,logic_weaken(h,original),p->simple);
  Symbol points = fol_witness(get_thm(has)->y,true), u = fst(points), v = snd(points);
  Theorem info = logic_and_right(fol_exists_eliminate(has)), alias = logic_and_right(info);
  Symbol ends[] = {u,v};
  Theorem toA[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol x = ends[j];
    Theorem there = subarc_pair_member(x,u,v,eq_under(h,x),j != 0);
    Theorem inEdge = replace_set(x,there,logic_eq_symmetry(alias));
    Theorem options = fol_rewrite(inEdge,set_upair_membership(x,a,b));
    Symbol yes = both(h,eq_value(x,a)), no = both(h,eq_value(x,b));
    Theorem reverse = logic_eq_symmetry(logic_extract(no,eq_value(a,b)));
    Theorem common = topology_equal_chain(logic_and_right(logic_assume(no)),reverse);
    toA[j] = logic_or_cases(options,logic_and_right(logic_assume(yes)),common);
  }
  Theorem same = topology_equal_chain(toA[0],logic_eq_symmetry(toA[1]));
  return topology_negate_after_contradiction(refute(same,logic_and_left(info)));
}

static Theorem primal_apart_nodes(const PrimalIncidence *p, Symbol x, Theorem live,
                                  Theorem reverseLive, Theorem row, Theorem distinct) {
  const EarMap *m = &p->map;
  Symbol g = get_thm(live)->x, reverse = at(m->e,x);
  Symbol first = map_orbit(m->d,m->n,x), second = map_orbit(m->d,m->n,reverse);
  Symbol h = both(g,eq_value(first,second));
  Theorem point = node_named_law("orbit-self",pair(m->d,m->n),x,logic_weaken(h,live));
  Theorem inOther = replace_set(x,point,logic_and_right(logic_assume(h)));
  Theorem otherRow = guarded_all_at(p->rows,reverse,logic_weaken(h,reverseLive));
  Theorem fiber = logic_and_right(logic_and_right(otherRow));
  Theorem entered = replace_set(x,inOther,fiber);
  Theorem inFiber = fol_rewrite(entered,evaluated_selection(m->d,same_tail_body(reverse),x));
  Theorem head = fol_object_congruence(logic_weaken(h,logic_and_left(row)),fst(context.Bvar0));
  Theorem equal = topology_equal_chain(logic_and_right(inFiber),head);
  return topology_negate_after_contradiction(refute(equal,logic_weaken(h,distinct)));
}

static Theorem primal_local_rows(const PrimalIncidence *p, Symbol all, bool plain, Theorem carrierEq, Theorem revEq) {
  const EarMap *m = &p->map;
  Symbol g = get_thm(p->simple)->x, x = fol_witness(all,false), z = context.Bvar0;
  ThmBody shape = topology_application(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,shape.x), reverse = at(m->e,x);
  Theorem live = logic_and_right(logic_assume(h));
  if (plain)
    live = replace_set(x,live,logic_weaken(h,carrierEq));
  live = topology_matched(live,set_in(x,m->d));
  Theorem distinct = primal_dart_distinct(p,x,live);
  Theorem row = guarded_all_at(p->rows,x,live);
  Theorem reverseLive = guarded_all_at(p->edgeClosed,x,live), result;
  if (plain) {
    Theorem revRow = guarded_all_at(p->rows,reverse,reverseLive);
    Theorem swap = fol_object_congruence(logic_and_left(row),pair(snd(z),fst(z)));
    Theorem twice = topology_equal_chain(logic_and_left(revRow),swap);
    Theorem canonical = replace_set(x,live,logic_weaken(h,p->carrier));
    Theorem prod = logic_and_left(fol_rewrite(canonical,drawn_dart_member(x,fst(p->graph),snd(p->graph))));
    Theorem pairShape = logic_and_left(fol_rewrite(prod,set_product_membership(x,fst(p->graph),fst(p->graph))));
    Theorem inverse = topology_equal_chain(twice,logic_eq_symmetry(pairShape));
    Symbol bad = both(h,eq_value(reverse,x));
    Theorem tail = fol_object_congruence(logic_eq_symmetry(logic_and_right(logic_assume(bad))),fst(z));
    Theorem head = fol_object_congruence(logic_weaken(bad,logic_and_left(row)),fst(z));
    Theorem off = topology_negate_after_contradiction(refute(topology_equal_chain(tail,head),logic_weaken(bad,distinct)));
    Theorem raw = conjoin(inverse,off);
    Symbol r = at(z,ctx_lift(x)), prop = both(eq_value(at(z,r),ctx_lift(x)),neg(eq_value(r,ctx_lift(x))));
    Theorem translate = fol_predicate_congruence(logic_eq_symmetry(logic_weaken(h,revEq)),prop);
    result = rewrite(raw,translate);
  } else {
    Theorem different = primal_apart_nodes(p,x,live,reverseLive,row,distinct);
    Theorem next = logic_and_right(row);
    result = conjoin(logic_and_left(row),conjoin(logic_and_left(next),conjoin(logic_and_right(next),different)));
  }
  return fol_all_intro(all,logic_curry(topology_matched(result,shape.y)));
}

static Theorem primal_representatives(const PrimalIncidence *p, Symbol all) {
  Symbol g = get_thm(p->simple)->x, v = fol_witness(all,false), edges = snd(p->graph);
  ThmBody row = topology_application(get_thm(fol_evaluate(v,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x);
  Theorem some = fol_rewrite(logic_and_right(logic_assume(h)),set_bigunion_membership(v,edges));
  Symbol edge = fol_witness(get_thm(some)->y,true);
  Theorem member = fol_exists_eliminate(some), original = logic_and_left(member);
  Theorem endpoints = primal_edge_endpoints(p->graph,edge,original,p->simple);
  Symbol pairOfEnds = fol_witness(get_thm(endpoints)->y,true), a = fst(pairOfEnds), b = snd(pairOfEnds);
  Theorem props = fol_exists_eliminate(endpoints), alias = logic_and_right(logic_and_right(props));
  Theorem inPair = replace_set(v,logic_and_right(member),alias);
  Theorem onEdge = rewrite(original,topology_guarded_argument(sets.In,alias,edges,false));
  Theorem options = fol_rewrite(inPair,set_upair_membership(v,a,b)), results[2];
  Symbol x[] = {a,b};
  for (unsigned j = 0; j < 2; ++j) {
    Symbol k = both(h,eq_value(v,x[j])), point = pair(x[j],x[1-j]);
    Theorem originalDart = logic_weaken(k,onEdge);
    if (j)
      originalDart = fol_rewrite(originalDart,proof_congruence(sets.In,set_upair_commutative(a,b),proof_refl(edges)));
    Theorem dart = primal_pair_dart(p,x[j],x[1-j],originalDart);
    Theorem equal = logic_eq_symmetry(logic_and_right(logic_assume(k)));
    results[j] = fol_exists_intro(row.y,point,conjoin(dart,topology_matched(equal,eq_value(fst(point),v))));
  }
  return fol_all_intro(all,logic_curry(logic_or_cases(options,results[0],results[1])));
}

static Theorem primal_original_edges(const PrimalIncidence *p, Symbol all) {
  Symbol g = get_thm(p->simple)->x, w = fol_witness(all,false), a = fst(w), b = snd(w), edges = snd(p->graph);
  ThmBody row = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x);
  Theorem original = topology_matched(logic_and_right(logic_assume(h)),set_in(set_upair(a,b),edges));
  Theorem first = primal_pair_dart(p,a,b,original);
  Theorem other = fol_rewrite(original,proof_congruence(sets.In,set_upair_commutative(a,b),proof_refl(edges)));
  Theorem second = primal_pair_dart(p,b,a,other);
  return fol_all_intro(all,logic_curry(topology_matched(conjoin(first,second),row.y)));
}

static Theorem primal_field(Symbol operation, Symbol projection, Symbol raw, Theorem normalize) {
  Symbol g = get_thm(normalize)->x;
  Theorem unfold = topology_exact_under(g,topology_opened(operation,raw,raw));
  return topology_equal_chain(unfold,fol_object_congruence(normalize,projection));
}

static Theorem drawn_primal_map_from_incidence(void) {
  DefinitionState *s = topology_state;
  require_topology_theorem(s,jordan_challenge("graph-edge-vertices"));
  const char *names[] = {"to-finite-map-identity","permutation-closed-carrier","orbit-self"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(names[j]));
  FolOperator operators[] = {{require_simple_graph(s),0,1},{require_graph_edge_on(s),0,2},{require_graph_apply(s),0,2},
    {require_finite(s),0,1},{require_is_finite_map(s),0,1},{require_drawn_darts(s),0,2},{require_finite_orbit(s),0,2},
    {require_drawn_primal_map(s),0,2},{require_permutation_on(s),0,2},{require_closed_under(s),0,2},{require_map_plain(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_to_finite_map(s),0,1},{require_select(s),2,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-primal-map-from-incidence");
  Symbol g = statement.x, x = context.Bvar0;
  Theorem given = logic_assume(g), tail = logic_and_right(given), data = logic_and_right(tail);
  Theorem valid = logic_and_left(tail), simple = logic_and_left(given), carrier = logic_and_left(data);
  PrimalIncidence p = {.map=ear_map_view(Y,valid),.graph=X,.simple=simple,.carrier=carrier,.rows=logic_and_right(data)};
  Theorem closed = node_named_law("permutation-closed-carrier",p.map.d,p.map.e,p.map.fields[0]);
  p.edgeClosed = fol_rewrite(closed,topology_opened(require_closed_under(s),p.map.d,p.map.e));
  Theorem normalize = node_named_law("to-finite-map-identity",Y,Y,valid);
  Theorem carrierEq = primal_field(require_map_darts(s),fst(x),Y,normalize);
  Theorem edgeEq = primal_field(require_map_edge(s),fst(snd(x)),Y,normalize);
  Theorem plainDefinition = topology_opened(require_map_plain(s),Y,Y);
  Theorem isPlain = primal_local_rows(&p,get_thm(plainDefinition)->f,true,carrierEq,edgeEq);
  isPlain = fol_rewrite_reverse(isPlain,plainDefinition);
  Theorem primal = topology_opened(require_drawn_primal_map(s),X,Y);
  Symbol details = get_thm(primal)->f;
  for (unsigned j = 0; j < 3; ++j)
    details = topology_application(details,boolean.And).y;
  ThmBody all = topology_application(details,boolean.And), witness = topology_application(all.y,boolean.And);
  Theorem rows = primal_local_rows(&p,all.x,false,carrierEq,edgeEq);
  Theorem representatives = primal_representatives(&p,witness.x);
  Theorem originalEdges = primal_original_edges(&p,witness.y);
  Theorem packing = conjoin(valid,conjoin(isPlain,conjoin(carrier,conjoin(rows,conjoin(representatives,originalEdges)))));
  Theorem result = fol_rewrite_reverse(topology_matched(packing,get_thm(primal)->f),primal);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  return result;
}
