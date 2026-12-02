typedef struct {
  Symbol input, carrier, edges, vertexSet;
  DrawnPath path;
  Theorem pathProof;
} PathCarrier;

static Theorem path_dart_finite(const PathCarrier *p, Theorem finiteGraph) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(finiteGraph)->x, v = p->vertexSet, d = p->carrier, product = term(sets.CartProd,v,v);
  Theorem parts = fol_rewrite(finiteGraph,topology_opened(require_finite_graph(s),fst(p->input),fst(p->input)));
  Theorem vertices = logic_and_right(parts);
  Theorem finite = logic_and_left(apply(conjoin(vertices,vertices),topology_cardinal_truth("finite-product",v,v)));
  Symbol dart = set_subset_witness(d,product), h = both(g,set_in(dart,d));
  Theorem available = fol_rewrite(logic_and_right(logic_assume(h)),drawn_dart_member(dart,v,p->edges));
  Theorem inclusion = set_subset_intro(d,product,logic_curry(logic_and_left(available)));
  return apply(conjoin(finite,inclusion),topology_cardinal_truth("finite-subset",d,product));
}

static Symbol reverse_dart(Symbol dart) { return pair(snd(dart),fst(dart)); }

static Theorem path_dart_extend_index(const PathCarrier *p, Symbol dart, Symbol i, bool backward,
                                      Theorem typed, Theorem order) {
  Symbol g = get_thm(typed)->x, seq = p->path.seq;
  Theorem law = topology_implication("drawn-path-darts",p->input,dart,logic_weaken(g,p->pathProof));
  ThmBody shape = topology_application(get_thm(law)->y,equality_axioms.Eq);
  Symbol other = eq_value(dart,directed_path_dart(seq,i,!backward));
  Theorem witness = fol_exists_intro(shape.y,i,conjoin(typed,logic_or_intro(order,other,backward)));
  return topology_matched(rewrite(witness,logic_eq_symmetry(law)),set_in(dart,p->carrier));
}

static Theorem path_dart_reverse(const PathCarrier *p, Symbol dart, Theorem member) {
  Symbol g = get_thm(member)->x, seq = p->path.seq, reverse = reverse_dart(dart);
  Theorem law = topology_implication("drawn-path-darts",p->input,dart,logic_weaken(g,p->pathProof));
  Theorem location = rewrite(member,law);
  Symbol i = fol_witness(get_thm(location)->y,true);
  Theorem fields = fol_exists_eliminate(location), typed = topology_matched(logic_and_left(fields),set_in(i,p->path.indices));
  Symbol dirs[] = {directed_path_dart(seq,i,false),directed_path_dart(seq,i,true)};
  Symbol choices[] = {eq_value(dart,dirs[0]),eq_value(dart,dirs[1])};
  Theorem alternatives = topology_matched(logic_and_right(fields),term(boolean.Or,choices[0],choices[1]));
  Theorem result[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = both(g,choices[k]);
    Theorem ordered = logic_and_right(logic_assume(h));
    Theorem reversed = topology_matched(fol_object_congruence(ordered,reverse_dart(context.Bvar0)),eq_value(reverse,dirs[1-k]));
    Theorem live = path_dart_extend_index(p,reverse,i,k == 0,logic_weaken(h,typed),reversed);
    Theorem restored = topology_matched(fol_object_congruence(reversed,reverse_dart(context.Bvar0)),
                                        eq_value(reverse_dart(reverse),dirs[k]));
    result[k] = conjoin(live,topology_equal_chain(restored,logic_eq_symmetry(ordered)));
  }
  return logic_or_cases(alternatives,result[0],result[1]);
}

static Theorem path_edge_involution(const PathCarrier *p, Symbol edge, Symbol body, Symbol guard) {
  Symbol d = p->carrier, all = involution_rows(d,edge), dart = fol_witness(all,false), reversed = reverse_dart(dart);
  ThmBody row = topology_application(get_thm(fol_evaluate(dart,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(guard,row.x);
  Theorem member = topology_matched(logic_and_right(logic_assume(h)),set_in(dart,d));
  Theorem info = path_dart_reverse(p,dart,member);
  Theorem reverseIn = logic_and_left(info);
  Theorem read = topology_finite_label_value(d,body,dart,member);
  Theorem live = rewrite(reverseIn,topology_guarded_argument(sets.In,logic_eq_symmetry(read),d,false));
  Theorem returning = topology_finite_label_value(d,body,reversed,reverseIn);
  Theorem composition = topology_guarded_argument(require_graph_apply(topology_state),read,edge,true);
  Theorem twice = topology_equal_chain(topology_equal_chain(composition,returning),logic_and_right(info));
  return fol_all_intro(all,logic_curry(topology_matched(conjoin(live,twice),row.y)));
}

typedef struct {
  Symbol darts, edge, node, face;
  Theorem valid, edgeRows, nodeRows, faceClosed, composition;
} PathMap;

static PathMap path_make_map(const PathCarrier *p, Symbol edge, Symbol node, Theorem finite, Theorem ePerm,
                             Theorem nPerm, Theorem edgeRows, Theorem nodeRows) {
  DefinitionState *s = topology_state;
  Symbol op = require_map_from_edge_node(s), d = p->carrier, fields = pair(d,pair(edge,node));
  Theorem result = node_named_law("map-from-edge-node",fields,Y,conjoin(finite,conjoin(ePerm,nPerm)));
  Theorem valid = logic_and_left(result), definition = topology_opened(op,fields,fields);
  Symbol map = get_thm(definition)->f, predicate = require_is_finite_map(s);
  valid = fol_rewrite(valid,proof_diagonal_congruence(predicate,definition));
  Symbol f = snd(snd(snd(map)));
  Symbol direct = pair(d,pair(edge,pair(node,f)));
  valid = topology_matched(valid,unary(predicate,direct));
  Theorem facts = fol_rewrite(valid,topology_opened(predicate,direct,direct));
  for (unsigned i = 0; i < 3; ++i) facts = logic_and_right(facts);
  Theorem faceClosed = node_named_law("permutation-closed-carrier",d,f,logic_and_left(facts));
  Symbol closed = require_closed_under(s);
  faceClosed = fol_rewrite(faceClosed,topology_opened(closed,d,f));
  return (PathMap){d,edge,node,f,valid,edgeRows,nodeRows,faceClosed,logic_and_right(facts)};
}

static Theorem path_face_step(const PathMap *p, Symbol dart, Theorem member) {
  Symbol applyOp = require_graph_apply(topology_state), f = p->face, n = p->node, e = at(p->edge,dart);
  Symbol fx = at(f,dart);
  Theorem reversed = guarded_all_at(p->edgeRows,dart,member);
  Theorem onEdge = logic_and_left(reversed), twice = logic_and_right(reversed);
  Theorem composite = guarded_all_at(p->composition,e,onEdge);
  Theorem remove = topology_guarded_argument(applyOp,twice,f,true);
  remove = topology_guarded_argument(applyOp,remove,n,true);
  Theorem atPoint = topology_equal_chain(logic_eq_symmetry(remove),composite);
  Theorem live = guarded_all_at(p->faceClosed,dart,member);
  Theorem node = guarded_all_at(p->nodeRows,fx,live);
  Theorem restored = logic_and_left(logic_and_right(node));
  Theorem applyNode = topology_guarded_argument(applyOp,atPoint,n,true);
  return topology_equal_chain(logic_eq_symmetry(restored),applyNode);
}

static Theorem path_map_contract(const PathMap *p, Symbol edgeBody, Symbol all, Symbol guard) {
  Symbol w = fol_witness(all,false), e = at(p->edge,w);
  ThmBody row = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(guard,row.x);
  Theorem member = topology_matched(logic_and_right(logic_assume(h)),set_in(w,p->darts));
  Theorem reversed = topology_finite_label_value(p->darts,edgeBody,w,member);
  Theorem face = path_face_step(p,w,member);
  Theorem live = logic_and_left(guarded_all_at(p->edgeRows,w,member));
  Theorem nodeTail = logic_and_left(guarded_all_at(p->nodeRows,e,live));
  Theorem faceTail = topology_equal_chain(fol_object_congruence(face,fst(context.Bvar0)),nodeTail);
  Theorem readHead = topology_matched(fol_object_congruence(reversed,fst(context.Bvar0)),eq_value(fst(e),snd(w)));
  faceTail = topology_equal_chain(topology_matched(faceTail,eq_value(fst(at(p->face,w)),fst(e))),readHead);
  Theorem nodeData = logic_and_right(logic_and_right(guarded_all_at(p->nodeRows,w,member)));
  Theorem result = conjoin(reversed,conjoin(face,conjoin(faceTail,nodeData)));
  return fol_all_intro(all,logic_curry(topology_matched(result,row.y)));
}

static Theorem drawn_path_map(void) {
  DefinitionState *s = topology_state;
  require_topology_theorem(s,jordan_challenge("drawn-path-node-permutation"));
  require_topology_theorem(s,jordan_challenge("drawn-path-darts"));
  const char *names[] = {"map-from-edge-node","permutation-closed-carrier"};
  for (unsigned i = 0; i < sizeof names / sizeof *names; ++i)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(names[i]));
  (void)topology_cardinal_truth("finite-product",X,Y);
  (void)topology_cardinal_truth("finite-subset",X,Y);
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_darts(s),0,2},{require_drawn_path_edges(s),0,1},{require_permutation_on(s),0,2},
    {require_finite(s),0,1},{require_finite_graph(s),0,1},{require_is_finite_map(s),0,1},{require_closed_under(s),0,2},
    {require_finite_orbit(s),0,2},{require_map_from_edge_node(s),0,1}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-path-map");
  Symbol g = statement.x, data = pair(X,Y), vertexSet = fst(X), edges = unary(require_drawn_path_edges(s),Y);
  Symbol d = drawn_dart_set(vertexSet,edges), edgeBody = reverse_dart(context.Bvar0), edge = fun_graph(s,d,edgeBody);
  Theorem input = logic_assume(g), typedPath = logic_and_right(input);
  PathCarrier path = {data,d,edges,vertexSet,path_index_view(data,typedPath),typedPath};
  Theorem finite = path_dart_finite(&path,logic_and_left(input));
  Theorem edgeRows = path_edge_involution(&path,edge,edgeBody,g);
  Theorem edgePerm = involutive_graph_permutation(d,edge,edgeBody,edgeRows);
  Theorem nodes = topology_implication("drawn-path-node-permutation",X,Y,typedPath);
  Symbol node = fol_witness(get_thm(nodes)->y,true);
  Theorem known = fol_exists_eliminate(nodes);
  PathMap map = path_make_map(&path,edge,node,finite,edgePerm,logic_and_left(known),edgeRows,logic_and_right(known));
  Symbol witness = pair(edge,pair(node,map.face));
  ThmBody evaluated = topology_application(get_thm(fol_evaluate(witness,fol_body(statement.y,true)))->f,boolean.And);
  Theorem rows = path_map_contract(&map,edgeBody,evaluated.y,g);
  Theorem result = fol_exists_intro(statement.y,witness,conjoin(map.valid,rows));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return result;
}
