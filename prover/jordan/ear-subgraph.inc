static Theorem draw_path_widen_rows(Symbol all, Symbol seq, Symbol domain, Symbol from, Symbol to, bool edges,
                                    Theorem source, Theorem inclusion) {
  Symbol g = get_thm(source)->x, i = fol_witness(all,false), h = both(g,set_in(i,domain)), x = at(seq,i);
  Symbol object = edges ? set_upair(x,at(seq,step_index(i))) : x;
  Theorem points = guarded_all_at(source,i,logic_and_right(logic_assume(h)));
  Theorem member = sub_at(object,from,to,inclusion,topology_matched(points,set_in(object,from)));
  return fol_all_intro(all,logic_curry(member));
}

static Theorem drawn_ear_supergraph(void) {
  DefinitionState *s = topology_state;
  require_topology_theorem(s,jordan_challenge("graph-active-edge-subgraph"));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_simple_graph(s),0,1},{require_drawn_ear(s),0,2},
    {require_drawn_path_edges(s),0,1},{sets.Image,2,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-ear-supergraph");
  Symbol g = statement.x, graph = fst(X), r = snd(X), kept = fst(Y), path = snd(Y), v = set_bigunion(r);
  Symbol sub = pair(v,r), ear = require_drawn_ear(s), pathOp = require_drawn_vertex_path(s);
  Theorem input = logic_assume(g), tail = logic_and_right(input), includes = logic_and_left(tail);
  Theorem typed = topology_implication("graph-active-edge-subgraph",graph,r,conjoin(logic_and_left(input),includes));
  Theorem record = fol_rewrite(logic_and_right(tail),topology_opened(ear,pair(sub,kept),path));
  Theorem inSubgraph = logic_and_left(record), saved = logic_and_right(record);
  DrawnPath p = path_index_view(pair(sub,path),inSubgraph);
  Theorem pathProof = fol_rewrite(inSubgraph,topology_opened(pathOp,sub,path));
  Theorem widen = topology_opened(pathOp,graph,path);
  Symbol h = get_thm(widen)->f;
  for (unsigned j = 0; j < 2; ++j)
    h = topology_application(h,boolean.And).y;
  ThmBody rows = topology_application(h,boolean.And);
  Theorem vertices = draw_path_widen_rows(rows.x,p.seq,p.vertices,v,fst(graph),false,p.vertexFacts,logic_and_right(typed));
  Theorem edges = draw_path_widen_rows(rows.y,p.seq,p.indices,r,snd(graph),true,p.edgeFacts,includes);
  Theorem unchanged = logic_and_left(logic_and_right(pathProof));
  Theorem rebuilt = conjoin(logic_and_left(pathProof),conjoin(unchanged,conjoin(vertices,edges)));
  Theorem pathInGraph = fol_rewrite_reverse(topology_matched(rebuilt,get_thm(widen)->f),widen);
  Theorem earDef = topology_opened(ear,pair(graph,kept),path);
  Theorem earInGraph = fol_rewrite_reverse(topology_matched(conjoin(pathInGraph,saved),get_thm(earDef)->f),earDef);
  Theorem use = drawn_path_edge_support(&p,path,unary(require_drawn_path_edges(s),path),r,g);
  Theorem result = topology_matched(conjoin(earInGraph,use),statement.y);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return result;
}
