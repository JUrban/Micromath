static Theorem graph_induced_simple(void) {
  DefinitionState *s = topology_state;
  ComponentScopes scopes;
  component_scopes(&scopes);
  FolFold extra;
  fol_fold_begin(&extra,require_graph_edge_on(s));
  ThmBody claim = goal("graph-induced-simple");
  Symbol g = claim.x, edges = snd(X), original = fst(X), newEdges = term(require_graph_induced_edges(s),edges,Y);
  Symbol simple = require_simple_graph(s), on = require_graph_edge_on(s), child = pair(Y,newEdges);
  Theorem target = topology_opened(simple,child,child);
  Symbol all = get_thm(target)->f, edge = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(edge,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x);
  Theorem select = topology_opened(require_graph_induced_edges(s),edges,Y);
  Theorem evidence = fol_rewrite(logic_and_right(logic_assume(h)),selected_member(edge,select));
  Theorem graph = fol_rewrite(logic_extract(h,g),topology_opened(simple,X,X));
  Theorem old = every_at(graph,edge,logic_and_left(evidence));
  Theorem oldEdge = fol_rewrite(old,topology_opened(on,edge,original));
  Theorem newEdge = topology_opened(on,edge,Y);
  Symbol w = fol_witness(get_thm(oldEdge)->y,true), a = fst(w), b = snd(w);
  Theorem pairData = fol_exists_eliminate(oldEdge), records = logic_and_right(pairData);
  Symbol p[] = {a,b};
  Theorem in[2];
  for (unsigned j = 0; j < 2; ++j) {
    Theorem self = topology_exact_under(h,proof_refl(p[j]));
    Theorem either = logic_or_intro(self,eq_value(p[j],p[1-j]),j != 0);
    Theorem side = fol_rewrite_reverse(either,set_upair_membership(p[j],a,b));
    Theorem onEdge = word_rewrite_member(p[j],side,logic_eq_symmetry(logic_and_right(records)));
    in[j] = topology_subset_member(p[j],edge,Y,logic_and_right(evidence),onEdge);
  }
  Theorem packed = fol_exists_intro(get_thm(newEdge)->f,w,together(together(in[0],in[1]),records));
  Theorem shown = fol_rewrite_reverse(packed,newEdge);
  Theorem solved = fol_all_intro(all,logic_curry(topology_matched(shown,row.y)));
  Theorem result = topology_matched(fol_rewrite_reverse(solved,target),claim.y);
  fol_fold_end(&extra);
  component_end(&scopes);
  return result;
}

static Theorem graph_crossing_contradiction(Symbol graph, Symbol set, Symbol g, Symbol output,
                                            Theorem premise) {
  DefinitionState *s = topology_state;
  Symbol failure = both(g,neg(output)), d = snd(graph), v = fst(graph), op = require_graph_closed_vertices(s);
  Theorem connected = logic_weaken(failure,logic_and_left(premise)), facts = logic_and_right(premise);
  Theorem subset = logic_weaken(failure,logic_and_left(facts)), marks = logic_and_right(facts);
  Symbol a, b;
  ThmBody source = topology_application(get_thm(logic_and_left(marks))->y,sets.In);
  ThmBody dest = topology_application(get_thm(logic_and_left(logic_and_right(marks)))->y,sets.In);
  a = source.x;
  b = dest.x;
  Theorem inSet = logic_weaken(failure,logic_and_left(marks));
  Theorem off = logic_weaken(failure,logic_and_right(logic_and_right(marks)));
  Theorem atB = logic_weaken(failure,logic_and_left(logic_and_right(marks)));
  Theorem definition = topology_opened(op,d,set);
  Symbol all = get_thm(definition)->f, w = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(failure,row.x), yes = both(h,row.y), no = both(h,neg(row.y));
  Theorem incident = logic_weaken(no,logic_and_right(logic_assume(h)));
  Theorem negative = logic_and_right(logic_assume(no));
  Theorem contradiction = fol_exists_intro(output,w,topology_matched(together(logic_and_left(incident),
      together(logic_and_right(incident),negative)),get_thm(fol_evaluate(w,fol_body(output,true)))->f));
  Theorem falseCase = logic_contradiction(contradiction,logic_extract(no,neg(output)),row.y);
  Theorem options = logic_from_truth(h,proof_symm(bool_or_complement(row.y)));
  Theorem one = logic_or_cases(options,logic_and_right(logic_assume(yes)),falseCase);
  Theorem closed = fol_rewrite_reverse(fol_all_intro(all,logic_curry(one)),definition);

  Theorem fa = topology_subset_member(a,set,v,subset,inSet);
  Theorem every = fol_rewrite(connected,topology_opened(require_graph_connected(s),graph,graph));
  Theorem inComponent = every_at(every,pair(a,b),together(fa,atB));
  Theorem contained = topology_implication("graph-component-least",graph,pair(a,set),together(together(subset,inSet),closed));
  Theorem belongs = topology_subset_member(b,component(graph,a),set,contained,inComponent);
  return logic_contradiction(belongs,topology_matched(off,neg(get_thm(belongs)->y)),output);
}

static Theorem graph_connected_crossing_edge(void) {
  DefinitionState *s = topology_state;
  require_topology_theorem(s,jordan_challenge("graph-component-least"));
  ComponentScopes scopes;
  component_scopes(&scopes);
  ThmBody claim = goal("graph-connected-crossing-edge");
  Symbol g = claim.x, yes = both(g,claim.y);
  Theorem negative = graph_crossing_contradiction(X,fst(Y),g,claim.y,logic_assume(g));
  Theorem options = logic_from_truth(g,proof_symm(bool_or_complement(claim.y)));
  Theorem result = logic_or_cases(options,logic_and_right(logic_assume(yes)),negative);
  component_end(&scopes);
  return result;
}
