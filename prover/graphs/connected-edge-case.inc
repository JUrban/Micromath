static Theorem partition_forced_pair(Symbol triple, Symbol a, Symbol b, Symbol point,
                                     Theorem ends, Theorem distinct, Theorem member, Theorem noTriple) {
  Symbol g = get_thm(member)->x, carrier = set_upair(a,b), on = set_in(point,carrier), h = both(g,neg(on));
  Theorem absent = fol_rewrite(logic_and_right(logic_assume(h)),proof_diagonal_congruence(boolean.Not,set_upair_membership(point,a,b)));
  absent = fol_rewrite(absent,bool_not_or(eq_value(point,a),eq_value(point,b)));
  Theorem aAway = fol_rewrite(logic_and_left(absent),proof_diagonal_congruence(boolean.Not,eq_symmetric_values(point,a)));
  Theorem bAway = fol_rewrite(logic_and_right(absent),proof_diagonal_congruence(boolean.Not,eq_symmetric_values(point,b)));
  Theorem typed = together(logic_weaken(h,logic_and_left(ends)),
      together(logic_weaken(h,logic_and_right(ends)),logic_weaken(h,member)));
  Theorem different = together(logic_weaken(h,distinct),together(aAway,bAway));
  Theorem found = fol_exists_intro(triple,pair(a,pair(b,point)),together(typed,different));
  Theorem falsehood = logic_contradiction(found,logic_weaken(h,noTriple),boolean.False);
  Theorem twice = topology_negate_after_contradiction(falsehood);
  return fol_rewrite(twice,proof_equation_symm(proof_instantiate(boolean.involution,on,on)));
}

static Theorem partition_single_edge(Symbol graph, Symbol triple, Symbol goal, Theorem nonempty, Theorem simple, Theorem noTriple) {
  Symbol g = get_thm(noTriple)->x, e = snd(graph), edge = set_nonempty_witness(e), v = fst(graph), one = set_singleton(edge);
  ClosedSidePartition view = {.graph=graph,.vertexSet=v,.simple=simple};
  Theorem member = apply_law(set_nonempty_member(e),logic_weaken(g,nonempty));
  Theorem first = partition_ends(&view,edge,member);
  Symbol w = fol_witness(get_thm(first)->y,true), a = fst(w), b = snd(w), pairEdge = set_upair(a,b);
  Theorem chosen = fol_exists_eliminate(first), typed = logic_and_left(chosen), row = logic_and_right(chosen);
  Theorem apart = logic_and_left(row), exact = logic_and_right(row);
  Symbol x = set_subset_witness(e,one), h = both(g,set_in(x,e));
  Theorem aPair = partition_ends(&view,x,logic_and_right(logic_assume(h)));
  Symbol ends = fol_witness(get_thm(aPair)->y,true), u = fst(ends), z = snd(ends), other = set_upair(u,z);
  Theorem details = fol_exists_eliminate(aPair), points = logic_and_left(details), more = logic_and_right(details);
  Theorem onA = partition_forced_pair(triple,a,b,u,typed,apart,logic_and_left(points),noTriple);
  Theorem onB = partition_forced_pair(triple,a,b,z,typed,apart,logic_and_right(points),noTriple);
  Theorem forward = apply_law(set_upair_subset(u,z,pairEdge),together(onA,onB));
  Theorem reverse = apply_law(set_upair_exhaust(a,b,u,z),together(onA,together(onB,logic_and_left(more))));
  Theorem equal = fol_rewrite(together(forward,reverse),set_extensionality(other,pairEdge));
  Theorem same = topology_equal_chain(logic_and_right(more),topology_equal_chain(equal,logic_eq_symmetry(logic_weaken(h,exact))));
  Theorem inSingleton = fol_rewrite_reverse(same,set_singleton_membership(x,edge));
  Theorem subset = set_subset_intro(e,one,logic_curry(inSingleton));
  Theorem only = apply_law(set_singleton_subset_member(edge,e),member);
  Theorem identity = fol_rewrite(together(subset,only),set_extensionality(e,one));
  return fol_exists_intro(goal,edge,identity);
}

static Theorem graph_connected_edge_case(void) {
  DefinitionState *s = topology_state;
  ComponentScopes base;
  component_scopes(&base);
  FolOperator operators[] = {{require_graph_edge_on(s),0,2},{require_select(s),2,2},{require_graph_two_connected(s),0,1}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = goal("graph-connected-edge-case");
  Symbol g = statement.x, graph = X, op = require_graph_two_connected(s);
  Theorem def = topology_opened(op,graph,graph);
  ThmBody facts = topology_application(get_thm(def)->f,boolean.And), tail = topology_application(facts.y,boolean.And);
  ThmBody result = topology_application(statement.y,boolean.Or), other = topology_application(result.y,boolean.Or);
  Symbol many = both(g,facts.x), few = both(g,neg(facts.x)), all = both(many,tail.y), missing = both(many,neg(tail.y));
  Theorem input = logic_assume(g), simple = logic_and_left(input), rest = logic_and_right(input);
  Theorem good = together(logic_extract(all,facts.x),together(logic_weaken(all,logic_and_left(rest)),
      logic_and_right(logic_assume(all))));
  Theorem two = fol_rewrite_reverse(topology_matched(good,get_thm(def)->f),def);
  Theorem twoCase = logic_or_intro(topology_matched(two,result.x),result.y,false);
  Theorem pick = partition_failed_all(tail.y,logic_and_right(logic_assume(missing)));
  Theorem cut = logic_or_intro(topology_matched(pick,other.y),other.x,true);
  Theorem cutCase = logic_or_intro(cut,result.x,true);
  Theorem one = partition_single_edge(graph,facts.x,other.x,logic_and_right(rest),simple,logic_and_right(logic_assume(few)));
  Theorem bridge = logic_or_intro(logic_or_intro(one,other.y,false),result.x,true);
  Theorem division = logic_from_truth(many,proof_symm(bool_or_complement(tail.y)));
  Theorem above = logic_or_cases(division,twoCase,cutCase);
  Theorem size = logic_from_truth(g,proof_symm(bool_or_complement(facts.x)));
  Theorem proof = logic_or_cases(size,above,bridge);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  component_end(&base);
  return proof;
}
