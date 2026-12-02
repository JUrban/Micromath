static Symbol drawn_dart_set(Symbol vertices, Symbol edges) {
  return term(require_drawn_darts(topology_state),vertices,edges);
}

static Symbol dart_edge(Symbol dart) {
  return set_upair(fst(dart),snd(dart));
}

static Theorem drawn_dart_member(Symbol dart, Symbol vertices, Symbol edges) {
  Theorem definition = topology_opened(require_drawn_darts(topology_state),vertices,edges);
  Theorem inSelection = proof_congruence(sets.In,proof_refl(dart),definition);
  ThmBody terms = topology_application(get_thm(definition)->f,require_select(topology_state));
  Theorem membership = set_select_membership(dart,terms.x,terms.y);
  Theorem evaluation = fol_evaluate(dart,terms.y);
  Theorem chosen = proof_congruence(boolean.And,proof_refl(set_in(dart,terms.x)),evaluation);
  return topology_chain(inSelection,topology_chain(membership,chosen));
}

static Theorem drawn_dart_union_subset(Symbol vertices, const Symbol edges[2], bool fromUnion) {
  Symbol a = edges[0], b = edges[1], merged = set_union2(a,b);
  Symbol blocks[] = {drawn_dart_set(vertices,a),drawn_dart_set(vertices,b)};
  Symbol separated = set_union2(blocks[0],blocks[1]), combined = drawn_dart_set(vertices,merged);
  Symbol source = fromUnion ? combined : separated, target = fromUnion ? separated : combined;
  Symbol dart = set_subset_witness(source,target), g = set_in(dart,source), edge = dart_edge(dart);
  Theorem member = logic_assume(g), result;
  Theorem combinedLaw = drawn_dart_member(dart,vertices,merged);
  Theorem separateLaw = set_union2_membership(dart,blocks[0],blocks[1]);
  if (fromUnion) {
    Theorem fields = fol_rewrite(member,combinedLaw), live = logic_and_left(fields);
    Theorem choices = fol_rewrite(logic_and_right(fields),set_union2_membership(edge,a,b));
    Theorem sub[2];
    for (unsigned i = 0; i < 2; ++i) {
      Symbol v = set_in(edge,edges[i]), h = both(g,v);
      Theorem chosen = conjoin(logic_weaken(h,live),logic_and_right(logic_assume(h)));
      Theorem inBlock = fol_rewrite_reverse(chosen,drawn_dart_member(dart,vertices,edges[i]));
      sub[i] = logic_or_intro(inBlock,set_in(dart,blocks[1-i]),i == 1);
    }
    result = fol_rewrite_reverse(logic_or_cases(choices,sub[0],sub[1]),separateLaw);
  } else {
    Theorem choices = fol_rewrite(member,separateLaw), sub[2];
    for (unsigned i = 0; i < 2; ++i) {
      Symbol v = set_in(dart,blocks[i]), h = both(g,v);
      Theorem fields = fol_rewrite(logic_and_right(logic_assume(h)),drawn_dart_member(dart,vertices,edges[i]));
      Theorem inEdgeSet = logic_or_intro(logic_and_right(fields),set_in(edge,edges[1-i]),i == 1);
      inEdgeSet = fol_rewrite_reverse(inEdgeSet,set_union2_membership(edge,a,b));
      sub[i] = fol_rewrite_reverse(conjoin(logic_and_left(fields),inEdgeSet),combinedLaw);
    }
    result = logic_or_cases(choices,sub[0],sub[1]);
  }
  return set_subset_intro(source,target,logic_curry(logic_weaken(both(boolean.True,g),result)));
}

static Theorem drawn_dart_disjoint(Symbol vertices, const Symbol edges[2]) {
  Symbol a = edges[0], b = edges[1], d0 = drawn_dart_set(vertices,a), d1 = drawn_dart_set(vertices,b);
  Symbol g = set_disjoint(a,b);
  Theorem definition = set_disjoint_definition(d0,d1);
  Symbol all = get_thm(definition)->f, dart = fol_witness(all,false), edge = dart_edge(dart);
  Symbol h = both(g,set_in(dart,d0)), k = both(h,set_in(dart,d1));
  Theorem inFirst = logic_extract(k,set_in(dart,d0)), inSecond = logic_and_right(logic_assume(k));
  Theorem first = logic_and_right(fol_rewrite(inFirst,drawn_dart_member(dart,vertices,a)));
  Theorem second = logic_and_right(fol_rewrite(inSecond,drawn_dart_member(dart,vertices,b)));
  Theorem absent = set_disjoint_member(a,b,edge,logic_extract(k,g),first);
  Theorem falsehood = logic_contradiction(second,absent,boolean.False);
  Theorem notMember = topology_negate_after_contradiction(falsehood);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(notMember)),definition);
}

static Theorem drawn_darts_edge_partition(void) {
  FolFold uniform[12];
  topology_uniform_scopes(uniform);
  FolOperator operators[] = {{require_drawn_darts(topology_state),0,2}};
  FolFold fold;
  fol_operators_begin(&fold,1,operators);
  Symbol edges[] = {fst(Y),snd(Y)};
  Symbol separated = set_union2(drawn_dart_set(X,edges[0]),drawn_dart_set(X,edges[1]));
  Symbol combined = drawn_dart_set(X,set_union2(edges[0],edges[1]));
  Theorem unionPart = fol_rewrite(conjoin(drawn_dart_union_subset(X,edges,true),drawn_dart_union_subset(X,edges,false)),
                                  set_extensionality(combined,separated));
  Theorem disjointPart = drawn_dart_disjoint(X,edges);
  Theorem result = conjoin(unionPart,logic_from_truth(boolean.True,proof_equation(disjointPart)));
  fol_operators_end(&fold,1);
  topology_uniform_end(uniform);
  return logic_close(result);
}
