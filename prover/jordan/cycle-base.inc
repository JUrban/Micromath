static Theorem cycle_old_vertex(Symbol vertex, Symbol a, Symbol b, Theorem offA, Theorem offB) {
  Theorem absent = fol_rewrite_reverse(conjoin(offA,offB),bool_not_or(eq_value(vertex,a),eq_value(vertex,b)));
  return fol_rewrite_reverse(absent,proof_diagonal_congruence(boolean.Not,set_upair_membership(vertex,a,b)));
}

static Theorem cycle_third_outside_edge(Symbol a, Symbol u, Symbol b, Symbol c, Theorem three, Theorem distinct) {
  Symbol g = get_thm(three)->x, e = set_upair(a,u), pairEq = eq_value(b,u);
  Symbol body = quant_exists_and(set_in(context.Bvar0,ctx_lift(fst(X))),neg(set_in(context.Bvar0,ctx_lift(e))));
  Symbol h = both(g,pairEq), k = both(g,neg(pairEq));
  Theorem vertices = logic_and_right(three), diffs = logic_and_right(distinct);
  Theorem bA = neg_eq_flip(a,b,logic_weaken(k,logic_and_left(distinct)));
  Theorem cA = neg_eq_flip(a,c,logic_weaken(h,logic_and_left(diffs)));
  Theorem cB = neg_eq_flip(b,c,logic_weaken(h,logic_and_right(diffs)));
  Theorem cU = rewrite(cB,fol_object_congruence(logic_and_right(logic_assume(h)),
      neg(eq_value(ctx_lift(c),context.Bvar0))));
  Theorem left = fol_exists_intro(body,c,conjoin(logic_weaken(h,logic_and_right(vertices)),cycle_old_vertex(c,a,u,cA,cU)));
  Theorem right = fol_exists_intro(body,b,conjoin(logic_weaken(k,logic_and_left(vertices)),
      cycle_old_vertex(b,a,u,bA,logic_and_right(logic_assume(k)))));
  return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(pairEq))),left,right);
}

static Theorem drawn_two_connected_cycle_ear(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"graph-connected-crossing-edge","graph-edge-vertices","drawn-ear-exists"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_topology_theorem(s,jordan_challenge(names[j]));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_simple_graph(s),0,1},{require_graph_two_connected(s),0,1},
    {require_graph_connected(s),0,1},{require_drawn_ear(s),0,2}};
  FolFold extra[4];
  fol_operators_begin(extra,4,operators);
  ThmBody statement = law("drawn-two-connected-cycle-ear");
  Symbol g = statement.x, vertices = fst(X), edges = snd(X), op = require_graph_two_connected(s);
  Theorem given = logic_assume(g), simple = logic_and_left(given), two = logic_and_right(given);
  Theorem opened = fol_rewrite(two,topology_opened(op,X,X));
  Theorem three = logic_and_left(opened), connected = logic_and_left(logic_and_right(opened));
  Symbol group = fol_witness(get_thm(three)->y,true), a = fst(group), b = fst(snd(group)), c = snd(snd(group));
  Theorem witnesses = fol_exists_eliminate(three), belongs = logic_and_left(witnesses), distinct = logic_and_right(witnesses);
  Symbol one = set_singleton(a);
  Theorem subset = apply(logic_and_left(belongs),set_singleton_subset_member(a,vertices));
  Theorem first = fol_rewrite_reverse(eq_under(g,a),set_singleton_membership(a,a));
  Theorem bNe = neg_eq_flip(a,b,logic_and_left(distinct));
  Theorem bAway = fol_rewrite_reverse(bNe,proof_diagonal_congruence(boolean.Not,set_singleton_membership(b,a)));
  Theorem args = conjoin(connected,conjoin(subset,conjoin(first,conjoin(logic_and_left(logic_and_right(belongs)),bAway))));
  Theorem witness = topology_implication("graph-connected-crossing-edge",X,pair(one,pair(a,b)),args);
  Symbol pair0 = fol_witness(get_thm(witness)->y,true), left = fst(pair0), u = snd(pair0);
  Theorem fields = fol_exists_eliminate(witness), pairData = logic_and_right(fields);
  Theorem firstEq = fol_rewrite(logic_and_left(pairData),set_singleton_membership(left,a));
  Symbol edge = set_upair(a,u), kept = set_singleton(edge);
  Theorem actual = fol_object_congruence(firstEq,set_upair(context.Bvar0,ctx_lift(u)));
  Theorem eIn = rewrite(logic_and_left(fields),topology_guarded_argument(sets.In,actual,edges,false));
  Theorem vertexData = topology_implication("graph-edge-vertices",X,pair(a,u),conjoin(simple,eIn));
  Theorem eSub = apply(vertexData,set_upair_subset(a,u,vertices));
  Theorem vIn = subarc_pair_member(a,a,u,eq_under(g,a),false);
  Theorem third = cycle_third_outside_edge(a,u,b,c,belongs,distinct);
  Symbol x = fol_witness(get_thm(third)->y,true);
  Theorem target = fol_exists_eliminate(third);
  Theorem another = topology_implication("graph-connected-crossing-edge",X,pair(edge,pair(a,x)),
      conjoin(connected,conjoin(eSub,conjoin(vIn,target))));
  Symbol pair1 = fol_witness(get_thm(another)->y,true), w = snd(pair1), e1 = dart_edge(pair1);
  Theorem more = fol_exists_eliminate(another), connects = logic_and_right(more);
  Symbol h = both(g,eq_value(kept,edges));
  Theorem duplicate = replace_set(e1,logic_weaken(h,logic_and_left(more)),logic_eq_symmetry(logic_and_right(logic_assume(h))));
  Theorem coincides = fol_rewrite(duplicate,set_singleton_membership(e1,edge));
  Theorem far = subarc_pair_member(w,fst(pair1),w,eq_under(h,w),true);
  Theorem forced = replace_set(w,far,coincides);
  Theorem proper = topology_negate_after_contradiction(refute(forced,logic_weaken(h,logic_and_right(connects))));
  Theorem inKept = fol_rewrite_reverse(eq_under(g,edge),set_singleton_membership(edge,edge));
  Theorem nonempty = set_member_nonempty(kept,edge,inKept);
  Theorem keptSubset = apply(eIn,set_singleton_subset_member(edge,edges));
  Theorem ear = topology_implication("drawn-ear-exists",X,kept,conjoin(simple,conjoin(two,conjoin(keptSubset,conjoin(nonempty,proper)))));
  Symbol path = fol_witness(get_thm(ear)->y,true), out = pair(edge,path);
  Theorem record = conjoin(eIn,fol_exists_eliminate(ear));
  Symbol goal = get_thm(fol_evaluate(out,fol_body(statement.y,true)))->f;
  Theorem result = fol_exists_intro(statement.y,out,topology_matched(record,goal));
  fol_operators_end(extra,4);
  drawn_end(&scopes);
  return result;
}
