static DrawnPath path_index_view(Symbol data, Theorem path) {
  DefinitionState *s = topology_state;
  Symbol graph = fst(data), p = snd(data), n = fst(p), seq = snd(p);
  Symbol indices = succ_index(n), vertices = succ_index(indices);
  Theorem opened = fol_rewrite(path,topology_opened(require_drawn_vertex_path(s),graph,p));
  Theorem natural = logic_and_left(opened);
  Theorem typed = topology_walk_set_apply("nat-successor",n,n,natural);
  Theorem rest = logic_and_right(opened), incidence = logic_and_right(rest);
  Theorem injective = logic_and_left(rest);
  injective = fol_rewrite(injective,topology_opened(require_graph_injective_on(s),seq,vertices));
  return (DrawnPath){.n=n,.seq=seq,.indices=indices,.vertices=vertices,.natural=natural,
                   .indexNatural=typed,.injective=injective,
                   .vertexFacts=logic_and_left(incidence),.edgeFacts=logic_and_right(incidence)};
}

static Theorem drawn_path_earlier_edge_omits_end(void) {
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  ThmBody statement = law("drawn-path-earlier-edge-omits-end");
  Symbol g = statement.x, i = fst(Y), j = snd(Y), next = step_index(j);
  Theorem given = logic_assume(g), tail = logic_and_right(given);
  DrawnPath p = path_index_view(X,logic_and_left(given));
  Theorem previous = topology_matched(logic_and_left(tail),set_in(i,j));
  Theorem latest = topology_matched(logic_and_right(tail),set_in(j,p.indices));
  Theorem transitive = fol_rewrite(ordinal_transitive(p.indices,p.indexNatural),
                                 set_definition(sets.IsTransitiveSet,p.indices,p.indices));
  Theorem iIn = set_theory_transitive_member(p.indices,j,i,transitive,latest,previous);
  Theorem jIsNat = topology_walk_set_apply("nat-member",p.indices,j,conjoin(p.indexNatural,latest));
  Theorem inVertices[3], ordered[2];
  topology_finite_index_bounds(p.indices,i,p.indexNatural,iIn,&inVertices[0],&inVertices[1]);
  Theorem latestTail;
  topology_finite_index_bounds(p.indices,j,p.indexNatural,latest,&latestTail,&inVertices[2]);
  topology_finite_index_bounds(j,i,jIsNat,previous,&ordered[0],&ordered[1]);
  Theorem advance = logic_eq_symmetry(topology_walk_next_as_successor(j,jIsNat));
  Symbol positions[] = {i,step_index(i)}, terminal = at(p.seq,next);
  Theorem different[2];
  for (unsigned k = 0; k < 2; ++k) {
    Theorem before = replace_set(positions[k],ordered[k],advance);
    Theorem notSame = neg_eq_flip(positions[k],next,member_not_equal(positions[k],next,before));
    different[k] = different_vertices(&p,next,positions[k],inVertices[2],inVertices[k],notSame);
  }
  Symbol first = at(p.seq,positions[0]), second = at(p.seq,positions[1]);
  Theorem notEither = fol_rewrite_reverse(conjoin(different[0],different[1]),
      bool_not_or(eq_value(terminal,first),eq_value(terminal,second)));
  Theorem notMember = fol_rewrite_reverse(notEither,
      proof_diagonal_congruence(boolean.Not,set_upair_membership(terminal,first,second)));
  Theorem result = topology_matched(notMember,statement.y);
  drawn_end(&scopes);
  return result;
}

static Theorem edge_index_excludes_order(Symbol i, Symbol j, Symbol seq, Symbol guard,
                                        Theorem path, Theorem laterIn, Theorem sameEdge, Symbol claim) {
  Symbol h = both(guard,set_in(i,j)), tip = at(seq,step_index(j));
  Theorem earlier = logic_and_right(logic_assume(h));
  Theorem off = topology_implication("drawn-path-earlier-edge-omits-end",X,pair(i,j),
      conjoin(logic_weaken(h,path),conjoin(earlier,logic_weaken(h,laterIn))));
  Theorem on = subarc_pair_member(tip,at(seq,j),tip,eq_under(h,tip),true);
  Theorem moved = replace_set(tip,on,logic_eq_symmetry(logic_weaken(h,sameEdge)));
  return logic_contradiction(moved,topology_matched(off,neg(get_thm(moved)->y)),claim);
}

static Theorem ordinal_fact(Symbol n, Theorem natural) {
  return logic_and_left(fol_rewrite(natural,topology_opened(require_natural(topology_state),n,n)));
}

static Theorem drawn_path_edge_index(void) {
  require_topology_theorem(topology_state,jordan_challenge("drawn-path-earlier-edge-omits-end"));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  ThmBody statement = law("drawn-path-edge-index");
  Symbol g = statement.x, i = fst(Y), j = snd(Y);
  Theorem given = logic_assume(g), path = logic_and_left(given), tail = logic_and_right(given);
  DrawnPath p = path_index_view(X,path);
  Theorem live = logic_and_left(tail), same = logic_and_right(tail);
  Theorem iIn = logic_and_left(live), jIn = logic_and_right(live);
  Theorem iNat = topology_walk_set_apply("nat-member",p.indices,i,conjoin(p.indexNatural,iIn));
  Theorem jNat = topology_walk_set_apply("nat-member",p.indices,j,conjoin(p.indexNatural,jIn));
  Theorem order = topology_walk_set_apply("ordinal-comparison",i,j,conjoin(ordinal_fact(i,iNat),ordinal_fact(j,jNat)));
  Theorem left = edge_index_excludes_order(i,j,p.seq,g,path,jIn,same,statement.y);
  Symbol later = get_thm(order)->y;
  later = topology_application(later,boolean.Or).y;
  Symbol h = both(g,later);
  Theorem ways = logic_and_right(logic_assume(h));
  Theorem right = edge_index_excludes_order(j,i,p.seq,h,path,iIn,logic_eq_symmetry(same),statement.y);
  Theorem equal = logic_and_right(logic_assume(both(h,statement.y)));
  Theorem result = logic_or_cases(order,left,logic_or_cases(ways,equal,right));
  drawn_end(&scopes);
  return result;
}
