typedef struct {
  Symbol graph, vertexSet, edges, cut, singleton, left, deletion, inner[2], side[2], block[2], support[2];
  Theorem connected, simple, cutLive, partition, vertexBound[2];
} VertexCut;

static Theorem partition_singleton_small(Symbol cut, Symbol g) {
  Symbol z = context.Bvar0, singleton = set_singleton(cut);
  Symbol all = quant_all_implies(both(set_in(fst(z),ctx_lift(singleton)),set_in(snd(z),ctx_lift(singleton))),eq_value(fst(z),snd(z)));
  Symbol witness = fol_witness(all,false), a = fst(witness), b = snd(witness);
  Symbol h = both(g,both(set_in(a,singleton),set_in(b,singleton)));
  Theorem members = logic_and_right(logic_assume(h));
  Theorem first = fol_rewrite(logic_and_left(members),set_singleton_membership(a,cut));
  Theorem second = fol_rewrite(logic_and_right(members),set_singleton_membership(b,cut));
  return fol_all_intro(all,logic_curry(topology_equal_chain(first,logic_eq_symmetry(second))));
}

static Theorem cut_not_in_inner(const VertexCut *c, unsigned j, Theorem subset) {
  Symbol g = get_thm(subset)->x, x = c->cut, h = both(g,set_in(x,c->inner[j]));
  Theorem point = topology_subset_member(x,c->inner[j],c->deletion,logic_weaken(h,subset),logic_and_right(logic_assume(h)));
  Theorem fields = fol_rewrite(point,set_difference_membership(x,c->vertexSet,c->singleton));
  Theorem self = fol_rewrite_reverse(topology_exact_under(h,proof_refl(x)),set_singleton_membership(x,x));
  Theorem falsehood = logic_contradiction(self,logic_and_right(fields),boolean.False);
  return topology_negate_after_contradiction(falsehood);
}

static Theorem cut_original_edge(const VertexCut *c, unsigned j, Symbol edge, Symbol vertex,
                                 Theorem exists, Theorem point, Theorem offOther) {
  Symbol g = get_thm(exists)->x, e = c->edges, a = c->block[0], b = c->block[1];
  Theorem found = word_rewrite_member(edge,exists,logic_eq_symmetry(logic_weaken(g,c->partition)));
  Theorem cases = fol_rewrite(found,set_union2_membership(edge,a,b));
  Symbol right = c->block[j], other = c->block[1-j], side = c->side[1-j];
  Symbol yes = both(g,set_in(edge,right)), no = both(g,set_in(edge,other));
  Theorem present = logic_and_right(logic_assume(yes));
  Theorem fields = fol_rewrite(logic_and_right(logic_assume(no)),partition_induced(e,side,edge));
  Theorem there = topology_subset_member(vertex,edge,side,logic_and_right(fields),logic_weaken(no,point));
  Theorem denied = logic_contradiction(there,logic_weaken(no,offOther),set_in(edge,right));
  return j ? logic_or_cases(cases,denied,present) : logic_or_cases(cases,present,denied);
}

static Theorem cut_vertex_off_side(const VertexCut *c, unsigned j, Symbol vertex, Theorem inner) {
  Symbol g = get_thm(inner)->x, target = c->side[1-j], h = both(g,set_in(vertex,target));
  if (!j) {
    Theorem fields = fol_rewrite(logic_and_right(logic_assume(h)),set_difference_membership(vertex,c->vertexSet,c->left));
    return topology_negate_after_contradiction(logic_contradiction(logic_weaken(h,inner),logic_and_right(fields),boolean.False));
  }
  Theorem fields = fol_rewrite(logic_weaken(h,inner),set_difference_membership(vertex,c->deletion,c->left));
  Theorem offCut = logic_and_right(fol_rewrite(logic_and_left(fields),set_difference_membership(vertex,c->vertexSet,c->singleton)));
  Theorem cases = fol_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(vertex,c->left,c->singleton));
  Symbol left = both(h,set_in(vertex,c->left)), cut = both(h,set_in(vertex,c->singleton));
  Theorem first = logic_contradiction(logic_and_right(logic_assume(left)),logic_weaken(left,logic_and_right(fields)),boolean.False);
  Theorem second = logic_contradiction(logic_and_right(logic_assume(cut)),logic_weaken(cut,offCut),boolean.False);
  return topology_negate_after_contradiction(logic_or_cases(cases,first,second));
}

static Theorem cut_side_frontier(const VertexCut *c, unsigned j, Symbol vertex, Theorem onSide, Theorem offInner) {
  Symbol g = get_thm(onSide)->x, inCut = set_in(vertex,c->singleton);
  if (!j) {
    Theorem cases = fol_rewrite(onSide,set_union2_membership(vertex,c->left,c->singleton));
    Symbol yes = both(g,set_in(vertex,c->left)), no = both(g,inCut);
    Theorem first = logic_contradiction(logic_and_right(logic_assume(yes)),logic_weaken(yes,offInner),inCut);
    return logic_or_cases(cases,first,logic_and_right(logic_assume(no)));
  }
  Theorem fields = fol_rewrite(onSide,set_difference_membership(vertex,c->vertexSet,c->left));
  Symbol k = both(g,neg(inCut));
  Theorem onDeleted = fol_rewrite_reverse(together(logic_weaken(k,logic_and_left(fields)),logic_and_right(logic_assume(k))),
      set_difference_membership(vertex,c->vertexSet,c->singleton));
  Theorem inside = fol_rewrite_reverse(together(onDeleted,logic_weaken(k,logic_and_right(fields))),
      set_difference_membership(vertex,c->deletion,c->left));
  Theorem failure = logic_contradiction(inside,logic_weaken(k,offInner),boolean.False);
  Theorem twice = topology_negate_after_contradiction(failure);
  return fol_rewrite(twice,proof_equation_symm(proof_instantiate(boolean.involution,inCut,inCut)));
}

static Theorem cut_enters_support(const VertexCut *c, unsigned j, Symbol mark, Theorem inSide, Theorem subset) {
  Symbol g = get_thm(inSide)->x, start = c->inner[j], cut = c->cut;
  Theorem remaining = logic_from_truth(g,proof_equation(set_difference_subset(c->vertexSet,c->singleton)));
  Theorem inVertices = topology_subset_chain(start,c->deletion,c->vertexSet,subset,remaining);
  Theorem offCut = cut_not_in_inner(c,j,subset);
  Theorem exists = topology_implication("graph-connected-crossing-edge",c->graph,pair(start,pair(mark,cut)),
      together(c->connected,together(inVertices,together(inSide,together(c->cutLive,offCut)))));
  Symbol w = fol_witness(get_thm(exists)->y,true), a = fst(w), b = snd(w), edge = set_upair(a,b), block = c->block[j];
  Theorem points = fol_exists_eliminate(exists), membership = logic_and_right(points);
  Theorem from = partition_pair_point(a,a,b,false,g);
  Theorem edgeIn = cut_original_edge(c,j,edge,a,logic_and_left(points),from,cut_vertex_off_side(c,j,a,logic_and_left(membership)));
  Theorem to = partition_pair_point(b,a,b,true,g);
  Theorem fact = fol_rewrite(edgeIn,partition_induced(c->edges,c->side[j],edge));
  Theorem onSide = topology_subset_member(b,edge,c->side[j],logic_and_right(fact),to);
  Theorem onCut = cut_side_frontier(c,j,b,onSide,logic_and_right(membership));
  Theorem exact = fol_rewrite(onCut,set_singleton_membership(b,cut));
  Theorem target = set_bigunion_membership(cut,block);
  Theorem onEdge = change(to,topology_guarded_argument(sets.In,exact,edge,false));
  Theorem witness = fol_exists_intro(get_thm(target)->f,edge,together(edgeIn,onEdge));
  return fol_rewrite_reverse(witness,target);
}

static Theorem cut_shared_support(const VertexCut *c, Theorem first, Theorem second) {
  Symbol g = get_thm(first)->x, a = c->support[0], b = c->support[1], meet = set_intersect2(a,b);
  Symbol x = set_subset_witness(meet,c->singleton), h = both(g,set_in(x,meet));
  Theorem members = fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(x,a,b));
  Theorem left = topology_subset_member(x,a,c->side[0],logic_weaken(h,c->vertexBound[0]),logic_and_left(members));
  Theorem right = topology_subset_member(x,b,c->side[1],logic_weaken(h,c->vertexBound[1]),logic_and_right(members));
  Theorem off = logic_and_right(fol_rewrite(right,set_difference_membership(x,c->vertexSet,c->left)));
  Theorem boundary = cut_side_frontier(c,0,x,left,off);
  Theorem forward = set_subset_intro(meet,c->singleton,logic_curry(boundary));
  x = set_subset_witness(c->singleton,meet);
  h = both(g,set_in(x,c->singleton));
  Theorem equal = fol_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(x,c->cut));
  Theorem atA = change(logic_weaken(h,first),topology_guarded_argument(sets.In,logic_eq_symmetry(equal),a,false));
  Theorem atB = change(logic_weaken(h,second),topology_guarded_argument(sets.In,logic_eq_symmetry(equal),b,false));
  Theorem meetIn = fol_rewrite_reverse(together(atA,atB),set_intersection_membership(x,a,b));
  Theorem reverse = set_subset_intro(c->singleton,meet,logic_curry(meetIn));
  return fol_rewrite(together(forward,reverse),set_extensionality(meet,c->singleton));
}

static Theorem cut_child_contains_endpoint(Symbol block, Symbol edge, Symbol vertex, Theorem inBlock, Theorem onEdge) {
  Theorem clause = set_bigunion_membership(vertex,block);
  return fol_rewrite_reverse(fol_exists_intro(get_thm(clause)->f,edge,together(inBlock,onEdge)),clause);
}

static Theorem cut_edge_in_child(const VertexCut *c, unsigned j, Symbol edge, Symbol vertex, Symbol missing, Theorem overlap,
                                  Theorem original, Theorem onEdge, Theorem inMissing, Theorem rootOut) {
  Symbol g = get_thm(original)->x, a = c->block[0], b = c->block[1];
  Theorem good = word_rewrite_member(edge,original,logic_eq_symmetry(logic_weaken(g,c->partition)));
  Theorem cases = fol_rewrite(good,set_union2_membership(edge,a,b));
  Symbol yes = both(g,set_in(edge,c->block[j])), no = both(g,set_in(edge,c->block[1-j]));
  Theorem there = cut_child_contains_endpoint(c->block[1-j],edge,vertex,logic_and_right(logic_assume(no)),logic_weaken(no,onEdge));
  Theorem inSupport = logic_and_left(fol_rewrite(logic_weaken(no,inMissing),set_difference_membership(vertex,c->support[j],missing)));
  Theorem bothOn = j ? together(there,inSupport) : together(inSupport,there);
  Theorem shared = fol_rewrite_reverse(bothOn,set_intersection_membership(vertex,c->support[0],c->support[1]));
  shared = word_rewrite_member(vertex,shared,logic_weaken(no,overlap));
  Theorem atRoot = fol_rewrite(shared,set_singleton_membership(vertex,c->cut));
  Theorem conflict = change(logic_weaken(no,inMissing),topology_guarded_argument(sets.In,atRoot,
      set_difference(c->support[j],missing),false));
  Theorem falseCase = logic_contradiction(conflict,logic_weaken(no,rootOut),set_in(edge,c->block[j]));
  Theorem selected = logic_and_right(logic_assume(yes));
  return j ? logic_or_cases(cases,falseCase,selected) : logic_or_cases(cases,selected,falseCase);
}

static Theorem cut_child_reaches(const VertexCut *c, unsigned j, Symbol graph, Theorem simple, Theorem subset, Theorem root,
                                Theorem overlap) {
  Symbol g = get_thm(root)->x, v = c->support[j], e = c->block[j], cut = c->cut;
  Symbol region = component(graph,cut), missing = set_difference(v,region), k = context.Bvar0;
  Symbol all = quant_all_implies(set_in(k,ctx_lift(v)),set_in(k,ctx_lift(region)));
  Symbol x = fol_witness(all,false), ready = set_in(x,region), h = both(g,set_in(x,v)), q = both(h,neg(ready));
  Theorem closure = topology_implication("graph-component-closed",graph,cut,simple);
  Theorem self = topology_implication("graph-component-self",graph,cut,root);
  Theorem off = fol_rewrite_reverse(together(logic_weaken(q,logic_and_right(logic_assume(h))),logic_and_right(logic_assume(q))),
      set_difference_membership(x,v,region));
  Symbol cutMissing = set_in(cut,missing), bad = both(q,cutMissing);
  Theorem cutExcluded = logic_and_right(fol_rewrite(logic_and_right(logic_assume(bad)),set_difference_membership(cut,v,region)));
  Theorem rootOut = topology_negate_after_contradiction(logic_contradiction(logic_weaken(bad,self),cutExcluded,boolean.False));
  Theorem contained = logic_from_truth(q,proof_equation(set_difference_subset(v,region)));
  Theorem full = topology_subset_chain(missing,v,c->vertexSet,contained,logic_weaken(q,subset));
  Theorem crossing = topology_implication("graph-connected-crossing-edge",c->graph,pair(missing,pair(x,cut)),
      together(logic_weaken(q,c->connected),together(full,together(off,together(logic_weaken(q,c->cutLive),rootOut)))));
  Symbol pairOfEnds = fol_witness(get_thm(crossing)->y,true), a = fst(pairOfEnds), b = snd(pairOfEnds), edge = set_upair(a,b);
  Theorem data = fol_exists_eliminate(crossing), ends = logic_and_right(data);
  Theorem on = partition_pair_point(a,a,b,false,q);
  Theorem inside = cut_edge_in_child(c,j,edge,a,region,overlap,logic_and_left(data),on,logic_and_left(ends),rootOut);
  Theorem occupied = partition_pair_point(b,a,b,true,q);
  Theorem bLive = cut_child_contains_endpoint(e,edge,b,inside,occupied);
  Symbol reach = set_in(b,region), r = both(q,neg(reach));
  Theorem hit = fol_rewrite_reverse(together(logic_weaken(r,bLive),logic_and_right(logic_assume(r))),set_difference_membership(b,v,region));
  Theorem impossible = logic_contradiction(hit,logic_weaken(r,logic_and_right(ends)),boolean.False);
  Theorem inRegion = topology_negate_after_contradiction(impossible);
  inRegion = fol_rewrite(inRegion,proof_equation_symm(proof_instantiate(boolean.involution,reach,reach)));
  Theorem reverse = fol_rewrite(inside,proof_congruence(sets.In,set_upair_commutative(a,b),proof_refl(e)));
  Theorem next = closed_step(e,region,pair(b,a),logic_weaken(q,logic_and_right(closure)),together(reverse,inRegion));
  Theorem aAway = logic_and_right(fol_rewrite(logic_and_left(ends),set_difference_membership(a,v,region)));
  Theorem done = logic_contradiction(next,aAway,ready);
  Symbol already = both(h,ready);
  Theorem either = logic_from_truth(h,proof_symm(bool_or_complement(ready)));
  return fol_all_intro(all,logic_curry(logic_or_cases(either,logic_and_right(logic_assume(already)),done)));
}

static Theorem cut_child_connected(const VertexCut *c, unsigned j, Theorem root, Theorem overlap) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(root)->x, r = c->block[j], v = c->support[j], graph = pair(v,r), cut = c->cut;
  Theorem includes = logic_from_truth(g,proof_equation(set_union_inclusion(c->block[0],c->block[1],j != 0)));
  includes = change(includes,topology_guarded_argument(sets.Subset,c->partition,r,true));
  Theorem typed = topology_implication("graph-active-edge-subgraph",c->graph,r,together(c->simple,includes));
  Theorem simple = logic_and_left(typed), subset = logic_and_right(typed);
  Theorem reach = cut_child_reaches(c,j,graph,simple,subset,root,overlap);
  Theorem def = topology_opened(require_graph_connected(s),graph,graph);
  Symbol all = get_thm(def)->f, w = fol_witness(all,false), a = fst(w), b = snd(w);
  ThmBody detail = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,detail.x);
  Theorem members = logic_and_right(logic_assume(h));
  Theorem first = every_at(reach,a,logic_and_left(members));
  Theorem second = every_at(reach,b,logic_and_right(members));
  Theorem equal = topology_implication("graph-component-equal",graph,pair(cut,a),
      together(logic_weaken(h,simple),together(logic_weaken(h,root),first)));
  Theorem choose = word_rewrite_member(b,second,equal);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(topology_matched(choose,detail.y))),def);
}

static Theorem graph_cut_edge_parts(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"graph-closed-side-edge-partition","graph-induced-simple","graph-component-closed",
    "graph-component-self","graph-component-equal","graph-connected-crossing-edge","graph-active-edge-subgraph"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_topology_theorem(s,jordan_challenge(names[j]));
  ComponentScopes base;
  component_scopes(&base);
  FolOperator operators[] = {{require_select(s),2,2},{sets.Disjoint,0,2},{sets.Union2,0,2},
    {require_intersection(s),0,2},{require_graph_edge_on(s),0,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = goal("graph-cut-edge-parts");
  Symbol g = statement.x, graph = X, e = snd(graph), v = fst(graph), cut = Y, single = set_singleton(cut);
  Symbol w = set_difference(v,single), op = require_graph_induced_edges(s), deleted = pair(w,term(op,e,w));
  Theorem input = logic_assume(g), simple = logic_and_left(input), raw = logic_and_right(input), split = logic_and_right(raw);
  Theorem connected = logic_and_left(split), more = logic_and_right(split), cutLive = logic_and_left(more);
  Theorem separated = partition_disconnected_pair(deleted,logic_and_right(more));
  Symbol markers = fol_witness(get_thm(separated)->y,true), a = fst(markers), b = snd(markers);
  Symbol left = component(deleted,a), right = set_difference(w,left), sides[] = {set_union2(left,single),set_difference(v,left)};
  Theorem pairData = fol_exists_eliminate(separated), points = logic_and_left(pairData);
  Theorem aLeft = topology_implication("graph-component-self",deleted,a,logic_and_left(points));
  Theorem bRight = fol_rewrite_reverse(together(logic_and_right(points),logic_and_right(pairData)),set_difference_membership(b,w,left));
  Theorem induced = topology_implication("graph-induced-simple",graph,w,simple);
  Theorem leftClosed = topology_implication("graph-component-closed",deleted,a,induced);
  Theorem marks = together(aLeft,bRight), admissible = together(logic_and_left(leftClosed),together(logic_and_right(leftClosed),marks));
  Theorem partition = topology_implication("graph-closed-side-edge-partition",graph,pair(single,pair(left,pair(a,b))),
      together(simple,together(logic_and_left(raw),together(partition_singleton_small(cut,g),admissible))));
  Theorem layout = logic_and_left(partition), rest = logic_and_right(partition), nonempty = logic_and_left(rest);
  Theorem upper = logic_and_left(logic_and_right(rest));
  Symbol p = term(op,e,sides[0]), q = term(op,e,sides[1]);
  VertexCut c = {.graph=graph,.vertexSet=v,.edges=e,.cut=cut,.singleton=single,.left=left,.deletion=w,
    .inner={left,right},.side={sides[0],sides[1]},.block={p,q},.support={set_bigunion(p),set_bigunion(q)},
    .connected=connected,.simple=simple,.cutLive=cutLive,.partition=logic_and_left(layout),
    .vertexBound={logic_and_left(upper),logic_and_right(upper)}};
  Theorem atLeft = cut_enters_support(&c,0,a,aLeft,logic_and_left(leftClosed));
  Theorem atRight = cut_enters_support(&c,1,b,bRight,logic_from_truth(g,proof_equation(set_difference_subset(w,left))));
  Theorem shared = cut_shared_support(&c,atLeft,atRight);
  Theorem leftConnected = cut_child_connected(&c,0,atLeft,shared);
  Theorem rightConnected = cut_child_connected(&c,1,atRight,shared);
  Theorem info = together(together(shared,together(atLeft,atRight)),together(leftConnected,rightConnected));
  Theorem result = fol_exists_intro(statement.y,pair(p,q),together(layout,together(nonempty,info)));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  component_end(&base);
  return result;
}
