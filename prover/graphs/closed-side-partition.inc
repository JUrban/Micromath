typedef struct {
  Symbol graph, vertexSet, edges, overlap, left, deletion, outside, side[2], block[2];
  Theorem simple, active, small, subset, closure;
} ClosedSidePartition;

static Theorem partition_induced(Symbol edges, Symbol vertices, Symbol edge) {
  Symbol op = require_graph_induced_edges(topology_state);
  return selected_member(edge,topology_opened(op,edges,vertices));
}

static Theorem partition_ends(const ClosedSidePartition *p, Symbol edge, Theorem original) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(original)->x, op = require_simple_graph(s);
  Theorem all = fol_rewrite(logic_weaken(g,p->simple),topology_opened(op,p->graph,p->graph));
  Theorem points = every_at(all,edge,original);
  return fol_rewrite(points,topology_opened(require_graph_edge_on(s),edge,p->vertexSet));
}

static Theorem partition_pair_point(Symbol point, Symbol a, Symbol b, bool second, Symbol g) {
  Symbol other = second ? a : b;
  Theorem self = topology_exact_under(g,proof_refl(point));
  Theorem choice = logic_or_intro(self,eq_value(point,other),second);
  return fol_rewrite_reverse(choice,set_upair_membership(point,a,b));
}

static Theorem partition_edge_endpoints(Symbol a, Symbol b, Symbol set, Theorem alias,
                                        Theorem first, Theorem second) {
  Symbol g = get_thm(first)->x;
  Theorem included = apply_law(set_upair_subset(a,b,set),together(first,second));
  return change(included,topology_guarded_argument(sets.Subset,logic_eq_symmetry(logic_weaken(g,alias)),set,false));
}

static Theorem partition_left_endpoint(const ClosedSidePartition *p, Symbol edge, Symbol a, Symbol b,
                                        Theorem original, Theorem alias, Theorem inA, Theorem inB) {
  Symbol g = get_thm(inA)->x, left = p->left, t = p->overlap, w = p->deletion;
  Symbol inOverlap = set_in(b,t), yes = both(g,inOverlap), no = both(g,neg(inOverlap));
  Theorem inYes = logic_or_intro(logic_and_right(logic_assume(yes)),set_in(b,left),true);
  Theorem onW = fol_rewrite_reverse(together(logic_weaken(no,inB),logic_and_right(logic_assume(no))),
      set_difference_membership(b,p->vertexSet,t));
  Theorem aW = topology_subset_member(a,left,w,logic_weaken(no,p->subset),logic_weaken(no,inA));
  Theorem stays = partition_edge_endpoints(a,b,w,alias,aW,onW);
  Theorem inDeletion = fol_rewrite_reverse(together(logic_weaken(no,original),stays),partition_induced(p->edges,w,edge));
  Theorem replace = topology_guarded_argument(sets.In,logic_weaken(no,alias),
      term(require_graph_induced_edges(topology_state),p->edges,w),false);
  Theorem onOrdered = change(inDeletion,replace);
  Theorem result = closed_step(term(require_graph_induced_edges(topology_state),p->edges,w),left,
      pair(a,b),logic_weaken(no,p->closure),together(onOrdered,logic_weaken(no,inA)));
  Theorem inNo = logic_or_intro(result,inOverlap,false);
  Theorem cases = logic_from_truth(g,proof_symm(bool_or_complement(inOverlap)));
  return fol_rewrite_reverse(logic_or_cases(cases,inYes,inNo),set_union2_membership(b,left,t));
}

static Theorem partition_left_edge(const ClosedSidePartition *p, Symbol edge, Symbol a, Symbol b,
                                    Theorem original, Theorem alias, Theorem aIn, Theorem bIn) {
  Symbol u = p->side[0];
  Theorem first = fol_rewrite_reverse(logic_or_intro(aIn,set_in(a,p->overlap),false),
      set_union2_membership(a,p->left,p->overlap));
  Theorem second = partition_left_endpoint(p,edge,a,b,original,alias,aIn,bIn);
  Theorem within = partition_edge_endpoints(a,b,u,alias,first,second);
  return fol_rewrite_reverse(together(original,within),partition_induced(p->edges,u,edge));
}

static Theorem partition_edge_cases(const ClosedSidePartition *p, Symbol edge, Theorem original) {
  Symbol g = get_thm(original)->x, s = p->left;
  Theorem present = partition_ends(p,edge,original);
  Symbol q = fol_witness(get_thm(present)->y,true), a = fst(q), b = snd(q);
  Theorem record = fol_exists_eliminate(present), points = logic_and_left(record), info = logic_and_right(record);
  Theorem alias = logic_and_right(info);
  Symbol order[] = {set_in(a,s),set_in(b,s)};
  Symbol h = both(g,order[0]), k = both(g,neg(order[0])), yes = both(k,order[1]), no = both(k,neg(order[1]));
  Theorem left = partition_left_edge(p,edge,a,b,logic_weaken(h,original),alias,logic_and_right(logic_assume(h)),
      logic_weaken(h,logic_and_right(points)));
  Theorem flip = topology_equal_chain(logic_weaken(yes,alias),topology_exact_under(yes,set_upair_commutative(a,b)));
  Theorem other = partition_left_edge(p,edge,b,a,logic_weaken(yes,original),flip,logic_and_right(logic_assume(yes)),
      logic_weaken(yes,logic_and_left(points)));
  Theorem first = fol_rewrite_reverse(together(logic_weaken(no,logic_and_left(points)),logic_extract(no,neg(order[0]))),
      set_difference_membership(a,p->vertexSet,s));
  Theorem second = fol_rewrite_reverse(together(logic_weaken(no,logic_and_right(points)),logic_extract(no,neg(order[1]))),
      set_difference_membership(b,p->vertexSet,s));
  Theorem bound = partition_edge_endpoints(a,b,p->side[1],alias,first,second);
  Theorem right = fol_rewrite_reverse(together(logic_weaken(no,original),bound),partition_induced(p->edges,p->side[1],edge));
  Symbol lhs = set_in(edge,p->block[0]), rhs = set_in(edge,p->block[1]);
  left = logic_or_intro(left,rhs,false);
  other = logic_or_intro(other,rhs,false);
  right = logic_or_intro(right,lhs,true);
  Theorem secondCase = logic_or_cases(logic_from_truth(k,proof_symm(bool_or_complement(order[1]))),other,right);
  return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(order[0]))),left,secondCase);
}

static Theorem partition_edges(const ClosedSidePartition *p) {
  Symbol g = get_thm(p->simple)->x, a = p->block[0], b = p->block[1], e = p->edges, join = set_union2(a,b);
  Symbol x = set_subset_witness(e,join), h = both(g,set_in(x,e));
  Theorem either = partition_edge_cases(p,x,logic_and_right(logic_assume(h)));
  Theorem from = fol_rewrite_reverse(either,set_union2_membership(x,a,b));
  Theorem intoJoin = set_subset_intro(e,join,logic_curry(from));
  x = set_subset_witness(join,e);
  h = both(g,set_in(x,join));
  Theorem cases = fol_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(x,a,b)), back[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol k = both(h,set_in(x,p->block[j]));
    back[j] = logic_and_left(fol_rewrite(logic_and_right(logic_assume(k)),partition_induced(e,p->side[j],x)));
  }
  Theorem intoOriginal = set_subset_intro(join,e,logic_curry(logic_or_cases(cases,back[0],back[1])));
  return fol_rewrite(together(intoOriginal,intoJoin),set_extensionality(join,e));
}

static Theorem partition_edges_disjoint(const ClosedSidePartition *p) {
  Symbol g = get_thm(p->simple)->x, left = p->block[0], right = p->block[1], e = p->edges;
  Theorem def = set_disjoint_definition(left,right);
  Symbol all = get_thm(def)->f, edge = fol_witness(all,false), h = both(g,set_in(edge,left)), k = both(h,set_in(edge,right));
  Theorem first = fol_rewrite(logic_extract(k,set_in(edge,left)),partition_induced(e,p->side[0],edge));
  Theorem second = fol_rewrite(logic_and_right(logic_assume(k)),partition_induced(e,p->side[1],edge));
  Theorem exists = partition_ends(p,edge,logic_and_left(first));
  Symbol w = fol_witness(get_thm(exists)->y,true), a = fst(w), b = snd(w), points[] = {a,b};
  Theorem fields = logic_and_right(fol_exists_eliminate(exists)), alias = logic_and_right(fields);
  Theorem choose[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol point = points[j];
    Theorem known = partition_pair_point(point,a,b,j != 0,k);
    Theorem inEdge = word_rewrite_member(point,known,logic_eq_symmetry(alias));
    Theorem inLeft = topology_subset_member(point,edge,p->side[0],logic_and_right(first),inEdge);
    Theorem inRight = topology_subset_member(point,edge,p->side[1],logic_and_right(second),inEdge);
    Theorem none = logic_and_right(fol_rewrite(inRight,set_difference_membership(point,p->vertexSet,p->left)));
    Theorem alternatives = fol_rewrite(inLeft,set_union2_membership(point,p->left,p->overlap));
    Symbol t = both(k,set_in(point,p->left)), u = both(k,set_in(point,p->overlap));
    Theorem conflict = logic_contradiction(logic_and_right(logic_assume(t)),logic_weaken(t,none),set_in(point,p->overlap));
    choose[j] = logic_or_cases(alternatives,conflict,logic_and_right(logic_assume(u)));
  }
  Theorem same = every_at(p->small,w,together(choose[0],choose[1]));
  Theorem impossible = logic_contradiction(same,topology_matched(logic_and_left(fields),neg(get_thm(same)->y)),boolean.False);
  Theorem off = topology_negate_after_contradiction(impossible);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(off)),def);
}

static Theorem partition_support_bound(const ClosedSidePartition *p, unsigned side) {
  Symbol g = get_thm(p->simple)->x, block = p->block[side], set = p->side[side], support = set_bigunion(block);
  Symbol x = set_subset_witness(support,set), h = both(g,set_in(x,support));
  Theorem exists = fol_rewrite(logic_and_right(logic_assume(h)),set_bigunion_membership(x,block));
  Symbol edge = fol_witness(get_thm(exists)->y,true);
  Theorem witnesses = fol_exists_eliminate(exists);
  Theorem typed = fol_rewrite(logic_and_left(witnesses),partition_induced(p->edges,set,edge));
  Theorem member = topology_subset_member(x,edge,set,logic_and_right(typed),logic_and_right(witnesses));
  return set_subset_intro(support,set,logic_curry(member));
}

static Theorem partition_support_cover(const ClosedSidePartition *p, unsigned side, Theorem partition,
                                       const Theorem bounds[2]) {
  Symbol g = get_thm(partition)->x, source = side ? p->outside : p->left;
  Symbol support = set_bigunion(p->block[side]), x = set_subset_witness(source,support), h = both(g,set_in(x,source));
  Theorem marked = logic_and_right(logic_assume(h)), inV, avoid[2];
  if (side) {
    Theorem facts = fol_rewrite(marked,set_difference_membership(x,p->deletion,p->left));
    Theorem outside = fol_rewrite(logic_and_left(facts),set_difference_membership(x,p->vertexSet,p->overlap));
    inV = logic_and_left(outside);
    avoid[0] = logic_and_right(facts);
    avoid[1] = logic_and_right(outside);
  } else {
    Theorem inDeletion = topology_subset_member(x,p->left,p->deletion,logic_weaken(h,p->subset),marked);
    inV = logic_and_left(fol_rewrite(inDeletion,set_difference_membership(x,p->vertexSet,p->overlap)));
  }
  Theorem inUnion = word_rewrite_member(x,inV,logic_weaken(h,p->active));
  Theorem origins = fol_rewrite(inUnion,set_bigunion_membership(x,p->edges));
  Symbol e = fol_witness(get_thm(origins)->y,true);
  Theorem parts = fol_exists_eliminate(origins), inEdge = logic_and_right(parts), live = logic_and_left(parts);
  Theorem inBlocks = word_rewrite_member(e,live,logic_eq_symmetry(logic_weaken(h,partition)));
  Theorem alternatives = fol_rewrite(inBlocks,set_union2_membership(e,p->block[0],p->block[1]));
  Theorem cases[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol k = both(h,set_in(e,p->block[j]));
    Theorem intro = set_bigunion_membership(x,p->block[j]);
    Theorem belongs = fol_exists_intro(get_thm(intro)->f,e,together(logic_and_right(logic_assume(k)),logic_weaken(k,inEdge)));
    belongs = fol_rewrite_reverse(belongs,intro);
    if (j == side) {
      cases[j] = belongs;
    } else {
      Theorem point = topology_subset_member(x,set_bigunion(p->block[j]),p->side[j],logic_weaken(k,bounds[j]),belongs);
      if (j) {
        Theorem off = logic_and_right(fol_rewrite(point,set_difference_membership(x,p->vertexSet,p->left)));
        cases[j] = logic_contradiction(logic_weaken(k,marked),off,set_in(x,support));
      } else {
        Theorem choices = fol_rewrite(point,set_union2_membership(x,p->left,p->overlap));
        Symbol props[] = {set_in(x,p->left),set_in(x,p->overlap)};
        Theorem branch[2];
        for (unsigned i = 0; i < 2; ++i) {
          Symbol a = both(k,props[i]);
          branch[i] = logic_contradiction(logic_and_right(logic_assume(a)),logic_weaken(a,avoid[i]),set_in(x,support));
        }
        cases[j] = logic_or_cases(choices,branch[0],branch[1]);
      }
    }
  }
  return set_subset_intro(source,support,logic_curry(logic_or_cases(alternatives,cases[0],cases[1])));
}

static Theorem partition_nonempty(Symbol block, Symbol point, Theorem member) {
  Symbol g = get_thm(member)->x, empty = eq_value(block,boolean.False), h = both(g,empty);
  Theorem origin = fol_rewrite(logic_weaken(h,member),set_bigunion_membership(point,block));
  Symbol e = fol_witness(get_thm(origin)->y,true);
  Theorem facts = fol_exists_eliminate(origin);
  Theorem cannot = word_rewrite_member(e,logic_and_left(facts),logic_and_right(logic_assume(h)));
  Theorem falsehood = fol_rewrite(cannot,set_empty(e));
  return topology_negate_after_contradiction(falsehood);
}

static Theorem graph_closed_side_edge_partition(void) {
  DefinitionState *s = topology_state;
  ComponentScopes base;
  component_scopes(&base);
  FolOperator operators[] = {{require_graph_edge_on(s),0,2},{require_select(s),2,2},{sets.Disjoint,0,2},{sets.Union2,0,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = goal("graph-closed-side-edge-partition");
  Symbol g = statement.x, t = fst(Y), left = fst(snd(Y)), marks = snd(snd(Y)), vertices = fst(X), e = snd(X);
  Symbol induced = require_graph_induced_edges(s), deletion = set_difference(vertices,t);
  Symbol u = set_union2(left,t), v = set_difference(vertices,left), outside = set_difference(deletion,left);
  Theorem input = logic_assume(g), details = logic_and_right(input), size = logic_and_right(details);
  Theorem eligibility = logic_and_right(size), closure = logic_and_right(eligibility), points = logic_and_right(closure);
  ClosedSidePartition p = {.graph=X,.vertexSet=vertices,.edges=e,.overlap=t,.left=left,.deletion=deletion,.outside=outside,
    .side={u,v},.block={term(induced,e,u),term(induced,e,v)},.simple=logic_and_left(input),
    .active=logic_and_left(details),.small=logic_and_left(size),.subset=logic_and_left(eligibility),.closure=logic_and_left(closure)};
  Theorem partition = partition_edges(&p), disjoint = partition_edges_disjoint(&p);
  Theorem bounds[2], covers[2], nonempty[2];
  for (unsigned j = 0; j < 2; ++j)
    bounds[j] = partition_support_bound(&p,j);
  Symbol mark[] = {fst(marks),snd(marks)}, markSet[] = {left,outside};
  Theorem members[] = {logic_and_left(points),logic_and_right(points)};
  for (unsigned j = 0; j < 2; ++j) {
    covers[j] = partition_support_cover(&p,j,partition,bounds);
    Theorem supported = topology_subset_member(mark[j],markSet[j],set_bigunion(p.block[j]),covers[j],members[j]);
    nonempty[j] = partition_nonempty(p.block[j],mark[j],supported);
  }
  Theorem result = together(together(partition,disjoint),together(together(nonempty[0],nonempty[1]),
      together(together(bounds[0],bounds[1]),together(covers[0],covers[1]))));
  result = topology_matched(result,statement.y);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  component_end(&base);
  return result;
}
