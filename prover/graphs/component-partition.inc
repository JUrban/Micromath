static Theorem partition_complement_closed(Symbol graph, Symbol set, Theorem original, Theorem simple) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(simple)->x, v = fst(graph), e = snd(graph), complement = set_difference(v,set);
  Symbol op = require_graph_closed_vertices(s);
  Theorem def = topology_opened(op,e,complement);
  Symbol all = get_thm(def)->f, witness = fol_witness(all,false), a = fst(witness), b = snd(witness);
  ThmBody shape = topology_application(get_thm(fol_evaluate(witness,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,shape.x), hit = set_in(b,set), test = both(h,hit);
  Theorem atPoint = logic_and_right(logic_assume(h));
  Theorem originalEdge = logic_and_left(atPoint);
  Theorem member = fol_rewrite(logic_and_right(atPoint),set_difference_membership(a,v,set));
  Theorem ends = topology_implication("graph-edge-vertices",graph,witness,together(logic_weaken(h,simple),originalEdge));
  Theorem reverse = fol_rewrite(logic_weaken(test,originalEdge),proof_congruence(sets.In,set_upair_commutative(a,b),proof_refl(e)));
  Theorem back = closed_step(e,set,pair(b,a),logic_weaken(test,original),together(reverse,logic_and_right(logic_assume(test))));
  Theorem falsehood = logic_contradiction(back,logic_weaken(test,logic_and_right(member)),boolean.False);
  Theorem outside = topology_negate_after_contradiction(falsehood);
  Theorem dest = fol_rewrite_reverse(together(logic_and_right(ends),outside),set_difference_membership(b,v,set));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(topology_matched(dest,shape.y))),def);
}

static Theorem graph_component_equal(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"graph-edge-vertices","graph-component-self","graph-component-least","graph-component-closed"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_topology_theorem(s,jordan_challenge(names[j]));
  ComponentScopes base;
  component_scopes(&base);
  ThmBody statement = goal("graph-component-equal");
  Symbol g = statement.x, a = fst(Y), b = snd(Y), v = fst(X), ca = component(X,a), cb = component(X,b);
  Theorem given = logic_assume(g), simple = logic_and_left(given), reach = logic_and_right(given);
  Theorem aLive = logic_and_left(reach), bAt = logic_and_right(reach);
  Theorem closedA = topology_implication("graph-component-closed",X,a,simple);
  Theorem closedB = topology_implication("graph-component-closed",X,b,simple);
  Theorem fromB = topology_implication("graph-component-least",X,pair(b,ca),
      together(together(logic_and_left(closedA),bAt),logic_and_right(closedA)));
  Theorem bLive = topology_subset_member(b,ca,v,logic_and_left(closedA),bAt);
  Theorem self = topology_implication("graph-component-self",X,b,bLive);
  Symbol fallback = set_difference(v,cb), h = both(g,neg(set_in(a,cb)));
  Theorem oppositeClosed = partition_complement_closed(X,cb,logic_and_right(closedB),simple);
  Theorem inFallback = fol_rewrite_reverse(together(logic_weaken(h,aLive),logic_and_right(logic_assume(h))),
      set_difference_membership(a,v,cb));
  Theorem subset = logic_from_truth(h,proof_equation(set_difference_subset(v,cb)));
  Theorem contained = topology_implication("graph-component-least",X,pair(a,fallback),
      together(together(subset,inFallback),logic_weaken(h,oppositeClosed)));
  Theorem sided = topology_subset_member(b,ca,fallback,contained,logic_weaken(h,bAt));
  Theorem absent = logic_and_right(fol_rewrite(sided,set_difference_membership(b,v,cb)));
  Theorem absurd = logic_contradiction(logic_weaken(h,self),absent,boolean.False);
  Theorem there = topology_negate_after_contradiction(absurd);
  Symbol reached = set_in(a,cb);
  there = fol_rewrite(there,proof_equation_symm(proof_instantiate(boolean.involution,reached,reached)));
  Theorem fromA = topology_implication("graph-component-least",X,pair(a,cb),
      together(together(logic_and_left(closedB),there),logic_and_right(closedB)));
  Theorem result = fol_rewrite(together(fromA,fromB),set_extensionality(ca,cb));
  component_end(&base);
  return topology_matched(result,statement.y);
}

static Theorem partition_failed_all(Symbol all, Theorem negative) {
  ThmBody row = topology_application(all,quantifiers.AllImpl);
  Symbol exists = quant_exists_and(row.x,neg(row.y));
  Theorem dual = proof_diagonal_congruence(boolean.Not,quant_bounded_all_duality(row.x,row.y));
  Theorem doubleNeg = proof_equation_symm(proof_instantiate(boolean.involution,exists,exists));
  return fol_rewrite(negative,topology_chain(dual,doubleNeg));
}

static Theorem partition_disconnected_pair(Symbol graph, Theorem no) {
  Symbol connected = require_graph_connected(topology_state);
  Theorem definition = topology_opened(connected,graph,graph);
  Theorem negative = fol_rewrite(no,proof_diagonal_congruence(boolean.Not,definition));
  return partition_failed_all(get_thm(definition)->f,negative);
}

static Theorem partition_empty_absence(Symbol x, Symbol g) {
  Theorem notFalse = logic_from_truth(g,proof_symm(bool_evaluate(neg(boolean.False))));
  return fol_rewrite_reverse(notFalse,proof_diagonal_congruence(boolean.Not,set_empty(x)));
}

static Theorem partition_empty_small(Symbol g) {
  Symbol x = context.Bvar0, zero = boolean.False;
  Symbol all = quant_all_implies(both(set_in(fst(x),zero),set_in(snd(x),zero)),eq_value(fst(x),snd(x)));
  Symbol w = fol_witness(all,false), a = fst(w), b = snd(w), h = both(g,both(set_in(a,zero),set_in(b,zero)));
  Theorem in = logic_and_left(logic_and_right(logic_assume(h)));
  Theorem impossible = logic_contradiction(in,partition_empty_absence(a,h),eq_value(a,b));
  return fol_all_intro(all,logic_curry(impossible));
}

static Theorem partition_empty_side(Symbol side, Symbol v, Theorem subset) {
  Symbol g = get_thm(subset)->x, zero = boolean.False, full = set_difference(v,zero);
  Symbol x = set_subset_witness(side,full), h = both(g,set_in(x,side));
  Theorem point = topology_subset_member(x,side,v,logic_weaken(h,subset),logic_and_right(logic_assume(h)));
  Theorem into = fol_rewrite_reverse(together(point,partition_empty_absence(x,h)),set_difference_membership(x,v,zero));
  return set_subset_intro(side,full,logic_curry(into));
}

static Theorem partition_narrow_closure(Symbol e, Symbol v, Symbol side, Theorem original) {
  Symbol induced = term(require_graph_induced_edges(topology_state),e,v), op = require_graph_closed_vertices(topology_state);
  Symbol g = get_thm(original)->x;
  Theorem def = topology_opened(op,induced,side);
  Symbol all = get_thm(def)->f, w = fol_witness(all,false), a = fst(w), b = snd(w), edge = set_upair(a,b);
  ThmBody shape = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,shape.x);
  Theorem details = logic_and_right(logic_assume(h));
  Theorem oldEdge = logic_and_left(fol_rewrite(logic_and_left(details),partition_induced(e,v,edge)));
  Theorem placed = closed_step(e,side,w,logic_weaken(h,original),together(oldEdge,logic_and_right(details)));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(topology_matched(placed,shape.y))),def);
}

static Theorem partition_disjoint_support(Symbol a, Symbol b, Symbol v, Symbol side, const Theorem bounds[2]) {
  Symbol g = get_thm(bounds[0])->x, outside = set_difference(v,side), zero = boolean.False;
  Theorem def = set_disjoint_definition(a,b);
  Symbol all = get_thm(def)->f, p = fol_witness(all,false), h = both(g,set_in(p,a)), q = both(h,set_in(p,b));
  Theorem first = topology_subset_member(p,a,set_union2(side,zero),logic_weaken(q,bounds[0]),logic_extract(q,set_in(p,a)));
  Theorem second = topology_subset_member(p,b,outside,logic_weaken(q,bounds[1]),logic_and_right(logic_assume(q)));
  Theorem cases = fol_rewrite(first,set_union2_membership(p,side,zero));
  Symbol yes = both(q,set_in(p,side)), impossible = both(q,set_in(p,zero));
  Theorem away = logic_and_right(fol_rewrite(second,set_difference_membership(p,v,side)));
  Theorem left = logic_contradiction(logic_and_right(logic_assume(yes)),logic_weaken(yes,away),boolean.False);
  Theorem right = logic_contradiction(logic_and_right(logic_assume(impossible)),partition_empty_absence(p,impossible),boolean.False);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(topology_negate_after_contradiction(logic_or_cases(cases,left,right)))),def);
}

static Theorem graph_disconnected_edge_parts(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"graph-closed-side-edge-partition","graph-component-closed","graph-component-self"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_topology_theorem(s,jordan_challenge(names[j]));
  ComponentScopes base;
  component_scopes(&base);
  FolOperator operators[] = {{require_select(s),2,2},{sets.Disjoint,0,2},{sets.Union2,0,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = goal("graph-disconnected-edge-parts");
  Symbol g = statement.x, e = snd(X), v = fst(X), zero = boolean.False, deletion = set_difference(v,zero);
  Theorem given = logic_assume(g), simple = logic_and_left(given), marks = logic_and_right(given);
  Theorem separated = partition_disconnected_pair(X,logic_and_right(marks));
  Symbol w = fol_witness(get_thm(separated)->y,true), a = fst(w), b = snd(w), side = component(X,a);
  Theorem data = fol_exists_eliminate(separated), points = logic_and_left(data);
  Theorem aIn = topology_implication("graph-component-self",X,a,logic_and_left(points));
  Theorem bIn = fol_rewrite_reverse(together(logic_and_right(points),partition_empty_absence(b,g)),
      set_difference_membership(b,v,zero));
  Theorem outside = fol_rewrite_reverse(together(bIn,logic_and_right(data)),set_difference_membership(b,deletion,side));
  Theorem closure = topology_implication("graph-component-closed",X,a,simple);
  Theorem nested = partition_narrow_closure(e,deletion,side,logic_and_right(closure));
  Theorem typed = partition_empty_side(side,v,logic_and_left(closure));
  Theorem partition = topology_implication("graph-closed-side-edge-partition",X,pair(zero,pair(side,pair(a,b))),
      together(simple,together(logic_and_left(marks),together(partition_empty_small(g),
          together(typed,together(nested,together(aIn,outside)))))));
  Symbol op = require_graph_induced_edges(s), p = term(op,e,set_union2(side,zero)), q = term(op,e,set_difference(v,side));
  Theorem parts = logic_and_left(partition), rest = logic_and_right(partition);
  Theorem bounds = logic_and_left(logic_and_right(rest)), upper[] = {logic_and_left(bounds),logic_and_right(bounds)};
  Theorem disjoint = partition_disjoint_support(set_bigunion(p),set_bigunion(q),v,side,upper);
  Theorem answer = together(logic_and_left(parts),together(logic_and_right(parts),together(logic_and_left(rest),disjoint)));
  Theorem result = fol_exists_intro(statement.y,pair(p,q),answer);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  component_end(&base);
  return result;
}
