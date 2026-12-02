static Symbol path_direction_body(Symbol seq, bool backwards) {
  return directed_path_dart(ctx_lift(seq),context.Bvar0,backwards);
}

static Symbol path_direction_set(const DrawnPath *p, bool backwards) {
  return set_image(p->indices,path_direction_body(p->seq,backwards));
}

static Theorem path_direction_member(const DrawnPath *p, Symbol dart, Symbol i, bool backwards,
                                    Theorem bound, Theorem ordered) {
  Theorem formula = set_image_membership(dart,p->indices,path_direction_body(p->seq,backwards));
  Theorem witness = fol_exists_intro(get_thm(formula)->f,i,conjoin(bound,ordered));
  return fol_rewrite_reverse(witness,formula);
}

static Theorem path_direction_index(const DrawnPath *p, Symbol dart, bool backwards, Theorem member, Symbol *i) {
  Theorem formula = set_image_membership(dart,p->indices,path_direction_body(p->seq,backwards));
  Theorem origin = fol_rewrite(topology_matched(member,get_thm(formula)->out),formula);
  *i = fol_witness(get_thm(origin)->y,true);
  Symbol directed = directed_path_dart(p->seq,*i,backwards);
  return topology_matched(fol_exists_eliminate(origin),both(set_in(*i,p->indices),eq_value(dart,directed)));
}

static Theorem path_direction_partition(const PathCarrier *p, Symbol g) {
  const DrawnPath *w = &p->path;
  Symbol dir[] = {path_direction_set(w,false),path_direction_set(w,true)};
  Symbol d = p->carrier, joined = set_union2(dir[0],dir[1]), dart = set_subset_witness(joined,d);
  Symbol h = both(g,set_in(dart,joined));
  Theorem choice = fol_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(dart,dir[0],dir[1]));
  Theorem branch[2], subset[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol i, guard = both(h,set_in(dart,dir[k]));
    Theorem found = path_direction_index(w,dart,k != 0,logic_and_right(logic_assume(guard)),&i);
    branch[k] = path_dart_extend_index(p,dart,i,k != 0,logic_and_left(found),logic_and_right(found));
  }
  subset[0] = set_subset_intro(joined,d,logic_curry(logic_or_cases(choice,branch[0],branch[1])));
  dart = set_subset_witness(d,joined);
  h = both(g,set_in(dart,d));
  Theorem law = topology_implication("drawn-path-darts",p->input,dart,logic_weaken(h,p->pathProof));
  Theorem found = rewrite(logic_and_right(logic_assume(h)),law);
  Symbol i = fol_witness(get_thm(found)->y,true);
  Theorem evidence = fol_exists_eliminate(found), bound = topology_matched(logic_and_left(evidence),set_in(i,w->indices));
  Symbol exact[] = {eq_value(dart,directed_path_dart(w->seq,i,false)),eq_value(dart,directed_path_dart(w->seq,i,true))};
  Theorem directions = topology_matched(logic_and_right(evidence),term(boolean.Or,exact[0],exact[1]));
  for (unsigned k = 0; k < 2; ++k) {
    Symbol guard = both(h,exact[k]);
    Theorem membership = path_direction_member(w,dart,i,k != 0,logic_weaken(guard,bound),logic_and_right(logic_assume(guard)));
    branch[k] = logic_or_intro(membership,set_in(dart,dir[1-k]),k != 0);
  }
  Theorem united = fol_rewrite_reverse(logic_or_cases(directions,branch[0],branch[1]),set_union2_membership(dart,dir[0],dir[1]));
  subset[1] = set_subset_intro(d,joined,logic_curry(united));
  return fol_rewrite(conjoin(subset[0],subset[1]),set_extensionality(joined,d));
}

static Theorem path_direction_disjoint(const PathCarrier *p, Symbol g) {
  const DrawnPath *w = &p->path;
  Symbol a = path_direction_set(w,false), b = path_direction_set(w,true), seq = w->seq;
  Theorem definition = set_disjoint_definition(a,b);
  Symbol all = get_thm(definition)->f, dart = fol_witness(all,false), h = both(g,set_in(dart,a)), k = both(h,set_in(dart,b));
  Symbol i, j;
  Theorem forward = path_direction_index(w,dart,false,logic_extract(k,set_in(dart,a)),&i);
  Theorem backward = path_direction_index(w,dart,true,logic_and_right(logic_assume(k)),&j);
  Theorem differentDirection = topology_equal_chain(logic_eq_symmetry(logic_and_right(forward)),logic_and_right(backward));
  Theorem edge = fol_object_congruence(differentDirection,dart_edge(context.Bvar0));
  Theorem flip = topology_exact_under(k,set_upair_commutative(at(seq,step_index(j)),at(seq,j)));
  Theorem sameEdge = topology_equal_chain(edge,flip);
  Theorem bounds = conjoin(logic_and_left(forward),logic_and_left(backward));
  Theorem equalIndex = topology_implication("drawn-path-edge-index",p->input,pair(i,j),
      conjoin(logic_weaken(k,p->pathProof),conjoin(bounds,sameEdge)));
  Theorem opposite = fol_object_congruence(logic_eq_symmetry(equalIndex),path_direction_body(seq,true));
  Theorem sameDart = topology_equal_chain(differentDirection,opposite);
  Theorem endpoints = fol_object_congruence(sameDart,fst(context.Bvar0));
  PathDarts data = {.path=*w};
  Theorem member[2], apart;
  path_dart_vertices(&data,i,logic_and_left(forward),member,&apart);
  Theorem failure = refute(topology_matched(endpoints,eq_value(at(seq,i),at(seq,step_index(i)))),apart);
  Theorem absent = topology_negate_after_contradiction(failure);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),definition);
}

static Theorem path_direction_trace(Symbol drawing, Symbol path, const DrawnPath *p, bool reverse, Symbol guard) {
  Symbol indices = p->indices, seq = p->seq;
  Theorem indexed = dart_trace_indexed(drawing,indices,path_direction_body(seq,reverse));
  Theorem named = topology_opened(require_drawn_path_trace(topology_state),drawing,path);
  if (!reverse)
    return topology_exact_under(guard,topology_chain(indexed,proof_symm(named)));
  Symbol a = topology_application(get_thm(indexed)->f,sets.Iunion).y, b = topology_application(get_thm(named)->f,sets.Iunion).y;
  Theorem rule = proof_equation(set_iunion_congruence(indices,a,b));
  Symbol all = topology_application(get_thm(rule)->f,boolean.Impl).x, i = fol_witness(all,false);
  ThmBody detail = topology_application(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(guard,detail.x), x = at(seq,i), y = at(seq,step_index(i));
  Theorem swap = topology_exact_under(h,set_upair_commutative(y,x));
  Theorem move = fol_object_congruence(swap,image(at(ctx_lift(snd(drawing)),context.Bvar0)));
  Theorem every = fol_all_intro(all,logic_curry(topology_matched(move,detail.y)));
  Theorem equality = apply(every,rule);
  return topology_equal_chain(topology_exact_under(guard,indexed),
      topology_equal_chain(equality,topology_exact_under(guard,proof_symm(named))));
}

static Theorem drawn_path_direction_supports(void) {
  DefinitionState *s = topology_state;
  require_topology_theorem(s,jordan_challenge("drawn-path-darts"));
  require_topology_theorem(s,jordan_challenge("drawn-path-edge-index"));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_darts(s),0,2},{require_drawn_path_edges(s),0,1},{require_drawn_dart_trace_union(s),0,2},
    {sets.Image,2,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-path-direction-supports");
  Symbol g = statement.x, graph = fst(X), path = snd(X), verts = fst(graph), edges = unary(require_drawn_path_edges(s),path);
  Theorem given = logic_assume(g);
  PathCarrier p = {X,drawn_dart_set(verts,edges),edges,verts,path_index_view(X,given),given};
  Theorem whole = path_direction_partition(&p,g), separate = path_direction_disjoint(&p,g);
  Theorem first = path_direction_trace(Y,path,&p.path,false,g), second = path_direction_trace(Y,path,&p.path,true,g);
  Theorem result = topology_matched(conjoin(conjoin(whole,separate),conjoin(first,second)),statement.y);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return result;
}
