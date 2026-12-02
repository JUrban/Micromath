static Theorem identity_permutation(Symbol carrier, Symbol guard) {
  DefinitionState *s = topology_state;
  Symbol body = context.Bvar0, graph = fun_graph(s,carrier,body);
  Symbol all = fun_graph_injectivity_predicate(carrier,body), w = fol_witness(all,false);
  ThmBody rows = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  ThmBody row = topology_application(rows.y,boolean.Impl);
  Symbol h = both(both(guard,rows.x),row.x);
  Theorem trivial = topology_matched(logic_and_right(logic_assume(h)),row.y);
  Theorem injectivity = fol_all_intro(all,logic_curry(logic_curry(trivial)));
  Theorem injective = bool_implication_transitive(injectivity,fun_graph_injective(s,carrier,body));
  Theorem domain = logic_from_truth(guard,proof_equation(fun_graph_domain(s,carrier,body)));
  Theorem image = logic_from_truth(guard,proof_equation(fun_graph_identity_range(s,carrier)));
  Theorem definition = topology_opened(require_permutation_on(s),carrier,graph);
  return fol_rewrite_reverse(topology_matched(conjoin(injective,conjoin(domain,image)),get_thm(definition)->f),definition);
}

static Theorem upair_point(Symbol a, Symbol b, bool second, Symbol guard) {
  Symbol x = second ? b : a, other = second ? a : b;
  Theorem atPoint = logic_or_intro(reflexive(guard,x),eq_value(x,other),second);
  return fol_rewrite_reverse(atPoint,set_upair_membership(x,a,b));
}

static Theorem single_edge_step(const Splice *id, Symbol edge, Symbol cuts, Theorem swap,
                                Symbol point, Theorem member, SwitchAt index) {
  Theorem oldValue = select_swapped_map(id,edge,cuts,swap,point,member,index);
  Symbol exchanged = switch_at(id->a,id->b,point);
  Theorem identity = topology_finite_label_value(id->carrier,context.Bvar0,exchanged,index.typed);
  return topology_equal_chain(oldValue,identity);
}

static Theorem single_edge_composition(const Splice *id, Symbol edge, Symbol cuts, Theorem swap,
                                       Symbol all, Symbol guard) {
  Symbol w = fol_witness(all,false), graph = require_graph_apply(topology_state);
  ThmBody row = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(guard,row.x);
  Theorem member = topology_matched(logic_and_right(logic_assume(h)),set_in(w,id->carrier));
  SwitchAt index = switch_details(id,w,member);
  Symbol other = switch_at(id->a,id->b,w);
  Theorem first = single_edge_step(id,edge,cuts,swap,w,member,index);
  Theorem second = single_edge_step(id,edge,cuts,swap,other,index.typed,switch_details(id,other,index.typed));
  Theorem twice = topology_equal_chain(topology_guarded_argument(graph,first,edge,true),second);
  twice = topology_equal_chain(twice,index.involution);
  Theorem node = topology_finite_label_value(id->carrier,context.Bvar0,w,member);
  Theorem result = topology_equal_chain(topology_guarded_argument(graph,twice,id->old,true),node);
  return fol_all_intro(all,logic_curry(topology_matched(result,row.y)));
}

static Theorem single_edge_face(Symbol d, Symbol p, Symbol a, Symbol b, Theorem perm,
                                Theorem aIn, Theorem step) {
  DefinitionState *s = topology_state;
  Symbol guard = get_thm(perm)->x, data = pair(d,p), orbit = term(require_finite_orbit(s),data,a);
  Theorem start = use_map_law(four_color_finitary_fact(s,"orbit-self",data,a),aIn);
  Theorem closed = use_map_law(four_color_finitary_fact(s,"permutation-closed-carrier",d,p),perm);
  Theorem stable = use_map_law(four_color_finitary_fact(s,"orbit-closed",data,a),closed);
  stable = fol_rewrite(stable,topology_opened(require_closed_under(s),orbit,p));
  Theorem reached = fol_apply_bounded(fol_all_eliminate(stable,a),start,NULL);
  reached = rewrite(reached,topology_guarded_argument(sets.In,step,orbit,false));
  Symbol dart = set_subset_witness(d,orbit), h = both(guard,set_in(dart,d));
  Theorem choices = fol_rewrite(logic_and_right(logic_assume(h)),set_upair_membership(dart,a,b));
  Theorem starts[2] = {start,reached}, darts[2] = {a,b}, branches[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol k = both(h,eq_value(dart,darts[i]));
    Theorem same = logic_eq_symmetry(logic_and_right(logic_assume(k)));
    branches[i] = rewrite(logic_weaken(k,starts[i]),topology_guarded_argument(sets.In,same,orbit,false));
  }
  Theorem covers = set_subset_intro(d,orbit,logic_curry(logic_or_cases(choices,branches[0],branches[1])));
  Theorem contained = logic_from_truth(guard,four_color_finitary_fact(s,"orbit-subset",data,a));
  return fol_rewrite(conjoin(contained,covers),set_extensionality(orbit,d));
}

static Theorem single_drawn_edge_map(void) {
  DefinitionState *s = topology_state;
  require_topology_theorem(s,jordan_challenge("permutation-swap-exists"));
  const char *laws[] = {"orbit-self","orbit-subset","orbit-closed","permutation-closed-carrier"};
  for (unsigned i = 0; i < sizeof laws / sizeof *laws; ++i)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(laws[i]));
  (void)topology_cardinal_truth("finite-upair",X,Y);
  FolFold uniform[12];
  topology_uniform_scopes(uniform);
  FolOperator operators[] = {{require_permutation_on(s),0,2},{require_graph_apply(s),0,2},
                             {require_is_finite_map(s),0,1},{require_finite(s),0,1},
                             {require_permutation_successor_swap(s),0,2},{require_function_graph(s),2,2},
                             {require_closed_under(s),0,2},{require_finite_orbit(s),0,2}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds,sizeof operators / sizeof *operators,operators);
  Symbol challenge = definition_require(s,&jordan_challenge("single-drawn-edge-map")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol g = law.x, a = pair(X,Y), b = pair(Y,X), d = set_upair(a,b), cuts = pair(a,b);
  Symbol n = fun_graph(s,d,context.Bvar0), h = both(g,eq_value(a,b));
  Theorem falsehood = logic_contradiction(topology_matched(fol_object_congruence(
      logic_and_right(logic_assume(h)),fst(context.Bvar0)),eq_value(X,Y)),logic_extract(h,g),boolean.False);
  Theorem apart = topology_negate_after_contradiction(falsehood);
  Theorem idPerm = identity_permutation(d,g);
  Splice id = permutation_data(d,n,a,b,idPerm);
  id.aIn = upair_point(a,b,false,g);
  id.bIn = upair_point(a,b,true,g);
  id.apart = apart;
  Symbol e;
  Theorem change = swapped_exists(&id,cuts,idPerm,&e);
  Theorem perm = logic_and_left(change), swap = logic_and_right(change);
  Theorem aEdge = single_edge_step(&id,e,cuts,swap,a,id.aIn,switch_details(&id,a,id.aIn));
  Theorem bEdge = single_edge_step(&id,e,cuts,swap,b,id.bIn,switch_details(&id,b,id.bIn));
  aEdge = topology_equal_chain(aEdge,swap_at_a(&id,g));
  bEdge = topology_equal_chain(bEdge,swap_at_b(&id,g));
  Theorem aNode = topology_finite_label_value(d,context.Bvar0,a,id.aIn);
  Theorem bNode = topology_finite_label_value(d,context.Bvar0,b,id.bIn);
  Theorem oneFace = single_edge_face(d,e,a,b,perm,id.aIn,aEdge);
  Symbol map = pair(d,pair(e,pair(n,e))), valid = require_is_finite_map(s);
  Theorem definition = topology_opened(valid,map,map);
  Symbol all = get_thm(definition)->f;
  for (unsigned i = 0; i < 4; ++i)
    all = topology_application(all,boolean.And).y;
  Theorem composition = single_edge_composition(&id,e,cuts,swap,all,g);
  Theorem finite = logic_from_truth(g,topology_cardinal_truth("finite-upair",a,b));
  Theorem fields = conjoin(finite,conjoin(perm,conjoin(idPerm,conjoin(perm,composition))));
  Theorem mapValid = fol_rewrite_reverse(topology_matched(fields,get_thm(definition)->f),definition);
  Theorem props = conjoin(conjoin(aEdge,bEdge),conjoin(conjoin(aNode,bNode),oneFace));
  Theorem result = fol_exists_intro(law.y,pair(e,n),conjoin(mapValid,props));
  fol_operators_end(folds,sizeof operators / sizeof *operators);
  topology_uniform_end(uniform);
  return result;
}
