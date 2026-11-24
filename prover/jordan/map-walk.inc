/* Generic vertex transport: graph facts do not depend on plane geometry. */
static Theorem map_walk_graph(void) {
  FolFold folds[12],coordinates[8],axis[3],walk[6],mapfold;walk_scopes(folds,coordinates,axis,walk);
  Symbol map=require_map_walk(topology_state);proof_recipes_add_constructor(map);fol_fold_binder_begin(&mapfold,map,2);
  FolFold raw;fol_unfold_begin(&raw,require_map_walk(topology_state));
  Theorem def=topology_opened(map,X,Y);ThmBody graph=topology_application(get_thm(def)->f,require_function_graph(topology_state));
  Symbol count=topology_walk_count(X);
  Theorem natural=logic_from_truth(boolean.True,topology_walk_count_natural(X));
  Theorem length=topology_chain(proof_diagonal_congruence(require_walk_count(topology_state),def),topology_exact_truth(logic_close(topology_walk_graph_count(count,graph.y,natural))));
  Theorem projection=def;
  Theorem function=topology_chain(fun_graph_function(topology_state,graph.x,graph.y),proof_diagonal_congruence(require_function(topology_state),proof_symm(projection)));
  Theorem domain=topology_exact_truth(fun_graph_domain(topology_state,graph.x,graph.y));
  domain=topology_chain(proof_diagonal_congruence(require_function_domain(topology_state),projection),domain);
  Theorem result=logic_close(bool_implications_conjoin(topology_exact_under(boolean.True,length),bool_implications_conjoin(logic_from_truth(boolean.True,function),topology_exact_under(boolean.True,domain))));
  fol_fold_end(&raw);fol_fold_end(&mapfold);walk_end_scopes(folds,coordinates,axis,walk);return result;
}
static Theorem map_walk_value(void) {
  /* Prepare the shared graph recipe before installing geometric folds. */
  (void)fun_graph_value(topology_state,X,Y,X);
  FolFold folds[12],coordinates[8],axis[3],walk[6],mapfold;walk_scopes(folds,coordinates,axis,walk);
  Symbol map=require_map_walk(topology_state);proof_recipes_add_constructor(map);fol_fold_binder_begin(&mapfold,map,2);
  Symbol w=unary(boolean.P0,X),body=unary(boolean.P1,X),apply=require_graph_apply(topology_state);
  Theorem def=topology_opened(map,w,body);ThmBody graph=topology_application(get_thm(def)->f,require_function_graph(topology_state));
  Symbol g=set_in(Y,unary(require_natural_successor(topology_state),topology_walk_count(w)));
  Theorem member=topology_matched(logic_assume(g),set_in(Y,graph.x));
  Theorem result=bool_implication_transitive(member,fun_graph_value(topology_state,graph.x,graph.y,Y));
  result=topology_equal_chain(result,topology_exact_under(g,fol_value(Y,graph.y)));
  Theorem projection=def;
  Theorem opening=topology_chain(proof_congruence(apply,projection,proof_refl(Y)),topology_opened(apply,get_thm(def)->f,Y));
  result=topology_equal_chain(topology_exact_under(g,opening),result);
  result=walk_finish("map-walk-value",result);
  fol_fold_end(&mapfold);walk_end_scopes(folds,coordinates,axis,walk);return result;
}

static Theorem map_walk_endpoints(void) {
  require_topology_theorem(topology_state,jordan_challenge("map-walk-graph"));require_topology_theorem(topology_state,jordan_challenge("map-walk-value"));
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[5];walk_scopes(folds,coordinates,axis,walk);
  Symbol map=require_map_walk(topology_state),end=require_walk_end(topology_state),nat=require_natural(topology_state),succ=require_successor(topology_state),ops[]={map,end,nat,succ,require_to_nat(topology_state)};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);if(!i)fol_fold_binder_begin(more+i,ops[i],2);else fol_fold_begin(more+i,ops[i]);}
  Symbol n=topology_walk_count(X),mapped=term(map,X,Y),next=unary(require_natural_successor(topology_state),n),domain=unary(succ,n),g=unary(nat,n),to=require_to_nat(topology_state),apply=require_graph_apply(topology_state),let=definition_symbol(topology_state,"context.Let");
  Theorem natural=logic_assume(g),length=logic_and_left(logic_from_truth(g,topology_truth("map-walk-graph",X,Y))),indexFixed=topology_walk_fixed_natural(n,natural),nextEq=topology_walk_next_as_successor(n,natural);
  Theorem members[2];members[0]=topology_natural_zero_successor(n,natural);
  Theorem reflexive=logic_from_truth(g,proof_equation(eq_reflexive(n)));
  members[1]=logic_rewrite_reverse(logic_or_intro(reflexive,set_in(n,n),true),topology_exact_truth(topology_walk_set_truth("successor-membership",n,n)));
  members[1]=logic_eq_rewrite(members[1],topology_guarded_argument(sets.In,logic_eq_symmetry(indexFixed),domain,false));
  Symbol indices[]={boolean.False,unary(to,n)},endpoints[]={require_walk_start(topology_state),end};Theorem results[2];
  for(unsigned i=0;i<2;++i){
    members[i]=logic_eq_rewrite(members[i],topology_guarded_argument(sets.In,logic_eq_symmetry(nextEq),indices[i],true));
    Theorem value=topology_implication("map-walk-value",term(boolean.Pair,X,Y),indices[i],topology_matched(members[i],set_in(indices[i],next)));
    Theorem opening=topology_exact_under(g,topology_opened(endpoints[i],mapped,mapped));
    if(i){Theorem count=fol_object_congruence(length,unary(to,context.Bvar0));opening=topology_equal_chain(opening,topology_guarded_argument(apply,count,(mapped),true));}
    results[i]=topology_equal_chain(opening,value);
    Theorem old=proof_symm(topology_opened(endpoints[i],X,X));
    results[i]=topology_equal_chain(results[i],topology_exact_under(g,proof_congruence(let,old,proof_refl(Y))));
  }
  Theorem result=walk_finish("map-walk-endpoints",bool_implications_conjoin(results[0],results[1]));
  for(int i=4;i>=0;--i)fol_fold_end(more+i);
  walk_end_scopes(folds,coordinates,axis,walk);return result;
}

static Theorem map_walk_range(void) {
  (void)fun_graph_range_subset(topology_state,X,Y,X);
  FolFold folds[12],coordinates[8],axis[3],walk[6],mapfold;walk_scopes(folds,coordinates,axis,walk);
  Symbol map=require_map_walk(topology_state);proof_recipes_add_constructor(map);fol_fold_binder_begin(&mapfold,map,2);
  Symbol w=unary(boolean.P0,X),body=unary(boolean.P1,X),mapped=term(map,w,body);
  Theorem def=topology_opened(map,w,body);ThmBody graph=topology_application(get_thm(def)->f,require_function_graph(topology_state));
  Theorem law=fun_graph_range_subset(topology_state,graph.x,graph.y,Y);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("map-walk-range")->recipe),guard=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem result=bool_implication_transitive(topology_matched(logic_assume(guard),get_thm(law)->x),law);
  Theorem projection=def;
  Theorem range=topology_chain(topology_opened(require_function_image(topology_state),(mapped),(mapped)),proof_congruence(sets.Image,projection,proof_refl(unary(boolean.P1,context.Bvar0))));
  result=logic_rewrite_reverse(topology_matched(result,set_subset(fun_image(get_thm(def)->f),Y)),proof_congruence(sets.Subset,range,proof_refl(Y)));
  result=walk_finish("map-walk-range",result);
  fol_fold_end(&mapfold);walk_end_scopes(folds,coordinates,axis,walk);return result;
}

static Theorem map_walk_valid(void) {
  const char *deps[]={"map-walk-graph","map-walk-range","map-walk-edges"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edgefolds[3],more[3];walk_edge_scopes(folds,coordinates,axis,walk,edgefolds);
  Symbol map=require_map_walk(topology_state),nat=require_natural(topology_state),succ=require_successor(topology_state),ops[]={map,nat,succ};for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);if(!i)fol_fold_binder_begin(more+i,ops[i],2);else fol_fold_begin(more+i,ops[i]);}
  Symbol challenge=definition_require(topology_state,&jordan_challenge("map-walk-valid")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Symbol mapped=term(map,X,Y),aligned=require_axis_aligned(topology_state),next=require_natural_successor(topology_state);
  Theorem given=logic_assume(g),natural=logic_and_left(given),rest=logic_and_right(given),types=logic_and_left(rest),oldEdges=logic_and_right(rest);
  Theorem graphFacts=logic_from_truth(g,topology_truth("map-walk-graph",X,Y)),length=logic_and_left(graphFacts),facts=logic_and_right(graphFacts),function=logic_and_left(facts),domain=logic_and_right(facts);
  Theorem newNatural=logic_eq_rewrite(natural,fol_predicate_congruence(logic_eq_symmetry(length),unary(nat,context.Bvar0)));
  Theorem nextLength=fol_object_congruence(length,unary(next,context.Bvar0));domain=topology_equal_chain(domain,logic_eq_symmetry(nextLength));
  Theorem range=topology_implication("map-walk-range",term(boolean.Pair,X,Y),require_complex_set(topology_state),types);
  Symbol predicate=term(aligned,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0));
  Theorem edges=topology_implication("map-walk-edges",term(boolean.Pair,X,Y),predicate,bool_implications_conjoin(natural,oldEdges));
  edges=logic_rewrite(edges,topology_opened(require_walk_edges(topology_state),mapped,predicate));
  Theorem target=topology_walk_structure(mapped);
  Theorem result=bool_implications_conjoin(newNatural,bool_implications_conjoin(function,bool_implications_conjoin(domain,bool_implications_conjoin(range,edges))));
  result=logic_rewrite_reverse(topology_matched(result,get_thm(target)->f),target);result=walk_finish("map-walk-valid",result);
  for(int i=2;i>=0;--i)fol_fold_end(more+i);
  walk_edge_end(folds,coordinates,axis,walk,edgefolds);return result;
}

static Theorem coordinate_embedding_valid(bool vertical) {
  require_topology_theorem(topology_state,jordan_challenge("map-walk-valid"));
  const char *deps[]={"cpx-pair-valid","cpx-set-membership","cpx-pair-real","cpx-pair-imag"};for(unsigned i=0;i<4;++i)require_complex_theorem(topology_state,complex_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edgefolds[3],more[4];walk_edge_scopes(folds,coordinates,axis,walk,edgefolds);
  Symbol map=require_map_walk(topology_state),nat=require_natural(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),ops[]={map,nat,re,im};for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);if(!i)fol_fold_binder_begin(more+i,ops[i],2);else fol_fold_begin(more+i,ops[i]);}
  Symbol op=vertical?require_vertical_walk(topology_state):require_horizontal_walk(topology_state),pair=require_complex_pair(topology_state),g=unary(nat,topology_walk_count(X));
  Theorem definition=topology_opened(op,X,Y);ThmBody mapping=topology_application(get_thm(definition)->f,map);
  Theorem law=topology_truth("map-walk-valid",mapping.x,mapping.y);ThmBody arrow=topology_application(get_thm(law)->f,boolean.Impl),premise=topology_application(arrow.x,boolean.And),rest=topology_application(premise.y,boolean.And);
  Symbol types=rest.x,k=fol_witness(types,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(types,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  ThmBody member=topology_application(at.y,sets.In),value=topology_application(member.x,pair);
  Theorem typed=logic_from_truth(h,complex_truth(topology_state,"cpx-pair-valid",value.x,value.y));
  typed=logic_rewrite_reverse(typed,complex_equation(topology_state,"cpx-set-membership",member.x,member.x));
  Theorem allTypes=fol_all_intro(types,logic_curry(topology_matched(typed,at.y)));
  ThmBody edges=topology_application(rest.y,require_walk_edges(topology_state));Theorem edgeDef=topology_opened(require_walk_edges(topology_state),edges.x,edges.y);Symbol every=get_thm(edgeDef)->f;k=fol_witness(every,false);
  at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);h=term(boolean.And,g,at.x);
  ThmBody endpoints=topology_application(at.y,require_axis_aligned(topology_state)),first=topology_application(endpoints.x,pair),second=topology_application(endpoints.y,pair);
  const char *projection=vertical?"cpx-pair-real":"cpx-pair-imag";
  Theorem equal=topology_chain(complex_equation(topology_state,projection,first.x,first.y),proof_symm(complex_equation(topology_state,projection,second.x,second.y)));
  Theorem alignment=topology_opened(require_axis_aligned(topology_state),endpoints.x,endpoints.y);ThmBody choices=topology_application(get_thm(alignment)->f,boolean.Or);
  Theorem property=logic_or_intro(topology_exact_under(h,equal),vertical?choices.y:choices.x,!vertical);
  property=logic_rewrite_reverse(topology_matched(property,get_thm(alignment)->f),alignment);
  Theorem allEdges=logic_rewrite_reverse(fol_all_intro(every,logic_curry(property)),edgeDef);
  Theorem assumptions=bool_implications_conjoin(logic_assume(g),bool_implications_conjoin(allTypes,allEdges));
  Theorem result=logic_apply(logic_from_truth(g,law),topology_matched(assumptions,arrow.x));
  result=logic_rewrite_reverse(result,proof_diagonal_congruence(require_rectilinear_walk(topology_state),definition));
  result=walk_finish(vertical?"vertical-walk-valid":"horizontal-walk-valid",result);
  for(int i=3;i>=0;--i)fol_fold_end(more+i);
  walk_edge_end(folds,coordinates,axis,walk,edgefolds);return result;
}
static Theorem horizontal_walk_valid(void){return coordinate_embedding_valid(false);}
static Theorem vertical_walk_valid(void){return coordinate_embedding_valid(true);}

/* Transport an arbitrary predicate on endpoint pairs, once for all mappings. */
static Theorem map_walk_edges(void) {
  require_topology_theorem(topology_state,jordan_challenge("map-walk-graph"));require_topology_theorem(topology_state,jordan_challenge("map-walk-value"));
  const char *deps[]={"successor-membership","nat-member","ordinal-successor-comparison"};for(unsigned i=0;i<3;++i)require_set_theory_theorem(topology_state,set_theory_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edgefolds[3],more[3];walk_edge_scopes(folds,coordinates,axis,walk,edgefolds);
  Symbol map=require_map_walk(topology_state),nat=require_natural(topology_state),succ=require_successor(topology_state),ops[]={map,nat,succ};for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);if(!i)fol_fold_binder_begin(more+i,ops[i],2);else fol_fold_begin(more+i,ops[i]);}
  Symbol w=unary(boolean.P0,X),body=unary(boolean.P1,X),n=topology_walk_count(w),mapped=term(map,w,body),graph=(mapped),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state),edges=require_walk_edges(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("map-walk-edges")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),natural=logic_and_left(given),source=logic_and_right(given),length=logic_and_left(logic_from_truth(g,topology_truth("map-walk-graph",w,body)));
  Theorem target=topology_opened(edges,mapped,Y);Symbol every=get_thm(target)->f,k=fol_witness(every,false),kn=unary(next,k);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem indexTransport=topology_guarded_argument(sets.In,logic_weaken(h,length),k,true);
  Theorem member=logic_eq_rewrite(topology_matched(logic_and_right(logic_assume(h)),topology_application(get_thm(indexTransport)->y,equality_axioms.Eq).x),indexTransport);member=topology_matched(member,set_in(k,n));
  Theorem natn=logic_weaken(h,natural),bound=topology_walk_successor_member(n,k,natn,logic_or_intro(member,eq_value(k,n),false));
  Theorem first=topology_implication("map-walk-value",X,k,bound);bound=topology_walk_next_member(n,k,natn,member);
  Theorem second=topology_implication("map-walk-value",X,kn,bound);
  ThmBody old=topology_application(get_thm(source)->y,edges);
  Theorem all=logic_rewrite(logic_weaken(h,source),topology_opened(edges,old.x,old.y));
  Theorem property=logic_apply(fol_all_eliminate(all,k),member);
  Symbol left=topology_application(get_thm(first)->y,equality_axioms.Eq).y;
  Theorem pair=topology_equal_chain(topology_guarded_argument(boolean.Pair,first,term(apply,graph,kn),false),topology_guarded_argument(boolean.Pair,second,left,true));
  Theorem transport=fol_predicate_congruence(logic_eq_symmetry(pair),Y);
  property=logic_eq_rewrite(topology_matched(property,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem result=fol_all_intro(every,logic_curry(topology_matched(property,at.y)));
  result=logic_rewrite_reverse(result,target);result=walk_finish("map-walk-edges",result);
  for(int i=2;i>=0;--i)fol_fold_end(more+i);
  walk_edge_end(folds,coordinates,axis,walk,edgefolds);return result;
}
