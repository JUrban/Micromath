/* Graph interfaces for interval restriction, before geometric validity. */
static void slice_walk_scopes(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold walk[6],FolFold more[6],FolFold *slice) {
  concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol op=require_slice_walk(topology_state);proof_recipes_add_constructor(op);fol_fold_begin(slice,op);
}
static void slice_walk_end_scopes(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold walk[6],FolFold more[6],FolFold *slice) {
  fol_fold_end(slice);concat_walk_scopes_end(folds,coordinates,axis,walk,more);
}
static Theorem slice_walk_graph(void) {
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],slice;slice_walk_scopes(folds,coordinates,axis,walk,more,&slice);
  FolFold raw;fol_unfold_begin(&raw,require_slice_walk(topology_state));
  Theorem def=topology_opened(require_slice_walk(topology_state),X,Y);ThmBody graph=topology_application(get_thm(def)->f,require_function_graph(topology_state));
  Symbol count=unary(require_to_nat(topology_state),unary(boolean.P1,Y));
  Theorem natural=logic_from_truth(boolean.True,walk_arithmetic_truth("to-nat-closed",unary(boolean.P1,Y),Y));
  Theorem length=topology_chain(proof_diagonal_congruence(require_walk_count(topology_state),def),topology_exact_truth(logic_close(topology_walk_graph_count(count,graph.y,natural))));
  Theorem projection=def;
  Theorem function=topology_chain(fun_graph_function(topology_state,graph.x,graph.y),proof_diagonal_congruence(require_function(topology_state),proof_symm(projection)));
  Theorem domain=topology_chain(proof_diagonal_congruence(require_function_domain(topology_state),projection),topology_exact_truth(fun_graph_domain(topology_state,graph.x,graph.y)));
  Theorem result=logic_close(bool_implications_conjoin(topology_exact_under(boolean.True,length),bool_implications_conjoin(logic_from_truth(boolean.True,function),topology_exact_under(boolean.True,domain))));
  fol_fold_end(&raw);slice_walk_end_scopes(folds,coordinates,axis,walk,more,&slice);return result;
}
static Theorem slice_walk_length_natural(void) {
  require_topology_theorem(topology_state,jordan_challenge("slice-walk-graph"));require_arithmetic_theorem(topology_state,arithmetic_challenge("to-nat-closed"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],slice;slice_walk_scopes(folds,coordinates,axis,walk,more,&slice);
  Symbol count=unary(boolean.P1,Y);Theorem natural=walk_arithmetic_truth("to-nat-closed",count,count);
  Theorem length=topology_exact_truth(logic_close(logic_and_left(logic_from_truth(boolean.True,topology_truth("slice-walk-graph",X,Y)))));
  Theorem result=topology_chain(natural,proof_diagonal_congruence(require_natural(topology_state),proof_symm(length)));
  slice_walk_end_scopes(folds,coordinates,axis,walk,more,&slice);return result;
}
static Theorem slice_walk_value(void) {
  (void)fun_graph_value(topology_state,X,Y,X);
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],slice;slice_walk_scopes(folds,coordinates,axis,walk,more,&slice);
  Symbol w=unary(boolean.P0,X),bounds=unary(boolean.P1,X),apply=require_graph_apply(topology_state),count=unary(require_to_nat(topology_state),unary(boolean.P1,bounds));
  Theorem def=topology_opened(require_slice_walk(topology_state),w,bounds);ThmBody graph=topology_application(get_thm(def)->f,require_function_graph(topology_state));Symbol g=set_in(Y,unary(require_natural_successor(topology_state),count));
  Theorem result=bool_implication_transitive(topology_matched(logic_assume(g),set_in(Y,graph.x)),fun_graph_value(topology_state,graph.x,graph.y,Y));result=topology_equal_chain(result,topology_exact_under(g,fol_value(Y,graph.y)));
  Theorem projection=def;
  Theorem opening=topology_chain(proof_congruence(apply,projection,proof_refl(Y)),topology_opened(apply,get_thm(def)->f,Y));result=topology_equal_chain(topology_exact_under(g,opening),result);result=walk_finish("slice-walk-value",result);
  slice_walk_end_scopes(folds,coordinates,axis,walk,more,&slice);return result;
}
static Theorem slice_walk_endpoints(void) {
  require_topology_theorem(topology_state,jordan_challenge("slice-walk-graph"));require_topology_theorem(topology_state,jordan_challenge("slice-walk-value"));require_arithmetic_theorem(topology_state,arithmetic_challenge("to-nat-closed"));require_arithmetic_theorem(topology_state,arithmetic_challenge("int-add-zero-right"));
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],slice;slice_walk_scopes(folds,coordinates,axis,walk,more,&slice);
  Symbol to=require_to_nat(topology_state),a=unary(to,unary(boolean.P0,Y)),m=unary(to,unary(boolean.P1,Y)),op=require_slice_walk(topology_state),w=term(op,X,Y),apply=require_graph_apply(topology_state),graph=(X),pair=term(boolean.Pair,X,Y);
  Theorem na=logic_from_truth(boolean.True,walk_arithmetic_truth("to-nat-closed",unary(boolean.P0,Y),Y)),nm=logic_from_truth(boolean.True,walk_arithmetic_truth("to-nat-closed",unary(boolean.P1,Y),Y));
  Theorem zero=topology_natural_zero_successor(m,nm);zero=logic_eq_rewrite(zero,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(m,nm)),boolean.False,true));
  Theorem first=topology_implication("slice-walk-value",pair,boolean.False,zero),zeroAdd=topology_equal_chain(logic_from_truth(boolean.True,walk_arithmetic_truth("int-add-zero-right",a,a)),walk_integer_fixed(a,na));
  first=topology_equal_chain(first,topology_guarded_argument(apply,zeroAdd,graph,true));first=topology_equal_chain(topology_exact_under(boolean.True,topology_opened(require_walk_start(topology_state),w,w)),first);
  Theorem bound=topology_walk_successor_member(m,m,nm,logic_or_intro(logic_from_truth(boolean.True,proof_equation(eq_reflexive(m))),set_in(m,m),true));
  Theorem last=topology_implication("slice-walk-value",pair,m,bound),length=logic_and_left(logic_from_truth(boolean.True,topology_truth("slice-walk-graph",X,Y)));
  Theorem index=topology_equal_chain(fol_object_congruence(length,unary(to,context.Bvar0)),topology_walk_fixed_natural(m,nm));
  Theorem opening=topology_equal_chain(topology_exact_under(boolean.True,topology_opened(require_walk_end(topology_state),w,w)),topology_guarded_argument(apply,index,(w),true));last=topology_equal_chain(opening,last);
  Theorem result=walk_finish("slice-walk-endpoints",logic_close(bool_implications_conjoin(first,last)));slice_walk_end_scopes(folds,coordinates,axis,walk,more,&slice);return result;
}

static void slice_bounds_prepare(void) {
  const char *deps[]={"natural-interval-inclusion","sum-index-strict","sum-index-shift","sum-index-successor","slice-walk-graph","slice-walk-value"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("to-nat-closed"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));
}
/* Interval inclusion is prepared once per slice, outside the vertex binder. */
static Theorem slice_interval(Symbol bounds,Symbol n,Theorem nn,Theorem end,Theorem *na,Theorem *nm) {
  Symbol g=get_thm(nn)->x,to=require_to_nat(topology_state),a=unary(to,unary(boolean.P0,bounds)),m=unary(to,unary(boolean.P1,bounds));
  *na=logic_from_truth(g,walk_arithmetic_truth("to-nat-closed",unary(boolean.P0,bounds),bounds));
  *nm=logic_from_truth(g,walk_arithmetic_truth("to-nat-closed",unary(boolean.P1,bounds),bounds));
  return topology_implication("natural-interval-inclusion",term(boolean.Pair,a,m),n,bool_implications_conjoin(bool_implications_conjoin(*na,*nm),bool_implications_conjoin(nn,end)));
}
static Theorem slice_shift_member(Symbol a,Symbol m,Symbol n,Symbol k,Theorem numbers,Theorem inclusion,Theorem member,bool closed) {
  Symbol sum=term(require_integer_add(topology_state),a,m),value=term(require_integer_add(topology_state),a,k);
  Theorem shifted=topology_implication(closed?"sum-index-shift":"sum-index-strict",term(boolean.Pair,a,m),k,bool_implications_conjoin(numbers,member));
  if(closed)shifted=logic_and_left(shifted);
  Symbol from=closed?unary(require_successor(topology_state),sum):sum,to=closed?unary(require_successor(topology_state),n):n;
  return topology_subset_member(value,from,to,inclusion,shifted);
}
static Theorem slice_walk_edges(void) {
  slice_bounds_prepare();
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],slice,edgefold;slice_walk_scopes(folds,coordinates,axis,walk,more,&slice);
  Symbol edges=require_walk_edges(topology_state);proof_recipes_add_constructor(edges);fol_fold_binder_begin(&edgefold,edges,2);
  Symbol old=unary(boolean.P0,X),bounds=unary(boolean.P1,X),n=topology_walk_count(old),to=require_to_nat(topology_state),a=unary(to,unary(boolean.P0,bounds)),m=unary(to,unary(boolean.P1,bounds)),w=term(require_slice_walk(topology_state),old,bounds),graph=(w),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state),add=require_integer_add(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("slice-walk-edges")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),nn=logic_and_left(given),rest=logic_and_right(given),na,nm,inclusions=slice_interval(bounds,n,nn,logic_and_left(rest),&na,&nm),length=logic_and_left(logic_from_truth(g,topology_truth("slice-walk-graph",old,bounds)));
  Theorem def=topology_opened(edges,w,Y);Symbol every=get_thm(def)->f,k=fol_witness(every,false),kn=unary(next,k);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem transport=topology_guarded_argument(sets.In,logic_weaken(h,length),k,true),member=logic_eq_rewrite(topology_matched(logic_and_right(logic_assume(h)),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem numbers=bool_implications_conjoin(logic_weaken(h,na),logic_weaken(h,nm)),shifted=slice_shift_member(a,m,n,k,numbers,logic_weaken(h,logic_and_left(inclusions)),member,false);
  Symbol index=term(add,a,k);Theorem source=logic_rewrite(topology_matched(logic_weaken(h,logic_and_right(rest)),term(edges,old,Y)),topology_opened(edges,old,Y)),law=fol_all_eliminate(source,index),property=logic_apply(law,topology_matched(shifted,topology_application(get_thm(law)->y,boolean.Impl).x));
  Theorem closed[2]={topology_walk_successor_member(m,k,logic_weaken(h,nm),logic_or_intro(member,eq_value(k,m),false)),topology_walk_next_member(m,k,logic_weaken(h,nm),member)},values[2];Symbol indices[]={k,kn};
  for(unsigned q=0;q<2;++q)values[q]=topology_implication("slice-walk-value",X,indices[q],closed[q]);
  Theorem nk=topology_walk_set_apply("nat-member",m,k,bool_implications_conjoin(logic_weaken(h,nm),member));
  Theorem successor=topology_implication("sum-index-successor",a,k,bool_implications_conjoin(logic_weaken(h,na),nk));
  values[1]=topology_equal_chain(values[1],topology_guarded_argument(apply,logic_eq_symmetry(successor),(old),true));
  Theorem pair=topology_equal_chain(topology_guarded_argument(boolean.Pair,values[0],term(apply,graph,kn),false),topology_guarded_argument(boolean.Pair,values[1],term(apply,(old),index),true));
  transport=fol_predicate_congruence(logic_eq_symmetry(pair),Y);property=logic_eq_rewrite(topology_matched(property,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem result=fol_all_intro(every,logic_curry(topology_matched(property,at.y)));result=logic_rewrite_reverse(result,def);result=walk_finish("slice-walk-edges",result);
  fol_fold_end(&edgefold);slice_walk_end_scopes(folds,coordinates,axis,walk,more,&slice);return result;
}
static Theorem slice_walk_range(void) {
  slice_bounds_prepare();require_topology_theorem(topology_state,jordan_challenge("walk-vertex-range"));(void)fun_range_subset(X,Y);
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],slice;slice_walk_scopes(folds,coordinates,axis,walk,more,&slice);
  Symbol to=require_to_nat(topology_state),a=unary(to,unary(boolean.P0,Y)),m=unary(to,unary(boolean.P1,Y)),n=topology_walk_count(X),w=term(require_slice_walk(topology_state),X,Y),graph=(w),range=unary(require_function_image(topology_state),(X)),apply=require_graph_apply(topology_state),valid=require_rectilinear_walk(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("slice-walk-range")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),old=logic_and_left(given),parts=fol_rewrite(topology_matched(old,unary(valid,X)),topology_walk_structure(X)),nn=logic_and_left(parts),na,nm,inclusions=slice_interval(Y,n,nn,logic_and_right(given),&na,&nm);
  Theorem graphFacts=logic_and_right(logic_from_truth(g,topology_truth("slice-walk-graph",X,Y))),function=logic_and_left(graphFacts),domain=logic_and_right(graphFacts),law=fun_range_subset(graph,range);Symbol every=topology_application(get_thm(law)->x,boolean.And).y,k=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem transport=topology_guarded_argument(sets.In,logic_weaken(h,domain),k,true),member=logic_eq_rewrite(topology_matched(logic_and_right(logic_assume(h)),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem value=topology_implication("slice-walk-value",term(boolean.Pair,X,Y),k,member);
  member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,topology_walk_next_as_successor(m,logic_weaken(h,nm)),k,true));
  Theorem shifted=slice_shift_member(a,m,n,k,bool_implications_conjoin(logic_weaken(h,na),logic_weaken(h,nm)),logic_weaken(h,logic_and_right(inclusions)),member,true);
  Theorem inRange=topology_implication("walk-vertex-range",X,term(require_integer_add(topology_state),a,k),bool_implications_conjoin(logic_weaken(h,old),shifted));
  inRange=logic_eq_rewrite(inRange,topology_guarded_argument(sets.In,logic_eq_symmetry(value),range,false));
  inRange=logic_rewrite(inRange,proof_congruence(sets.In,topology_opened(apply,graph,k),proof_refl(range)));
  Theorem all=fol_all_intro(every,logic_curry(topology_matched(inRange,at.y))),result=bool_implication_transitive(topology_matched(bool_implications_conjoin(function,all),get_thm(law)->x),law);result=walk_finish("slice-walk-range",result);
  slice_walk_end_scopes(folds,coordinates,axis,walk,more,&slice);return result;
}

static Theorem slice_walk_valid(void) {
  const char *deps[]={"slice-walk-range","slice-walk-edges","slice-walk-length-natural"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],slice,edgefold;slice_walk_scopes(folds,coordinates,axis,walk,more,&slice);
  Symbol edges=require_walk_edges(topology_state);proof_recipes_add_constructor(edges);fol_fold_binder_begin(&edgefold,edges,2);
  Symbol valid=require_rectilinear_walk(topology_state),w=term(require_slice_walk(topology_state),X,Y),range=require_function_image(topology_state),oldRange=unary(range,(X)),newRange=unary(range,(w)),carrier=require_complex_set(topology_state),next=require_natural_successor(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("slice-walk-valid")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),parts=fol_rewrite(topology_matched(logic_and_left(given),unary(valid,X)),topology_walk_structure(X)),nn=logic_and_left(parts),rest=logic_and_right(logic_and_right(logic_and_right(parts))),rangeSubset=logic_and_left(rest),aligned=logic_and_right(rest);
  Theorem sub=topology_implication("slice-walk-range",X,Y,given),law=set_subset_transitive(newRange,oldRange,carrier),contained=bool_implication_transitive(topology_matched(bool_implications_conjoin(sub,rangeSubset),get_thm(law)->x),law);
  Symbol predicate=term(require_axis_aligned(topology_state),unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0));
  Theorem edgeDef=topology_opened(edges,X,predicate),source=logic_rewrite_reverse(topology_matched(aligned,get_thm(edgeDef)->f),edgeDef);
  Theorem all=topology_implication("slice-walk-edges",term(boolean.Pair,X,Y),predicate,bool_implications_conjoin(nn,bool_implications_conjoin(logic_and_right(given),source)));all=logic_rewrite(topology_matched(all,term(edges,w,predicate)),topology_opened(edges,w,predicate));
  Theorem facts=logic_from_truth(g,topology_truth("slice-walk-graph",X,Y)),length=logic_and_left(facts),graphFacts=logic_and_right(facts),function=logic_and_left(graphFacts),domain=logic_and_right(graphFacts);
  domain=topology_equal_chain(domain,logic_eq_symmetry(fol_object_congruence(length,unary(next,context.Bvar0))));
  Theorem natural=logic_from_truth(g,topology_truth("slice-walk-length-natural",X,Y)),target=topology_walk_structure(w),result=bool_implications_conjoin(natural,bool_implications_conjoin(function,bool_implications_conjoin(domain,bool_implications_conjoin(contained,all))));
  result=logic_rewrite_reverse(topology_matched(result,get_thm(target)->f),target);result=walk_finish("slice-walk-valid",result);
  fol_fold_end(&edgefold);slice_walk_end_scopes(folds,coordinates,axis,walk,more,&slice);return result;
}

/* A vertex is either the beginning of an edge or the final endpoint. */
static Theorem walk_vertex_in_trace(void) {
  const char *deps[]={"walk-vertex-range","walk-end-in-trace","walk-edge-in-trace","axis-trace-endpoints"};for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[2];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol toC=require_to_cpx(topology_state),end=require_walk_end(topology_state);fol_fold_begin(extra,toC);fol_fold_begin(extra+1,end);
  Symbol valid=require_rectilinear_walk(topology_state),n=topology_walk_count(X),graph=(X),apply=require_graph_apply(topology_state),value=term(apply,graph,Y),nextValue=term(apply,graph,unary(require_natural_successor(topology_state),Y)),trace=unary(require_walk_trace(topology_state),X),g=term(boolean.And,unary(valid,X),set_in(Y,unary(require_successor(topology_state),n)));
  Theorem given=logic_assume(g),old=logic_and_left(given),parts=fol_rewrite(old,topology_walk_structure(X)),nn=logic_and_left(parts),rest=logic_and_right(logic_and_right(logic_and_right(parts))),range=logic_and_left(rest),all=logic_and_right(rest);
  Theorem cases=logic_rewrite(logic_and_right(given),topology_exact_truth(topology_walk_set_truth("successor-membership",n,Y))),branches[2];
  Symbol h=term(boolean.And,g,set_in(Y,n));Theorem member=logic_and_right(logic_assume(h)),aligned=logic_apply(fol_all_eliminate(logic_weaken(h,all),Y),member),endpoint=logic_and_left(topology_implication("axis-trace-endpoints",value,nextValue,aligned));
  Theorem inRange=topology_implication("walk-vertex-range",X,Y,logic_weaken(h,given));
  Symbol image=unary(require_function_image(topology_state),graph),edge=term(require_axis_trace(topology_state),value,nextValue);
  Theorem typed=topology_subset_member(value,image,require_complex_set(topology_state),topology_matched(logic_weaken(h,range),set_subset(image,require_complex_set(topology_state))),topology_matched(inRange,set_in(value,image)));
  endpoint=logic_eq_rewrite(endpoint,topology_guarded_argument(sets.In,complex_fixed(value,typed),edge,false));
  member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(n,logic_weaken(h,nn))),Y,true));
  Theorem included=topology_implication("walk-edge-in-trace",X,Y,member);
  branches[0]=topology_subset_member(value,edge,trace,topology_matched(included,set_subset(edge,trace)),topology_matched(endpoint,set_in(value,edge)));
  h=term(boolean.And,g,eq_value(Y,n));Theorem same=topology_equal_chain(topology_guarded_argument(apply,logic_and_right(logic_assume(h)),graph,true),topology_guarded_argument(apply,logic_eq_symmetry(topology_walk_fixed_natural(n,logic_weaken(h,nn))),graph,true));
  same=topology_equal_chain(same,topology_exact_under(h,proof_symm(topology_opened(end,X,X))));
  Theorem last=topology_implication("walk-end-in-trace",X,X,logic_weaken(h,old));branches[1]=logic_eq_rewrite(last,topology_guarded_argument(sets.In,logic_eq_symmetry(same),trace,false));
  Theorem result=walk_finish("walk-vertex-in-trace",logic_or_cases(cases,branches[0],branches[1]));
  fol_fold_end(extra+1);fol_fold_end(extra);concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

static Theorem slice_walk_trace_subset(void) {
  const char *deps[]={"walk-vertex-in-trace","slice-walk-endpoints","slice-walk-length-natural","walk-contained-edges","slice-walk-edges","walk-trace-containment"};for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("int-add-zero-right"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],slice,edgefold;slice_walk_scopes(folds,coordinates,axis,walk,more,&slice);
  Symbol edges=require_walk_edges(topology_state);proof_recipes_add_constructor(edges);fol_fold_binder_begin(&edgefold,edges,2);
  Symbol valid=require_rectilinear_walk(topology_state),to=require_to_nat(topology_state),a=unary(to,unary(boolean.P0,Y)),m=unary(to,unary(boolean.P1,Y)),n=topology_walk_count(X),w=term(require_slice_walk(topology_state),X,Y),trace=unary(require_walk_trace(topology_state),X);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("slice-walk-trace-subset")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),old=logic_and_left(given),parts=fol_rewrite(topology_matched(old,unary(valid,X)),topology_walk_structure(X)),nn=logic_and_left(parts),na,nm,inclusions=slice_interval(Y,n,nn,logic_and_right(given),&na,&nm);
  Theorem zero=topology_natural_zero_successor(m,nm),firstIndex=slice_shift_member(a,m,n,boolean.False,bool_implications_conjoin(na,nm),logic_and_right(inclusions),zero,true);
  Theorem addZero=topology_equal_chain(logic_from_truth(g,walk_arithmetic_truth("int-add-zero-right",a,a)),walk_integer_fixed(a,na));
  firstIndex=logic_eq_rewrite(firstIndex,topology_guarded_argument(sets.In,addZero,unary(require_successor(topology_state),n),false));
  Theorem first=topology_implication("walk-vertex-in-trace",X,a,bool_implications_conjoin(old,firstIndex)),start=logic_and_left(logic_from_truth(g,topology_truth("slice-walk-endpoints",X,Y)));
  Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(start),trace,false);
  first=logic_eq_rewrite(topology_matched(first,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem self=logic_from_truth(g,set_subset_reflexive(trace)),oldEdges=topology_implication("walk-contained-edges",X,trace,bool_implications_conjoin(nn,self));
  Symbol predicate=set_subset(term(require_axis_trace(topology_state),unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)),ctx_lift(trace));
  Theorem newEdges=topology_implication("slice-walk-edges",term(boolean.Pair,X,Y),predicate,bool_implications_conjoin(nn,bool_implications_conjoin(logic_and_right(given),oldEdges))),natural=logic_from_truth(g,topology_truth("slice-walk-length-natural",X,Y));
  Theorem result=topology_implication("walk-trace-containment",w,trace,bool_implications_conjoin(natural,bool_implications_conjoin(first,newEdges)));result=walk_finish("slice-walk-trace-subset",result);
  fol_fold_end(&edgefold);slice_walk_end_scopes(folds,coordinates,axis,walk,more,&slice);return result;
}
static Theorem slice_walk_in(void) {
  require_topology_theorem(topology_state,jordan_challenge("slice-walk-valid"));require_topology_theorem(topology_state,jordan_challenge("slice-walk-trace-subset"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],slice,insideFold;slice_walk_scopes(folds,coordinates,axis,walk,more,&slice);
  Symbol inside=require_walk_in(topology_state);proof_recipes_add_constructor(inside);fol_fold_begin(&insideFold,inside);
  Symbol old=unary(boolean.P0,X),bounds=unary(boolean.P1,X),w=term(require_slice_walk(topology_state),old,bounds),trace=require_walk_trace(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("slice-walk-in")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),parts=logic_rewrite(topology_matched(logic_and_left(given),term(inside,old,Y)),topology_opened(inside,old,Y)),premise=bool_implications_conjoin(logic_and_left(parts),logic_and_right(given));
  Theorem valid=topology_implication("slice-walk-valid",old,bounds,premise),sub=topology_implication("slice-walk-trace-subset",old,bounds,premise),law=set_subset_transitive(unary(trace,w),unary(trace,old),Y),contained=bool_implication_transitive(topology_matched(bool_implications_conjoin(sub,logic_and_right(parts)),get_thm(law)->x),law),def=topology_opened(inside,w,Y);
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(valid,contained),get_thm(def)->f),def);result=walk_finish("slice-walk-in",result);
  fol_fold_end(&insideFold);slice_walk_end_scopes(folds,coordinates,axis,walk,more,&slice);return result;
}
