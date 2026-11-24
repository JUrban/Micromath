/* Edge intersection interfaces for the inductive prefix-arc construction. */
static Theorem grid_edges_excluded_endpoint(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-intersection"));
  FolFold folds[12],coordinates[8],axis[3],grid[5];grid_geometry_scopes(folds,coordinates,axis,grid);
  Symbol es[]={unary(boolean.P0,X),unary(boolean.P1,X)},p=unary(boolean.P0,es[0]),q=unary(boolean.P1,es[0]),r=unary(boolean.P0,es[1]),t=unary(boolean.P1,es[1]),trace=require_axis_trace(topology_state),first=term(trace,p,q),second=term(trace,r,t),intersection=set_intersect2(first,second),single=set_singleton(r),challenge=definition_require(topology_state,&jordan_challenge("grid-edges-excluded-endpoint")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),excluded=topology_matched(logic_and_right(given),term(boolean.And,unary(boolean.Not,eq_value(p,t)),unary(boolean.Not,eq_value(q,t))));Symbol z=set_subset_witness(intersection,single),h=term(boolean.And,g,set_in(z,intersection));
  Theorem members=logic_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(z,first,second)),classification=topology_implication("grid-edge-intersection",X,term(boolean.Pair,Y,z),bool_implications_conjoin(logic_weaken(h,logic_and_left(given)),members));
  Symbol direct=term(boolean.And,eq_value(p,r),eq_value(q,t)),reverse=term(boolean.And,eq_value(p,t),eq_value(q,r)),matching=term(boolean.Or,direct,reverse),ends=term(boolean.And,term(boolean.Or,eq_value(z,p),eq_value(z,q)),term(boolean.Or,eq_value(z,r),eq_value(z,t)));
  classification=topology_matched(classification,term(boolean.Or,matching,ends));Symbol mg=term(boolean.And,h,matching),dg=term(boolean.And,mg,direct),rg=term(boolean.And,mg,reverse),eg=term(boolean.And,h,ends);
  Theorem directNo=logic_contradiction(logic_and_right(logic_and_right(logic_assume(dg))),logic_weaken(dg,logic_and_right(excluded)),eq_value(z,r)),reverseNo=logic_contradiction(logic_and_left(logic_and_right(logic_assume(rg))),logic_weaken(rg,logic_and_left(excluded)),eq_value(z,r)),matchedNo=logic_or_cases(logic_and_right(logic_assume(mg)),directNo,reverseNo);
  Theorem ep=logic_and_right(logic_assume(eg));Symbol yes=term(boolean.And,eg,eq_value(z,r)),no=term(boolean.And,eg,eq_value(z,t));Theorem choices=logic_weaken(no,logic_and_left(ep)),bad[2];Symbol points[]={p,q};
  for(unsigned k=0;k<2;++k){Symbol local=term(boolean.And,no,eq_value(z,points[k]));Theorem same=topology_equal_chain(logic_eq_symmetry(logic_and_right(logic_assume(local))),logic_weaken(local,logic_and_right(logic_assume(no))));bad[k]=logic_contradiction(same,topology_matched(logic_weaken(local,k?logic_and_right(excluded):logic_and_left(excluded)),unary(boolean.Not,get_thm(same)->y)),eq_value(z,r));}
  Theorem endpoint=logic_or_cases(logic_and_right(ep),logic_and_right(logic_assume(yes)),logic_or_cases(choices,bad[0],bad[1]));
  Theorem same=logic_or_cases(classification,matchedNo,endpoint),member=logic_rewrite_reverse(same,set_singleton_membership(z,r));
  Theorem result=walk_finish("grid-edges-excluded-endpoint",set_subset_intro(intersection,single,logic_curry(member)));
  grid_geometry_end(folds,coordinates,axis,grid);return result;
}

static Theorem simple_grid_earlier_edge(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edges-excluded-endpoint"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[3];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol simple=require_vertex_simple_walk(topology_state),edges=require_walk_edges(topology_state),edge=require_grid_edge(topology_state),ops[]={simple,edges,edge};for(unsigned k=0;k<3;++k){proof_recipes_add_constructor(ops[k]);if(k==1)fol_fold_binder_begin(extra+k,ops[k],2);else fol_fold_begin(extra+k,ops[k]);}
  Symbol w=unary(boolean.P0,X),grid=unary(boolean.P1,X),n=topology_walk_count(w),f=(w),i=unary(boolean.P0,Y),j=unary(boolean.P1,Y),next=require_natural_successor(topology_state),ni=unary(next,i),nj=unary(next,j),apply=require_graph_apply(topology_state),indices[]={i,ni,j,nj},values[4];for(unsigned k=0;k<4;++k)values[k]=term(apply,f,indices[k]);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("simple-grid-earlier-edge")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),simp=logic_and_left(given),tail=logic_and_right(given),edgeFacts=logic_and_left(tail),bounds=logic_and_right(tail),ij=topology_matched(logic_and_left(bounds),set_in(i,j)),jn=topology_matched(logic_and_right(bounds),set_in(j,n)),parts=logic_rewrite(topology_matched(simp,unary(simple,w)),topology_opened(simple,w,w)),all=logic_and_right(parts);
  Symbol valid=require_rectilinear_walk(topology_state);Theorem detail=fol_rewrite(topology_matched(logic_and_left(parts),unary(valid,w)),topology_walk_structure(w)),nn=topology_matched(logic_and_left(detail),unary(require_natural(topology_state),n)),naturalJ=topology_walk_set_apply("nat-member",n,j,bool_implications_conjoin(nn,jn));
  Theorem in=set_theory_transitive_member(n,j,i,walk_natural_transitive(n,nn),jn,ij),lastBound=topology_walk_next_member(n,j,nn,jn);lastBound=logic_eq_rewrite(lastBound,topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,nn),nj,true));
  Theorem earlier[2];earlier[0]=topology_walk_successor_member(j,i,naturalJ,logic_or_intro(ij,eq_value(i,j),false));earlier[1]=topology_walk_next_member(j,i,naturalJ,ij);
  Theorem excluded[2];for(unsigned k=0;k<2;++k){Theorem law=fol_all_eliminate(all,term(boolean.Pair,indices[k],nj));excluded[k]=logic_apply(law,topology_matched(bool_implications_conjoin(lastBound,earlier[k]),topology_application(get_thm(law)->y,boolean.Impl).x));}
  Symbol predicate=term(edge,context.Bvar0,ctx_lift(grid));Theorem allEdges=logic_rewrite(topology_matched(edgeFacts,term(edges,w,predicate)),topology_opened(edges,w,predicate)),edgesAt[2];
  for(unsigned k=0;k<2;++k){Theorem law=fol_all_eliminate(allEdges,k?j:i);edgesAt[k]=logic_apply(law,topology_matched(k?jn:in,topology_application(get_thm(law)->y,boolean.Impl).x));}
  Symbol es=term(boolean.Pair,term(boolean.Pair,values[0],values[1]),term(boolean.Pair,values[2],values[3]));Theorem result=topology_implication("grid-edges-excluded-endpoint",es,grid,bool_implications_conjoin(bool_implications_conjoin(edgesAt[0],edgesAt[1]),bool_implications_conjoin(excluded[0],excluded[1])));result=walk_finish("simple-grid-earlier-edge",result);
  for(int k=2;k>=0;--k)fol_fold_end(extra+k);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

/* The checked prefix formula exposes only the indexed values needed here.
 * The original full walk supplies vertex injectivity and edge validity. */
static Theorem simple_grid_prefix_intersection(void) {
  const char *deps[]={"simple-grid-earlier-edge","grid-edge-endpoints"};for(unsigned k=0;k<2;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));require_set_theory_theorem(topology_state,set_theory_challenge("ordinal-zero-order"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[3];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol simple=require_vertex_simple_walk(topology_state),edges=require_walk_edges(topology_state),edge=require_grid_edge(topology_state),ops[]={simple,edges,edge};for(unsigned k=0;k<3;++k){proof_recipes_add_constructor(ops[k]);if(k==1)fol_fold_binder_begin(extra+k,ops[k],2);else fol_fold_begin(extra+k,ops[k]);}
  Symbol w=unary(boolean.P0,X),grid=unary(boolean.P1,X),n=topology_walk_count(w),f=(w),j=Y,next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),trace=require_axis_trace(topology_state),walkTrace=require_walk_trace(topology_state),prefixWalk=topology_walk_prefix(j,f),prefix=unary(walkTrace,prefixWalk),last=term(trace,term(apply,f,j),term(apply,f,unary(next,j))),target=set_singleton(term(apply,f,j)),intersection=set_intersect2(prefix,last),challenge=definition_require(topology_state,&jordan_challenge("simple-grid-prefix-intersection")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),simp=logic_and_left(given),tail=logic_and_right(given),edgeFacts=logic_and_left(tail),jn=topology_matched(logic_and_right(tail),set_in(j,n)),parts=logic_rewrite(topology_matched(simp,unary(simple,w)),topology_opened(simple,w,w));Symbol valid=require_rectilinear_walk(topology_state);Theorem detail=fol_rewrite(topology_matched(logic_and_left(parts),unary(valid,w)),topology_walk_structure(w)),nn=topology_matched(logic_and_left(detail),unary(require_natural(topology_state),n)),nj=topology_walk_set_apply("nat-member",n,j,bool_implications_conjoin(nn,jn));
  Theorem def=topology_prefix_trace_open(j,f);ThmBody sum=topology_application(get_thm(def)->f,sets.Union2),indexed=topology_application(sum.y,sets.Iunion);Symbol z=set_subset_witness(intersection,target),h=term(boolean.And,g,set_in(z,intersection));
  Theorem both=logic_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(z,prefix,last)),pm=logic_rewrite(logic_and_left(both),proof_congruence(sets.In,proof_refl(z),def)),cases=logic_rewrite(pm,set_union2_membership(z,sum.x,sum.y));Symbol left=term(boolean.And,h,set_in(z,sum.x)),right=term(boolean.And,h,set_in(z,sum.y)),zero=boolean.False,first=term(apply,f,zero),startValue=first;
  Theorem same=logic_rewrite(logic_and_right(logic_assume(left)),set_singleton_membership(z,startValue));
  Symbol c=eq_value(j,zero),zeroGuard=term(boolean.And,left,c),positiveGuard=term(boolean.And,left,unary(boolean.Not,c));Theorem alternatives=logic_from_truth(left,proof_symm(bool_or_complement(c)));
  Theorem firstEqualsJoin=topology_guarded_argument(apply,logic_eq_symmetry(logic_and_right(logic_assume(zeroGuard))),f,true),zeroSame=topology_equal_chain(logic_weaken(zeroGuard,same),firstEqualsJoin),baseZero=logic_rewrite_reverse(zeroSame,set_singleton_membership(z,term(apply,f,j)));
  Theorem natural=logic_weaken(positiveGuard,nj),ordinal=logic_and_left(logic_rewrite(natural,topology_opened(require_natural(topology_state),j,j))),order=logic_eq_symmetry(topology_walk_set_apply("ordinal-zero-order",j,j,ordinal));
  Theorem zeroJ=logic_eq_rewrite(topology_matched(logic_and_right(logic_assume(positiveGuard)),topology_application(get_thm(order)->y,equality_axioms.Eq).x),order),zeroN=set_theory_transitive_member(n,j,zero,walk_natural_transitive(n,logic_weaken(positiveGuard,nn)),logic_weaken(positiveGuard,jn),zeroJ);
  Symbol predicate=term(edge,context.Bvar0,ctx_lift(grid));Theorem allEdges=logic_rewrite(topology_matched(logic_weaken(positiveGuard,edgeFacts),term(edges,w,predicate)),topology_opened(edges,w,predicate)),edgeLaw=fol_all_eliminate(allEdges,zero),firstEdge=logic_apply(edgeLaw,topology_matched(zeroN,topology_application(get_thm(edgeLaw)->y,boolean.Impl).x));
  Symbol firstPair=term(boolean.Pair,first,term(apply,f,unary(next,zero))),firstTrace=term(trace,first,term(apply,f,unary(next,zero)));Theorem origin=logic_and_left(topology_implication("grid-edge-endpoints",firstPair,grid,firstEdge));
  Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(positiveGuard,same)),firstTrace,false);origin=logic_eq_rewrite(topology_matched(origin,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem intersectionMember=logic_rewrite_reverse(bool_implications_conjoin(origin,logic_weaken(positiveGuard,logic_and_right(both))),set_intersection_membership(z,firstTrace,last));
  Theorem included=topology_implication("simple-grid-earlier-edge",X,term(boolean.Pair,zero,j),bool_implications_conjoin(logic_weaken(positiveGuard,simp),bool_implications_conjoin(logic_weaken(positiveGuard,edgeFacts),bool_implications_conjoin(zeroJ,logic_weaken(positiveGuard,jn)))));
  Theorem basePositive=topology_subset_member(z,set_intersect2(firstTrace,last),target,included,intersectionMember),base=logic_or_cases(alternatives,baseZero,basePositive);
  Theorem originEx=logic_rewrite(logic_and_right(logic_assume(right)),set_iunion_membership(z,indexed.x,indexed.y));Symbol k=fol_witness(get_thm(originEx)->y,true);Theorem at=fol_exists_eliminate(originEx),bound=logic_and_left(at);
  Theorem fixed=topology_walk_fixed_natural(j,logic_weaken(right,nj));bound=logic_eq_rewrite(topology_matched(bound,set_in(k,unary(require_to_nat(topology_state),j))),topology_guarded_argument(sets.In,fixed,k,true));
  Symbol edgeTrace=term(trace,term(apply,f,k),term(apply,f,unary(next,k)));Theorem member=topology_matched(logic_and_right(at),set_in(z,edgeTrace));
  intersectionMember=logic_rewrite_reverse(bool_implications_conjoin(member,logic_weaken(right,logic_and_right(both))),set_intersection_membership(z,edgeTrace,last));
  included=topology_implication("simple-grid-earlier-edge",X,term(boolean.Pair,k,j),bool_implications_conjoin(logic_weaken(right,simp),bool_implications_conjoin(logic_weaken(right,edgeFacts),bool_implications_conjoin(bound,logic_weaken(right,jn)))));
  Theorem step=topology_subset_member(z,set_intersect2(edgeTrace,last),target,included,intersectionMember),result=set_subset_intro(intersection,target,logic_curry(logic_or_cases(cases,base,step)));result=walk_finish("simple-grid-prefix-intersection",result);
  for(int k2=2;k2>=0;--k2)fol_fold_end(extra+k2);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

/* Prefixes tabulate an arbitrary source function at natural indices.
 * Their trace formula needs no validity assumption on the source object. */
static Symbol prefix_edge_body(Symbol graph) {
  Symbol apply=require_graph_apply(topology_state),axis=require_axis_trace(topology_state),next=require_natural_successor(topology_state);
  return term(axis,term(apply,ctx_lift(graph),context.Bvar0),term(apply,ctx_lift(graph),unary(next,context.Bvar0)));
}
Symbol topology_walk_prefix(Symbol n,Symbol graph) {
  return term(require_slice_walk(topology_state),graph,term(boolean.Pair,boolean.False,n));
}
/* Derive the prefix formula once from interval restriction. All consumers
 * operate on an actual list; the source function need not have that domain. */
static Theorem prefix_trace_derive(Symbol n,Symbol graph,Symbol unused) {
  (void)unused;
  require_topology_theorem(topology_state,jordan_challenge("slice-walk-trace-formula"));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("to-nat-idempotent"));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("to-nat-closed"));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("int-add-zero-left"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],slice;
  slice_walk_scopes(folds,coordinates,axis,walk,more,&slice);
  Symbol to=require_to_nat(topology_state),m=unary(to,n),sliceOp=require_slice_walk(topology_state),next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),add=require_integer_add(topology_state),axisOp=require_axis_trace(topology_state),trace=require_walk_trace(topology_state);
  Symbol bounds=term(boolean.Pair,boolean.False,m),body=prefix_edge_body(graph);
  Theorem nm=logic_from_truth(boolean.True,walk_arithmetic_truth("to-nat-closed",n,n)),nz=logic_from_truth(boolean.True,topology_walk_set_truth("nat-zero",X,Y));
  Theorem rule=topology_implication("slice-walk-trace-formula",graph,bounds,bool_implications_conjoin(nz,nm));
  Theorem result=topology_exact_truth(logic_close(rule));
  ThmBody sum=topology_application(get_thm(result)->f,sets.Union2),iu=topology_application(sum.y,sets.Iunion);
  Theorem congruence=set_iunion_congruence(m,iu.y,body);Symbol all=get_thm(congruence)->x,k=fol_witness(all,false),h=term(boolean.And,boolean.True,set_in(k,m));
  Theorem nk=topology_walk_set_apply("nat-member",m,k,bool_implications_conjoin(logic_weaken(h,nm),logic_and_right(logic_assume(h))));
  Theorem index=logic_from_truth(h,walk_arithmetic_truth("int-add-zero-left",k,k));
  index=topology_equal_chain(index,walk_integer_fixed(k,nk));
  Theorem first=topology_guarded_argument(apply,index,graph,true);
  Theorem last=topology_guarded_argument(apply,topology_guarded_argument(next,index,Y,false),graph,true);
  Symbol shifted=term(add,boolean.False,k);
  Theorem edge=topology_equal_chain(topology_guarded_argument(axisOp,first,term(apply,graph,unary(next,shifted)),false),topology_guarded_argument(axisOp,last,term(apply,graph,k),true));
  Theorem every=fol_all_intro(all,logic_curry(edge));
  Theorem same=topology_exact_truth(logic_close(bool_implication_transitive(every,congruence)));
  result=topology_chain(result,proof_congruence(sets.Union2,proof_refl(sum.x),same));
  /* Normalize the count argument of the slice by its actual definition. */
  Theorem raw=topology_opened(sliceOp,graph,term(boolean.Pair,boolean.False,n)),normal=topology_opened(sliceOp,graph,bounds);
  ThmBody normalizedGraph=topology_application(get_thm(normal)->f,require_function_graph(topology_state));
  Theorem id=topology_exact_truth(walk_arithmetic_truth("to-nat-idempotent",n,n));
  Theorem domain=proof_diagonal_congruence(next,id);
  Theorem conversion=topology_chain(normal,proof_congruence(require_function_graph(topology_state),domain,proof_refl(normalizedGraph.y)));
  FolFold unfold;fol_unfold_begin(&unfold,sliceOp);
  conversion=topology_chain(conversion,proof_symm(raw));fol_fold_end(&unfold);
  result=topology_chain(proof_diagonal_congruence(trace,proof_symm(conversion)),result);
  slice_walk_end_scopes(folds,coordinates,axis,walk,more,&slice);return result;
}
Theorem topology_prefix_trace_open(Symbol n,Symbol graph) {
  static const ProofRecipe recipe={.library=true,.name="vertex list prefix trace.v2",.arity=2,.equation=true,.derive=prefix_trace_derive};
  return proof_recipe_apply(&recipe,n,graph,Y);
}
static Theorem prefix_trace_zero(void) {
  (void)set_iunion_empty(X);
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Theorem result=topology_prefix_trace_open(boolean.False,X);ThmBody sum=topology_application(get_thm(result)->f,sets.Union2),indexed=topology_application(sum.y,sets.Iunion);
  Theorem empty=proof_congruence(sets.Iunion,walk_nat_zero_normalized(),proof_refl(indexed.y));empty=topology_chain(empty,set_iunion_empty(indexed.y));
  result=topology_chain(result,proof_congruence(sets.Union2,proof_refl(sum.x),empty));result=topology_chain(result,set_union_empty_right(sum.x));
  result=walk_finish("prefix-trace-zero",proof_equation(eq_introduce(result)));
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
static Theorem prefix_trace_successor(void) {
  /* Register unary interfaces before constructing normalized successor nodes. */
  fol_prove_unary(require_to_nat(topology_state));
  fol_prove_unary(require_successor(topology_state));
  fol_prove_unary(require_natural_successor(topology_state));
  (void)topology_prefix_trace_open(X,Y);
  (void)set_iunion_insert(X,Y,X);
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol next=require_natural_successor(topology_state),n=X,graph=Y,m=unary(next,n),normalized=unary(require_to_nat(topology_state),n),g=unary(require_natural(topology_state),n),apply=require_graph_apply(topology_state),axisTrace=require_axis_trace(topology_state);
  Theorem natural=logic_assume(g),nextFixed=topology_exact_truth(logic_close(topology_walk_fixed_natural(m,logic_from_truth(boolean.True,topology_walk_natural_next(n))))),old=topology_prefix_trace_open(n,graph),result=topology_prefix_trace_open(m,graph);
  ThmBody sum=topology_application(get_thm(old)->f,sets.Union2),indexed=topology_application(sum.y,sets.Iunion);
  Theorem successor=topology_chain(topology_chain(nextFixed,topology_opened(next,n,n)),topology_opened(require_successor(topology_state),normalized,normalized));
  Theorem enlarged=proof_congruence(sets.Iunion,successor,proof_refl(indexed.y));enlarged=topology_chain(enlarged,set_iunion_insert(normalized,indexed.y,normalized));
  Theorem evaluated=fol_value(normalized,indexed.y);enlarged=topology_chain(enlarged,proof_congruence(sets.Union2,proof_refl(sum.y),evaluated));Symbol finalEdge=get_thm(evaluated)->f;
  result=topology_chain(result,proof_congruence(sets.Union2,proof_refl(sum.x),enlarged));result=topology_chain(result,proof_symm(set_lattice_associative(true,sum.x,sum.y,finalEdge)));result=topology_chain(result,proof_congruence(sets.Union2,proof_symm(old),proof_refl(finalEdge)));
  Theorem fixed=topology_walk_fixed_natural(n,natural),first=topology_guarded_argument(apply,fixed,graph,true),last=topology_guarded_argument(apply,fol_object_congruence(fixed,unary(next,context.Bvar0)),graph,true);
  Theorem edge=topology_equal_chain(topology_guarded_argument(axisTrace,first,term(apply,graph,unary(next,normalized)),false),topology_guarded_argument(axisTrace,last,term(apply,graph,n),true));
  Theorem answer=topology_equal_chain(topology_exact_under(g,result),topology_guarded_argument(sets.Union2,edge,get_thm(old)->out,true));answer=walk_finish("prefix-trace-successor",answer);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return answer;
}

/* walkStart has exactly the body graphApply(X,0); while comparing arc
 * endpoints, expose that alias and the prefix constructor on both sides. */
static Theorem prefix_arc_fold(Theorem facts,Theorem definition) {
  FolFold endpointView,sliceView;
  fol_unfold_begin(&endpointView,require_walk_start(topology_state));
  fol_unfold_begin(&sliceView,require_slice_walk(topology_state));
  Theorem result=logic_rewrite_reverse(topology_matched(facts,get_thm(definition)->f),definition);
  fol_fold_end(&sliceView);fol_fold_end(&endpointView);
  return result;
}
static Theorem grid_edge_prefix_arc(void) {
  const char *deps[]={"grid-edge-arc","grid-edge-endpoints","prefix-trace-zero","prefix-trace-successor"};for(unsigned k=0;k<4;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[3];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol walkArc=require_walk_arc(topology_state),arc=require_plane_arc(topology_state),image=require_curve_image(topology_state),ops[]={walkArc,arc,image};for(unsigned k=0;k<3;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(extra+k,ops[k]);}
  Symbol zero=boolean.False,one=boolean.True,apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state),trace=require_walk_trace(topology_state),axisTrace=require_axis_trace(topology_state),p=term(apply,X,zero),q=term(apply,X,one),pair=term(boolean.Pair,p,q),curve=term(require_axis_curve(topology_state),p,q),w=topology_walk_prefix(one,X),edge=term(axisTrace,p,q),g=term(require_grid_edge(topology_state),pair,Y);
  Theorem given=logic_assume(g),core=topology_implication("grid-edge-arc",pair,Y,given),rest=logic_and_right(core),ends=logic_and_left(rest),im=logic_and_right(rest);
  Theorem nextZero=topology_chain(topology_chain(topology_opened(next,zero,zero),proof_diagonal_congruence(require_successor(topology_state),walk_nat_zero_normalized())),arithmetic_successor_zero(topology_state));
  Theorem successor=topology_implication("prefix-trace-successor",zero,X,logic_from_truth(g,topology_walk_set_truth("nat-zero",X,X)));
  Theorem normalizeEdge=proof_congruence(axisTrace,proof_refl(p),proof_congruence(apply,proof_refl(X),nextZero));
  successor=topology_equal_chain(successor,topology_exact_under(g,proof_congruence(sets.Union2,topology_exact_truth(topology_truth("prefix-trace-zero",X,X)),normalizeEdge)));
  Theorem left=proof_diagonal_congruence(trace,proof_congruence(require_slice_walk(topology_state),proof_refl(X),proof_congruence(boolean.Pair,proof_refl(zero),nextZero)));successor=topology_equal_chain(topology_exact_under(g,proof_symm(left)),successor);
  Theorem firstIn=logic_and_left(topology_implication("grid-edge-endpoints",pair,Y,given)),single=singleton_subset_from_member(p,edge,firstIn),absorbed=bool_implication_transitive(single,set_lattice_selected(true,set_singleton(p),edge));
  successor=topology_equal_chain(successor,absorbed);im=topology_equal_chain(im,logic_eq_symmetry(successor));
  Theorem start=topology_prefix_start(one,X);
  Theorem end=topology_exact_truth(logic_close(topology_prefix_end(one,X,logic_from_truth(boolean.True,walk_natural_one()))));
  Theorem first=topology_equal_chain(logic_and_left(ends),topology_exact_under(g,proof_symm(start))),last=topology_equal_chain(logic_and_right(ends),topology_exact_under(g,proof_symm(end)));
  Theorem result=bool_implications_conjoin(logic_and_left(core),bool_implications_conjoin(bool_implications_conjoin(first,last),im)),def=topology_opened(walkArc,curve,w);result=prefix_arc_fold(result,def);result=walk_finish("grid-edge-prefix-arc",result);
  for(int k=2;k>=0;--k)fol_fold_end(extra+k);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

Theorem topology_prefix_start(Symbol n,Symbol graph) {
  Theorem ends=topology_truth("slice-walk-endpoints",graph,term(boolean.Pair,boolean.False,n));
  Theorem start=topology_exact_truth(logic_close(logic_and_left(logic_from_truth(boolean.True,ends))));
  return topology_chain(start,proof_congruence(require_graph_apply(topology_state),proof_refl(graph),walk_nat_zero_normalized()));
}
Theorem topology_prefix_end(Symbol n,Symbol graph,Theorem natural) {
  Symbol g=get_thm(natural)->x,add=require_integer_add(topology_state),apply=require_graph_apply(topology_state);
  Theorem ends=logic_from_truth(g,topology_truth("slice-walk-endpoints",graph,term(boolean.Pair,boolean.False,n)));
  Theorem index=topology_exact_under(g,proof_congruence(add,walk_nat_zero_normalized(),proof_refl(unary(require_to_nat(topology_state),n))));
  index=topology_equal_chain(index,topology_guarded_argument(add,topology_walk_fixed_natural(n,natural),boolean.False,true));
  index=topology_equal_chain(index,logic_from_truth(g,walk_arithmetic_truth("int-add-zero-left",n,n)));
  index=topology_equal_chain(index,walk_integer_fixed(n,natural));
  return topology_equal_chain(logic_and_right(ends),topology_guarded_argument(apply,index,graph,true));
}
static Theorem simple_grid_prefix_arc_step(void) {
  const char *deps[]={"grid-edge-arc","simple-grid-prefix-intersection","prefix-trace-successor","arc-concat","concat-image","concat-endpoints"};for(unsigned k=0;k<6;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  path_context_prepare();
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[6];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol simple=require_vertex_simple_walk(topology_state),edges=require_walk_edges(topology_state),gridEdge=require_grid_edge(topology_state),walkArc=require_walk_arc(topology_state),arc=require_plane_arc(topology_state),image=require_curve_image(topology_state),ops[]={simple,edges,gridEdge,walkArc,arc,image};for(unsigned k=0;k<6;++k){proof_recipes_add_constructor(ops[k]);if(k==1)fol_fold_binder_begin(extra+k,ops[k],2);else fol_fold_begin(extra+k,ops[k]);}
  Symbol w=unary(boolean.P0,X),grid=unary(boolean.P1,X),n=topology_walk_count(w),graph=(w),j=unary(boolean.P0,Y),curve=unary(boolean.P1,Y),next=require_natural_successor(topology_state),nj=unary(next,j),apply=require_graph_apply(topology_state),trace=require_walk_trace(topology_state),axisTrace=require_axis_trace(topology_state),p=term(apply,graph,j),q=term(apply,graph,nj),last=term(require_axis_curve(topology_state),p,q),pair=term(boolean.Pair,p,q),oldWalk=topology_walk_prefix(j,graph),newWalk=topology_walk_prefix(nj,graph),oldTrace=unary(trace,oldWalk),edgeTrace=term(axisTrace,p,q),edgeImage=unary(image,last),joined=term(require_concat_curve(topology_state),curve,last),endValue=term(apply,curve,boolean.True),challenge=definition_require(topology_state,&jordan_challenge("simple-grid-prefix-arc-step")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),simp=logic_and_left(given),tail=logic_and_right(given),edgeFacts=logic_and_left(tail),moreFacts=logic_and_right(tail),jn=topology_matched(logic_and_left(moreFacts),set_in(j,n)),oldParts=logic_rewrite(topology_matched(logic_and_right(moreFacts),term(walkArc,curve,oldWalk)),topology_opened(walkArc,curve,oldWalk)),oldRest=logic_and_right(oldParts),oldEnds=logic_and_left(oldRest),oldIm=logic_and_right(oldRest);
  Theorem simpleParts=logic_rewrite(topology_matched(simp,unary(simple,w)),topology_opened(simple,w,w));Symbol valid=require_rectilinear_walk(topology_state);Theorem details=fol_rewrite(topology_matched(logic_and_left(simpleParts),unary(valid,w)),topology_walk_structure(w)),nn=topology_matched(logic_and_left(details),unary(require_natural(topology_state),n)),naturalJ=topology_walk_set_apply("nat-member",n,j,bool_implications_conjoin(nn,jn)),naturalNext=logic_from_truth(g,topology_walk_natural_next(j));
  Symbol predicate=term(gridEdge,context.Bvar0,ctx_lift(grid));Theorem allEdges=logic_rewrite(topology_matched(edgeFacts,term(edges,w,predicate)),topology_opened(edges,w,predicate)),law=fol_all_eliminate(allEdges,j),edge=logic_apply(law,topology_matched(jn,topology_application(get_thm(law)->y,boolean.Impl).x)),edgeParts=topology_implication("grid-edge-arc",pair,grid,edge),edgeRest=logic_and_right(edgeParts),edgeEnds=logic_and_left(edgeRest),edgeIm=logic_and_right(edgeRest);
  Theorem end=topology_equal_chain(logic_and_right(oldEnds),topology_prefix_end(j,graph,naturalJ)),join=topology_equal_chain(end,logic_eq_symmetry(logic_and_left(edgeEnds)));
  Theorem bound=topology_implication("simple-grid-prefix-intersection",X,j,bool_implications_conjoin(simp,bool_implications_conjoin(edgeFacts,jn)));
  Theorem intersection=topology_equal_chain(topology_guarded_argument(require_intersection(topology_state),oldIm,edgeImage,false),topology_guarded_argument(require_intersection(topology_state),edgeIm,oldTrace,true)),single=fol_object_congruence(end,unary(sets.Singleton,context.Bvar0));
  Theorem transport=topology_equal_chain(topology_guarded_argument(sets.Subset,intersection,set_singleton(endValue),false),topology_guarded_argument(sets.Subset,single,set_intersect2(oldTrace,edgeTrace),true));transport=logic_eq_symmetry(transport);bound=logic_eq_rewrite(topology_matched(bound,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem isArc=topology_implication("arc-concat",curve,last,bool_implications_conjoin(bool_implications_conjoin(logic_and_left(oldParts),logic_and_left(edgeParts)),bool_implications_conjoin(join,bound)));
  Theorem ends=logic_from_truth(g,topology_truth("concat-endpoints",curve,last)),first=topology_equal_chain(logic_and_left(ends),logic_and_left(oldEnds));first=topology_equal_chain(first,topology_exact_under(g,topology_chain(topology_prefix_start(j,graph),proof_symm(topology_prefix_start(nj,graph)))));
  Theorem final=topology_equal_chain(topology_equal_chain(logic_and_right(ends),logic_and_right(edgeEnds)),logic_eq_symmetry(topology_prefix_end(nj,graph,naturalNext)));
  Theorem im=topology_implication("concat-image",curve,last,join),images=topology_equal_chain(topology_guarded_argument(sets.Union2,oldIm,edgeImage,false),topology_guarded_argument(sets.Union2,edgeIm,oldTrace,true));im=topology_equal_chain(im,images);im=topology_equal_chain(im,logic_eq_symmetry(topology_implication("prefix-trace-successor",j,graph,naturalJ)));
  Theorem result=bool_implications_conjoin(isArc,bool_implications_conjoin(bool_implications_conjoin(first,final),im)),def=topology_opened(walkArc,joined,newWalk);result=prefix_arc_fold(result,def);result=walk_finish("simple-grid-prefix-arc-step",result);
  for(int k=5;k>=0;--k)fol_fold_end(extra+k);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

static Symbol prefix_arc_at(Symbol index,Symbol walk) {
  Symbol graph=walk,bound=unary(require_successor(topology_state),topology_walk_count(walk));
  Symbol exists=quant_exists(term(require_walk_arc(topology_state),context.Bvar0,ctx_lift(topology_walk_prefix(index,graph))));
  return term(boolean.Impl,term(boolean.And,set_in(index,bound),unary(boolean.Not,eq_value(index,boolean.False))),exists);
}
/* A full-length prefix and its source have the same observations. The
 * source need not equal the tabulated list as an arbitrary set object. */
static Theorem full_prefix_observation(Symbol op,Symbol walk) {
  Symbol n=topology_walk_count(walk),apply=require_graph_apply(topology_state);
  if(op==require_walk_start(topology_state))
    return topology_chain(topology_prefix_start(n,walk),proof_symm(topology_opened(op,walk,walk)));
  if(op==require_walk_end(topology_state)) {
    Theorem nn=logic_from_truth(boolean.True,topology_walk_count_natural(walk));
    Theorem prefix=topology_prefix_end(n,walk,nn);
    Theorem full=topology_equal_chain(topology_exact_under(boolean.True,topology_opened(op,walk,walk)),topology_guarded_argument(apply,topology_walk_fixed_natural(n,nn),walk,true));
    return topology_exact_truth(logic_close(topology_equal_chain(prefix,logic_eq_symmetry(full))));
  }
  Theorem prefix=topology_prefix_trace_open(n,walk),full=topology_opened(op,walk,walk);
  ThmBody sum=topology_application(get_thm(full)->f,sets.Union2);
  Theorem start=topology_opened(require_walk_start(topology_state),walk,walk);
  full=topology_chain(full,proof_congruence(sets.Union2,proof_diagonal_congruence(sets.Singleton,start),proof_refl(sum.y)));
  return topology_chain(prefix,proof_symm(full));
}
static Theorem prefix_index_transport(Symbol graph,Theorem index) {
  Theorem bounds=topology_guarded_argument(boolean.Pair,index,boolean.False,true);
  return topology_guarded_argument(require_slice_walk(topology_state),bounds,graph,true);
}
static Theorem simple_grid_walk_arc(void) {
  const char *deps[]={"grid-edge-prefix-arc","simple-grid-prefix-arc-step"};for(unsigned k=0;k<2;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  const char *setDeps[]={"nat-weak-induction","successor-membership","ordinal-successor-comparison"};for(unsigned k=0;k<3;++k)require_set_theory_theorem(topology_state,set_theory_challenge(setDeps[k]));
  path_context_prepare();
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[6];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol simple=require_vertex_simple_walk(topology_state),edges=require_walk_edges(topology_state),edge=require_grid_edge(topology_state),walkArc=require_walk_arc(topology_state),end=require_walk_end(topology_state),ops[]={simple,edges,edge,walkArc,end,require_slice_walk(topology_state)};for(unsigned k=0;k<6;++k){proof_recipes_add_constructor(ops[k]);if(k==1)fol_fold_binder_begin(extra+k,ops[k],2);else fol_fold_begin(extra+k,ops[k]);}
  Symbol challenge=definition_require(topology_state,&jordan_challenge("simple-grid-walk-arc")->recipe);ThmBody target=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol outer=target.x,n=topology_walk_count(X),graph=(X),nat=require_natural(topology_state),succ=require_successor(topology_state),next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),zero=boolean.False,one=boolean.True;
  Theorem given=logic_assume(outer),simp=logic_and_left(given),tail=logic_and_right(given),edgeFacts=logic_and_left(tail),nonzero=logic_and_right(tail),simpleParts=logic_rewrite(topology_matched(simp,unary(simple,X)),topology_opened(simple,X,X));Symbol valid=require_rectilinear_walk(topology_state);Theorem detail=fol_rewrite(topology_matched(logic_and_left(simpleParts),unary(valid,X)),topology_walk_structure(X)),natn=topology_matched(logic_and_left(detail),unary(nat,n));
  Symbol predicate=prefix_arc_at(context.Bvar0,ctx_lift(X));Theorem inductionLaw=topology_walk_set_truth("nat-weak-induction",predicate,predicate);ThmBody statement=topology_application(get_thm(inductionLaw)->f,boolean.Impl),premise=topology_application(statement.x,boolean.And),baseShape=topology_application(prefix_arc_at(zero,X),boolean.Impl);
  Symbol baseGuard=term(boolean.And,outer,baseShape.x);Theorem denied=logic_and_right(logic_and_right(logic_assume(baseGuard))),reflexive=logic_from_truth(baseGuard,proof_equation(eq_reflexive(zero))),base=logic_curry(logic_contradiction(reflexive,topology_matched(denied,unary(boolean.Not,eq_value(zero,zero))),baseShape.y));
  Theorem evaluated=topology_chain(ite_round_definition(ctx_let(zero,predicate)),fol_evaluate(zero,predicate));base=logic_rewrite_reverse(topology_matched(base,get_thm(evaluated)->f),evaluated);
  Symbol stepAll=premise.y,j=fol_witness(stepAll,false),sj=unary(succ,j),sn=unary(succ,n),nj=unary(next,j);ThmBody step=topology_application(get_thm(fol_evaluate(j,fol_body(stepAll,false)))->f,boolean.Impl),stepBody=topology_application(step.y,boolean.Impl),newShape=topology_application(stepBody.y,boolean.Impl);
  Symbol naturalGuard=term(boolean.And,outer,step.x),ihGuard=term(boolean.And,naturalGuard,stepBody.x),g=term(boolean.And,ihGuard,newShape.x);
  Theorem natj=topology_matched(logic_extract(g,step.x),unary(nat,j)),ordj=logic_and_left(logic_rewrite(natj,topology_opened(nat,j,j))),ordn=logic_and_left(logic_rewrite(logic_weaken(g,natn),topology_opened(nat,n,n))),comparison=topology_walk_set_apply("ordinal-successor-comparison",j,n,bool_implications_conjoin(ordj,ordn));
  Theorem nextBound=topology_matched(logic_and_left(logic_and_right(logic_assume(g))),set_in(sj,sn)),jm=logic_eq_rewrite(nextBound,comparison),oldBound=logic_rewrite_reverse(logic_or_intro(jm,eq_value(j,n),false),topology_exact_truth(topology_walk_set_truth("successor-membership",n,j)));
  Symbol c=eq_value(j,zero),zg=term(boolean.And,g,c),pg=term(boolean.And,g,unary(boolean.Not,c));Theorem alternatives=logic_from_truth(g,proof_symm(bool_or_complement(c))),branches[2];
  Theorem zeroIn=logic_eq_rewrite(logic_weaken(zg,jm),topology_guarded_argument(sets.In,logic_and_right(logic_assume(zg)),n,false));
  Symbol edgePredicate=term(edge,context.Bvar0,ctx_lift(Y));Theorem allEdges=logic_rewrite(topology_matched(logic_weaken(zg,edgeFacts),term(edges,X,edgePredicate)),topology_opened(edges,X,edgePredicate)),edgeLaw=fol_all_eliminate(allEdges,zero),firstEdge=logic_apply(edgeLaw,topology_matched(zeroIn,topology_application(get_thm(edgeLaw)->y,boolean.Impl).x));
  Symbol p=term(apply,graph,zero),q=term(apply,graph,one),firstCurve=term(require_axis_curve(topology_state),p,q);Theorem nextZero=topology_chain(topology_chain(topology_opened(next,zero,zero),proof_diagonal_congruence(succ,walk_nat_zero_normalized())),arithmetic_successor_zero(topology_state));
  Symbol originalPair=term(boolean.Pair,p,term(apply,graph,unary(next,zero)));Theorem pairEq=proof_congruence(boolean.Pair,proof_refl(p),proof_congruence(apply,proof_refl(graph),nextZero));firstEdge=logic_rewrite(topology_matched(firstEdge,term(edge,originalPair,Y)),proof_congruence(edge,pairEq,proof_refl(Y)));
  Theorem initial=topology_implication("grid-edge-prefix-arc",graph,Y,firstEdge),indexOne=fol_object_congruence(logic_and_right(logic_assume(zg)),unary(succ,context.Bvar0));indexOne=topology_equal_chain(indexOne,topology_exact_under(zg,arithmetic_successor_zero(topology_state)));
  Theorem prefixEq=prefix_index_transport(graph,logic_eq_symmetry(indexOne)),transport=topology_guarded_argument(walkArc,prefixEq,firstCurve,true);initial=logic_eq_rewrite(topology_matched(initial,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);branches[0]=fol_exists_intro(newShape.y,firstCurve,initial);
  Theorem ih=logic_weaken(pg,logic_and_right(logic_assume(ihGuard))),oldCondition=bool_implications_conjoin(logic_weaken(pg,oldBound),logic_and_right(logic_assume(pg)));Theorem previousExists=logic_apply(ih,topology_matched(oldCondition,topology_application(get_thm(ih)->y,boolean.Impl).x));Symbol previous=fol_witness(get_thm(previousExists)->y,true);Theorem previousArc=fol_exists_eliminate(previousExists);
  Theorem extended=topology_implication("simple-grid-prefix-arc-step",term(boolean.Pair,X,Y),term(boolean.Pair,j,previous),bool_implications_conjoin(logic_weaken(pg,simp),bool_implications_conjoin(logic_weaken(pg,edgeFacts),bool_implications_conjoin(logic_weaken(pg,jm),previousArc))));
  Symbol finalEdge=term(require_axis_curve(topology_state),term(apply,graph,j),term(apply,graph,nj)),joined=term(require_concat_curve(topology_state),previous,finalEdge);prefixEq=prefix_index_transport(graph,topology_walk_next_as_successor(j,logic_weaken(pg,natj)));transport=topology_guarded_argument(walkArc,prefixEq,joined,true);extended=logic_eq_rewrite(topology_matched(extended,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);branches[1]=fol_exists_intro(newShape.y,joined,extended);
  Theorem atNext=logic_or_cases(alternatives,branches[0],branches[1]),steps=fol_all_intro(stepAll,logic_curry(logic_curry(logic_curry(atNext))));Theorem induction=logic_apply(logic_from_truth(outer,inductionLaw),topology_matched(bool_implications_conjoin(base,steps),statement.x));
  Theorem atLast=logic_apply(fol_all_eliminate(induction,n),natn),self=logic_from_truth(outer,proof_equation(eq_reflexive(n))),lastBound=logic_rewrite_reverse(logic_or_intro(self,set_in(n,n),true),topology_exact_truth(topology_walk_set_truth("successor-membership",n,n)));atLast=logic_apply(atLast,topology_matched(bool_implications_conjoin(lastBound,nonzero),topology_application(get_thm(atLast)->y,boolean.Impl).x));
  Symbol final=fol_witness(get_thm(atLast)->y,true),packed=topology_walk_prefix(n,graph);Theorem finalFacts=fol_exists_eliminate(atLast),parts=logic_rewrite(topology_matched(finalFacts,term(walkArc,final,packed)),topology_opened(walkArc,final,packed)),rest=logic_and_right(parts),ends=logic_and_left(rest);
  Theorem first=topology_equal_chain(logic_and_left(ends),topology_exact_under(outer,full_prefix_observation(require_walk_start(topology_state),X))),last=topology_equal_chain(logic_and_right(ends),topology_exact_under(outer,full_prefix_observation(end,X))),image=topology_equal_chain(logic_and_right(rest),topology_exact_under(outer,full_prefix_observation(require_walk_trace(topology_state),X)));
  Theorem facts=bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(bool_implications_conjoin(first,last),image)),def=topology_opened(walkArc,final,X);facts=prefix_arc_fold(facts,def);Theorem result=walk_finish("simple-grid-walk-arc",fol_exists_intro(target.y,final,facts));
  for(int k=5;k>=0;--k)fol_fold_end(extra+k);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
