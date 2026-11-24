/* The closing edge of a polygon may meet both ends of its open walk. */
static Theorem grid_edges_distinct_intersection(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-intersection"));
  FolFold folds[12],coordinates[8],axis[3],grid[5];grid_geometry_scopes(folds,coordinates,axis,grid);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),p=unary(boolean.P0,a),q=unary(boolean.P1,a),r=unary(boolean.P0,b),t=unary(boolean.P1,b),trace=require_axis_trace(topology_state),left=term(trace,p,q),right=term(trace,r,t),intersection=set_intersect2(left,right),target=term(sets.Upair,r,t);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-edges-distinct-intersection")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x,z=set_subset_witness(intersection,target),h=term(boolean.And,g,set_in(z,intersection));
  Theorem given=logic_assume(g),different=logic_and_right(given),members=logic_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(z,left,right));
  Theorem cases=topology_implication("grid-edge-intersection",X,term(boolean.Pair,Y,z),bool_implications_conjoin(logic_weaken(h,logic_and_left(given)),members));
  Symbol direct=term(boolean.And,eq_value(p,r),eq_value(q,t)),reverse=term(boolean.And,eq_value(p,t),eq_value(q,r)),matching=term(boolean.Or,direct,reverse),ends=term(boolean.And,term(boolean.Or,eq_value(z,p),eq_value(z,q)),term(boolean.Or,eq_value(z,r),eq_value(z,t)));
  cases=topology_matched(cases,term(boolean.Or,matching,ends));Symbol mg=term(boolean.And,h,matching),dg=term(boolean.And,mg,direct),rg=term(boolean.And,mg,reverse),eg=term(boolean.And,h,ends);
  Theorem directNo=logic_contradiction(logic_and_right(logic_assume(dg)),topology_matched(logic_weaken(dg,logic_and_left(different)),unary(boolean.Not,direct)),set_in(z,target)),reverseNo=logic_contradiction(logic_and_right(logic_assume(rg)),topology_matched(logic_weaken(rg,logic_and_right(different)),unary(boolean.Not,reverse)),set_in(z,target));
  Theorem impossible=logic_or_cases(logic_and_right(logic_assume(mg)),directNo,reverseNo),endpoint=logic_rewrite_reverse(logic_and_right(logic_and_right(logic_assume(eg))),set_upair_membership(z,r,t));
  Theorem result=walk_finish("grid-edges-distinct-intersection",set_subset_intro(intersection,target,logic_curry(logic_or_cases(cases,impossible,endpoint))));
  grid_geometry_end(folds,coordinates,axis,grid);return result;
}

static Theorem simple_walk_closing_distinct(void) {
  require_topology_theorem(topology_state,jordan_challenge("vertex-simple-injective"));
  const char *deps[]={"membership-irreflexive","ordinal-successor-comparison","successor-membership","nat-member"};for(unsigned k=0;k<4;++k)require_set_theory_theorem(topology_state,set_theory_challenge(deps[k]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],simpleFold;concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol simple=require_vertex_simple_walk(topology_state);fol_fold_begin(&simpleFold,simple);
  Symbol w=X,n=topology_walk_count(X),f=X,i=Y,next=require_natural_successor(topology_state),ni=unary(next,i),apply=require_graph_apply(topology_state),indices[]={i,ni,n,boolean.False},values[4];
  for(unsigned k=0;k<4;++k)values[k]=term(apply,f,indices[k]);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("simple-walk-closing-distinct")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),simp=logic_and_left(given),bounds=logic_and_right(given),oneN=topology_matched(logic_and_left(bounds),set_in(boolean.True,n)),in=topology_matched(logic_and_right(bounds),set_in(i,n)),parts=logic_rewrite(topology_matched(simp,unary(simple,w)),topology_opened(simple,w,w));
  Symbol valid=require_rectilinear_walk(topology_state);Theorem detail=fol_rewrite(topology_matched(logic_and_left(parts),unary(valid,w)),topology_walk_structure(w)),nn=topology_matched(logic_and_left(detail),unary(require_natural(topology_state),n)),snBounds[4];
  snBounds[0]=topology_walk_successor_member(n,i,nn,logic_or_intro(in,eq_value(i,n),false));
  snBounds[1]=topology_walk_next_member(n,i,nn,in);
  for(unsigned k=0;k<2;++k)snBounds[k]=logic_eq_rewrite(snBounds[k],topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,nn),indices[k],true));
  snBounds[2]=topology_ordinal_self_successor_member(n,g);snBounds[3]=topology_natural_zero_successor(n,nn);
  Theorem injections[3];unsigned lefts[]={0,0,1},rights[]={2,3,2};
  for(unsigned k=0;k<3;++k)injections[k]=topology_implication("vertex-simple-injective",w,term(boolean.Pair,indices[lefts[k]],indices[rights[k]]),bool_implications_conjoin(simp,bool_implications_conjoin(snBounds[lefts[k]],snBounds[rights[k]])));
  Symbol direct=term(boolean.And,eq_value(values[0],values[2]),eq_value(values[1],values[3])),reverse=term(boolean.And,eq_value(values[0],values[3]),eq_value(values[1],values[2])),dg=term(boolean.And,g,direct),rg=term(boolean.And,g,reverse);
  Theorem equal=logic_apply(logic_weaken(dg,injections[0]),topology_matched(logic_and_left(logic_and_right(logic_assume(dg))),topology_application(get_thm(injections[0])->y,boolean.Impl).x));
  Theorem self=logic_eq_rewrite(logic_weaken(dg,in),topology_guarded_argument(sets.In,equal,n,false));
  Theorem directNo=topology_negate_after_contradiction(logic_contradiction(topology_matched(self,set_in(n,n)),logic_from_truth(dg,topology_walk_set_truth("membership-irreflexive",n,n)),boolean.False));
  Theorem pair=logic_and_right(logic_assume(rg)),zero=logic_apply(logic_weaken(rg,injections[1]),topology_matched(logic_and_left(pair),topology_application(get_thm(injections[1])->y,boolean.Impl).x)),end=logic_apply(logic_weaken(rg,injections[2]),topology_matched(logic_and_right(pair),topology_application(get_thm(injections[2])->y,boolean.Impl).x));
  Theorem nextZero=fol_object_congruence(zero,unary(next,context.Bvar0));
  nextZero=topology_equal_chain(nextZero,topology_exact_under(rg,topology_chain(topology_chain(topology_opened(next,boolean.False,boolean.False),proof_diagonal_congruence(require_successor(topology_state),walk_nat_zero_normalized())),arithmetic_successor_zero(topology_state))));
  Theorem length=topology_equal_chain(logic_eq_symmetry(end),nextZero),oneSelf=logic_eq_rewrite(logic_weaken(rg,oneN),topology_guarded_argument(sets.In,length,boolean.True,true));
  Theorem reverseNo=topology_negate_after_contradiction(logic_contradiction(topology_matched(oneSelf,set_in(boolean.True,boolean.True)),logic_from_truth(rg,topology_walk_set_truth("membership-irreflexive",boolean.True,boolean.True)),boolean.False));
  Theorem result=bool_implications_conjoin(directNo,reverseNo);
  fol_fold_end(&simpleFold);concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

static Theorem simple_grid_closing_edge_intersection(void) {
  const char *deps[]={"grid-edges-distinct-intersection","simple-walk-closing-distinct"};for(unsigned k=0;k<2;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  require_set_theory_theorem(topology_state,set_theory_challenge("membership-irreflexive"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[3];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol simple=require_vertex_simple_walk(topology_state),edges=require_walk_edges(topology_state),edge=require_grid_edge(topology_state),ops[]={simple,edges,edge};
  for(unsigned k=0;k<3;++k){proof_recipes_add_constructor(ops[k]);if(k==1)fol_fold_binder_begin(extra+k,ops[k],2);else fol_fold_begin(extra+k,ops[k]);}
  FolFold startView;fol_unfold_begin(&startView,require_walk_start(topology_state));
  Symbol w=unary(boolean.P0,X),grid=unary(boolean.P1,X),n=topology_walk_count(w),f=(w),i=Y,next=require_natural_successor(topology_state),ni=unary(next,i),apply=require_graph_apply(topology_state),indices[]={i,ni,n,boolean.False},values[4];
  for(unsigned k=0;k<4;++k)values[k]=term(apply,f,indices[k]);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("simple-grid-closing-edge-intersection")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),simp=logic_and_left(given),rest=logic_and_right(given),edgeFacts=logic_and_left(rest);rest=logic_and_right(rest);
  Theorem closing=logic_and_left(rest),bounds=logic_and_right(rest),oneN=topology_matched(logic_and_left(bounds),set_in(boolean.True,n)),in=topology_matched(logic_and_right(bounds),set_in(i,n));
  Theorem different=topology_implication("simple-walk-closing-distinct",w,i,bool_implications_conjoin(simp,bool_implications_conjoin(oneN,in))),directNo=logic_and_left(different),reverseNo=logic_and_right(different);
  Symbol predicate=term(edge,context.Bvar0,ctx_lift(grid));Theorem all=logic_rewrite(topology_matched(edgeFacts,term(edges,w,predicate)),topology_opened(edges,w,predicate)),at=fol_all_eliminate(all,i),edgeAt=logic_apply(at,topology_matched(in,topology_application(get_thm(at)->y,boolean.Impl).x));
  Symbol packed=term(boolean.Pair,term(boolean.Pair,values[0],values[1]),term(boolean.Pair,values[2],values[3]));
  Theorem result=topology_implication("grid-edges-distinct-intersection",packed,grid,bool_implications_conjoin(bool_implications_conjoin(edgeAt,closing),bool_implications_conjoin(directNo,reverseNo)));
  result=walk_finish("simple-grid-closing-edge-intersection",result);
  fol_fold_end(&startView);
  for(int k=2;k>=0;--k)fol_fold_end(extra+k);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

static Theorem simple_grid_closing_intersection(void) {
  require_topology_theorem(topology_state,jordan_challenge("simple-grid-closing-edge-intersection"));
  fol_prove_unary(require_walk_start(topology_state));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[3];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol simple=require_vertex_simple_walk(topology_state),edges=require_walk_edges(topology_state),edge=require_grid_edge(topology_state),ops[]={simple,edges,edge};
  for(unsigned k=0;k<3;++k){proof_recipes_add_constructor(ops[k]);if(k==1)fol_fold_binder_begin(extra+k,ops[k],2);else fol_fold_begin(extra+k,ops[k]);}
  Symbol n=topology_walk_count(X),f=X,apply=require_graph_apply(topology_state),trace=require_axis_trace(topology_state),walkTrace=require_walk_trace(topology_state),start=require_walk_start(topology_state),r=term(apply,f,n),t=start,closing=term(trace,r,t),whole=unary(walkTrace,X),intersection=set_intersect2(whole,closing),target=term(sets.Upair,r,t);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("simple-grid-closing-intersection")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),simp=logic_and_left(given),rest=logic_and_right(given),edgeFacts=logic_and_left(rest);rest=logic_and_right(rest);
  Theorem closingEdge=logic_and_left(rest),oneN=logic_and_right(rest),parts=logic_rewrite(topology_matched(simp,unary(simple,X)),topology_opened(simple,X,X));Symbol valid=require_rectilinear_walk(topology_state);
  Theorem detail=fol_rewrite(topology_matched(logic_and_left(parts),unary(valid,X)),topology_walk_structure(X)),nn=topology_matched(logic_and_left(detail),unary(require_natural(topology_state),n));
  Theorem def=topology_opened(walkTrace,X,X);ThmBody sum=topology_application(get_thm(def)->f,sets.Union2),indexed=topology_application(sum.y,sets.Iunion);
  Symbol z=set_subset_witness(intersection,target),h=term(boolean.And,g,set_in(z,intersection));
  Theorem both=logic_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(z,whole,closing)),member=logic_rewrite(logic_and_left(both),proof_congruence(sets.In,proof_refl(z),def)),cases=logic_rewrite(member,set_union2_membership(z,sum.x,sum.y));
  Symbol left=term(boolean.And,h,set_in(z,sum.x)),right=term(boolean.And,h,set_in(z,sum.y));
  Theorem same=logic_rewrite(logic_and_right(logic_assume(left)),set_singleton_membership(z,unary(start,X)));
  same=topology_matched(same,eq_value(z,t));
  Theorem base=logic_rewrite_reverse(logic_or_intro(same,eq_value(z,r),true),set_upair_membership(z,r,t));
  Theorem exists=logic_rewrite(logic_and_right(logic_assume(right)),set_iunion_membership(z,indexed.x,indexed.y));Symbol k=fol_witness(get_thm(exists)->y,true);Theorem at=fol_exists_eliminate(exists),bound=logic_and_left(at);
  bound=logic_eq_rewrite(topology_matched(bound,set_in(k,unary(require_to_nat(topology_state),n))),topology_guarded_argument(sets.In,topology_walk_fixed_natural(n,logic_weaken(right,nn)),k,true));
  Symbol edgeTrace=term(trace,term(apply,f,k),term(apply,f,unary(require_natural_successor(topology_state),k)));
  member=topology_matched(logic_and_right(at),set_in(z,edgeTrace));Theorem edgeIntersection=logic_rewrite_reverse(bool_implications_conjoin(member,logic_weaken(right,logic_and_right(both))),set_intersection_membership(z,edgeTrace,closing));
  Theorem premise=bool_implications_conjoin(logic_weaken(right,simp),bool_implications_conjoin(logic_weaken(right,edgeFacts),bool_implications_conjoin(logic_weaken(right,closingEdge),bool_implications_conjoin(logic_weaken(right,oneN),bound))));
  Theorem included=topology_implication("simple-grid-closing-edge-intersection",term(boolean.Pair,X,Y),k,premise),step=topology_subset_member(z,set_intersect2(edgeTrace,closing),target,topology_matched(included,set_subset(set_intersect2(edgeTrace,closing),target)),edgeIntersection);
  Theorem result=walk_finish("simple-grid-closing-intersection",set_subset_intro(intersection,target,logic_curry(logic_or_cases(cases,base,step))));
  for(int k2=2;k2>=0;--k2)fol_fold_end(extra+k2);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
