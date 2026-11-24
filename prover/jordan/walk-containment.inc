/* Separate trace bookkeeping from the geometric containment of each edge. */
static Theorem walk_trace_containment(void) {
  FolFold folds[12],coordinates[8],axis[3],walk[6],edgefolds[3],extra[2];walk_edge_scopes(folds,coordinates,axis,walk,edgefolds);
  Symbol nat=require_natural(topology_state),to=require_to_nat(topology_state),ops[]={nat,to};for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol n=topology_walk_count(X),trace=unary(require_walk_trace(topology_state),X),start=unary(require_walk_start(topology_state),X),axisTrace=require_axis_trace(topology_state),edges=require_walk_edges(topology_state);
  Symbol predicate=set_subset(term(axisTrace,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)),ctx_lift(Y));
  Symbol g=term(boolean.And,unary(nat,n),term(boolean.And,set_in(start,Y),term(edges,X,predicate)));
  Theorem given=logic_assume(g),natural=logic_and_left(given),rest=logic_and_right(given),first=logic_and_left(rest),all=logic_rewrite(logic_and_right(rest),topology_opened(edges,X,predicate));
  Theorem def=topology_opened(require_walk_trace(topology_state),X,X);ThmBody sum=topology_application(get_thm(def)->f,sets.Union2),indexed=topology_application(sum.y,sets.Iunion);
  Symbol z=set_subset_witness(trace,Y),h=term(boolean.And,g,set_in(z,trace));
  Theorem member=logic_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(z),def));
  Theorem cases=logic_rewrite(member,set_union2_membership(z,sum.x,sum.y));
  Symbol left=term(boolean.And,h,set_in(z,sum.x)),right=term(boolean.And,h,set_in(z,sum.y));
  Theorem same=logic_rewrite(logic_and_right(logic_assume(left)),set_singleton_membership(z,start));
  Theorem base=logic_eq_rewrite(logic_weaken(left,first),topology_guarded_argument(sets.In,logic_eq_symmetry(same),Y,false));
  Theorem origin=logic_rewrite(logic_and_right(logic_assume(right)),set_iunion_membership(z,indexed.x,indexed.y));Symbol k=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
  Theorem bound=logic_and_left(origin),fixed=topology_walk_fixed_natural(n,logic_weaken(right,natural));
  bound=logic_eq_rewrite(topology_matched(bound,set_in(k,unary(to,n))),topology_guarded_argument(sets.In,fixed,k,true));
  Theorem included=logic_apply(fol_all_eliminate(logic_weaken(right,all),k),bound);
  ThmBody inclusion=topology_application(get_thm(included)->y,sets.Subset);
  Theorem step=topology_subset_member(z,inclusion.x,Y,included,topology_matched(logic_and_right(origin),set_in(z,inclusion.x)));
  Theorem result=set_subset_intro(trace,Y,logic_curry(logic_or_cases(cases,base,step)));
  result=walk_finish("walk-trace-containment",result);
  for(int i=1;i>=0;--i)fol_fold_end(extra+i);
  walk_edge_end(folds,coordinates,axis,walk,edgefolds);return result;
}

/* Bound an entire grid-edge trace inside a coarse coordinate segment. */
static Theorem grid_trace_containment(bool vertical) {
  const char *traceName=vertical?"grid-vertical-trace":"grid-horizontal-trace",*contains=vertical?"vertical-segment-contains":"horizontal-segment-contains";
  require_topology_theorem(topology_state,jordan_challenge(traceName));require_topology_theorem(topology_state,jordan_challenge(contains));require_topology_theorem(topology_state,jordan_challenge("axis-trace-complex"));
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  FolFold folds[12],coordinates[8],axis[3],gridfolds[5],more[2];grid_geometry_scopes(folds,coordinates,axis,gridfolds);
  Symbol re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state);fol_fold_begin(more,re);fol_fold_begin(more+1,im);
  Symbol edge=unary(boolean.P0,X),grid=unary(boolean.P1,X),p=unary(boolean.P0,edge),q=unary(boolean.P1,edge),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),moving=vertical?im:re,fixed=vertical?re:im,u=unary(moving,p),v=unary(moving,q),c=unary(fixed,p),d=unary(fixed,q),interval=term(require_real_interval(topology_state),a,b);
  Symbol trace=term(require_axis_trace(topology_state),p,q),curve=term(vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),Y,c),target=unary(require_curve_image(topology_state),curve);
  Symbol g=term(boolean.And,term(require_grid_edge(topology_state),edge,grid),term(boolean.And,eq_value(c,d),term(boolean.And,set_in(u,interval),set_in(v,interval))));
  Theorem given=logic_assume(g),rest=logic_and_right(given),ends=logic_and_right(rest),left=logic_rewrite(logic_and_left(ends),topology_interval_member(u,a,b)),right=logic_rewrite(logic_and_right(ends),topology_interval_member(v,a,b));
  Symbol z=set_subset_witness(trace,target),h=term(boolean.And,g,set_in(z,trace)),w=unary(moving,z),lo=term(require_real_min(topology_state),u,v),hi=term(require_real_max(topology_state),u,v);
  Theorem member=logic_and_right(logic_assume(h));
  Theorem oriented=topology_implication(traceName,term(boolean.Pair,edge,z),grid,bool_implications_conjoin(logic_weaken(h,logic_and_left(given)),bool_implications_conjoin(logic_weaken(h,logic_and_left(rest)),member)));
  Theorem coordinate=logic_and_right(oriented),bounds=logic_rewrite(logic_and_right(coordinate),topology_interval_member(w,lo,hi)),between=logic_and_right(bounds);
  Theorem lower=min_lower(u,v,a,logic_weaken(h,logic_and_left(logic_and_right(left))),logic_weaken(h,logic_and_left(logic_and_right(right))));
  lower=topology_transitive(a,lo,w,lower,logic_and_left(between));
  Theorem upper=max_upper(u,v,b,logic_weaken(h,logic_and_right(logic_and_right(left))),logic_weaken(h,logic_and_right(logic_and_right(right))));
  upper=topology_transitive(w,hi,b,logic_and_right(between),upper);
  Theorem inside=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(bounds),bool_implications_conjoin(lower,upper)),topology_interval_member(w,a,b));
  Theorem stationary=topology_equal_chain(logic_and_left(coordinate),topology_exact_under(h,proof_symm(complex_coordinate_normalized(topology_state,!vertical,p))));
  Theorem typed=topology_subset_member(z,trace,require_complex_set(topology_state),logic_from_truth(h,topology_truth("axis-trace-complex",p,q)),member);
  Theorem result=topology_implication(contains,Y,term(boolean.Pair,c,z),bool_implications_conjoin(typed,bool_implications_conjoin(stationary,inside)));
  result=set_subset_intro(trace,target,logic_curry(result));result=walk_finish(vertical?"vertical-grid-trace-containment":"horizontal-grid-trace-containment",result);
  fol_fold_end(more+1);fol_fold_end(more);grid_geometry_end(folds,coordinates,axis,gridfolds);return result;
}
static Theorem horizontal_grid_trace_containment(void){return grid_trace_containment(false);}
static Theorem vertical_grid_trace_containment(void){return grid_trace_containment(true);}

/* Inclusion of an individual edge needs no geometric validity assumptions. */
static Theorem walk_edge_in_trace(void) {
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3];walk_edge_scopes(folds,coordinates,axis,walk,edges);
  Symbol n=topology_walk_count(X),graph=(X),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state),trace=unary(require_walk_trace(topology_state),X);
  Symbol edge=term(require_axis_trace(topology_state),term(apply,graph,Y),term(apply,graph,unary(next,Y))),g=set_in(Y,unary(require_to_nat(topology_state),n));
  Theorem def=topology_opened(require_walk_trace(topology_state),X,X);ThmBody sum=topology_application(get_thm(def)->f,sets.Union2),indexed=topology_application(sum.y,sets.Iunion);
  Symbol z=set_subset_witness(edge,trace),h=term(boolean.And,g,set_in(z,edge));
  Theorem law=set_iunion_membership(z,indexed.x,indexed.y);Symbol exists=get_thm(law)->f;
  Theorem at=fol_evaluate(Y,fol_body(exists,true));
  Theorem parts=bool_implications_conjoin(logic_and_left(logic_assume(h)),logic_and_right(logic_assume(h)));
  Theorem member=fol_exists_intro(exists,Y,topology_matched(parts,get_thm(at)->f));
  member=logic_rewrite_reverse(member,law);
  member=logic_or_intro(member,set_in(z,sum.x),true);
  member=logic_rewrite_reverse(topology_matched(member,get_thm(set_union2_membership(z,sum.x,sum.y))->f),set_union2_membership(z,sum.x,sum.y));
  member=logic_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(z),def));
  Theorem result=set_subset_intro(edge,trace,logic_curry(member));result=walk_finish("walk-edge-in-trace",result);
  walk_edge_end(folds,coordinates,axis,walk,edges);return result;
}
