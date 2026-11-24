/* Transfer the grid parametrization result back to geometric reachability. */
static Theorem walk_arc_path(void) {
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[4];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol walkArc=require_walk_arc(topology_state),arc=require_plane_arc(topology_state),inside=require_walk_in(topology_state),path=require_path_in(topology_state),ops[]={walkArc,arc,inside,path};for(unsigned k=0;k<4;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(extra+k,ops[k]);}
  Symbol w=unary(boolean.P0,Y),set=unary(boolean.P1,Y),g=term(boolean.And,term(walkArc,X,w),term(inside,w,set));Theorem given=logic_assume(g),parts=logic_rewrite(logic_and_left(given),topology_opened(walkArc,X,w)),continuity=logic_and_left(logic_rewrite(logic_and_left(parts),topology_opened(arc,X,X))),image=logic_and_right(logic_and_right(parts)),subset=logic_and_right(logic_rewrite(logic_and_right(given),topology_opened(inside,w,set)));
  Theorem transport=topology_guarded_argument(sets.Subset,logic_eq_symmetry(image),set,false);subset=logic_eq_rewrite(topology_matched(subset,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem result=bool_implications_conjoin(continuity,subset),def=topology_opened(path,X,set);result=logic_rewrite_reverse(topology_matched(result,get_thm(def)->f),def);result=walk_finish("walk-arc-path",result);
  for(int k=3;k>=0;--k)fol_fold_end(extra+k);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
static Theorem walk_distinct_endpoints_nonzero(void) {
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol start=require_walk_start(topology_state),end=require_walk_end(topology_state),n=topology_walk_count(X),graph=(X),apply=require_graph_apply(topology_state),g=unary(boolean.Not,eq_value(unary(start,X),unary(end,X))),h=term(boolean.And,g,eq_value(n,boolean.False));
  Theorem zero=fol_object_congruence(logic_and_right(logic_assume(h)),unary(require_to_nat(topology_state),context.Bvar0));zero=topology_equal_chain(zero,topology_exact_under(h,walk_nat_zero_normalized()));
  Theorem same=topology_equal_chain(topology_exact_under(h,topology_opened(end,X,X)),topology_guarded_argument(apply,zero,graph,true));same=topology_equal_chain(same,topology_exact_under(h,proof_symm(topology_opened(start,X,X))));same=logic_eq_symmetry(same);
  Theorem contradiction=logic_contradiction(topology_matched(same,eq_value(unary(start,X),unary(end,X))),logic_and_left(logic_assume(h)),boolean.False),result=walk_finish("walk-distinct-endpoints-nonzero",topology_negate_after_contradiction(contradiction));
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
static Theorem rectilinear_joined_arc(void) {
  const char *deps[]={"walk-simple-grid-refinement","simple-grid-walk-arc","walk-distinct-endpoints-nonzero","walk-arc-path","walk-subset"};for(unsigned k=0;k<5;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));path_context_prepare();
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[10];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol joined=require_rectilinear_joined(topology_state),arcJoined=require_arc_joined(topology_state),inside=require_walk_in(topology_state),walkArc=require_walk_arc(topology_state),end=require_walk_end(topology_state),simple=require_vertex_simple_walk(topology_state),ops[]={joined,arcJoined,inside,walkArc,end,simple,require_walk_edges(topology_state),require_grid_edge(topology_state),require_plane_arc(topology_state),require_path_in(topology_state)};for(unsigned k=0;k<10;++k){proof_recipes_add_constructor(ops[k]);if(k==6)fol_fold_binder_begin(extra+k,ops[k],2);else fol_fold_begin(extra+k,ops[k]);}
  Symbol p=unary(boolean.P0,X),q=unary(boolean.P1,X),g=term(boolean.And,term(joined,X,Y),unary(boolean.Not,eq_value(p,q))),trace=require_walk_trace(topology_state);
  Theorem given=logic_assume(g),ex=logic_rewrite(logic_and_left(given),topology_opened(joined,X,Y));Symbol w=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex),in=logic_and_left(chosen),oldEnds=logic_and_right(chosen),insideParts=logic_rewrite(topology_matched(in,term(inside,w,Y)),topology_opened(inside,w,Y));
  Theorem refined=topology_implication("walk-simple-grid-refinement",w,w,logic_and_left(insideParts));Symbol r=fol_witness(get_thm(refined)->y,true);Theorem facts=fol_exists_eliminate(refined),rin=logic_and_left(facts),rest=logic_and_right(facts),ends=logic_and_left(rest),details=logic_and_right(rest),edgeFacts=logic_and_left(details),simp=logic_and_right(details);
  Theorem first=topology_equal_chain(logic_and_left(ends),logic_and_left(oldEnds)),last=topology_equal_chain(logic_and_right(ends),logic_and_right(oldEnds));
  Theorem same=topology_equal_chain(topology_guarded_argument(equality_axioms.Eq,first,unary(end,r),false),topology_guarded_argument(equality_axioms.Eq,last,p,true));same=fol_predicate_congruence(same,unary(boolean.Not,context.Bvar0));Theorem transport=logic_eq_symmetry(same),distinct=logic_eq_rewrite(topology_matched(logic_and_right(given),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport),nonzero=topology_implication("walk-distinct-endpoints-nonzero",r,r,distinct);
  Symbol grid=unary(require_coordinate_grid(topology_state),unary(require_function_image(topology_state),(w)));Theorem existsArc=topology_implication("simple-grid-walk-arc",r,grid,bool_implications_conjoin(simp,bool_implications_conjoin(edgeFacts,nonzero)));Symbol curve=fol_witness(get_thm(existsArc)->y,true);Theorem exact=fol_exists_eliminate(existsArc),arcParts=logic_rewrite(topology_matched(exact,term(walkArc,curve,r)),topology_opened(walkArc,curve,r)),arcEnds=logic_and_left(logic_and_right(arcParts));
  Theorem inSet=topology_implication("walk-subset",r,term(boolean.Pair,unary(trace,w),Y),bool_implications_conjoin(rin,logic_and_right(insideParts))),path=topology_implication("walk-arc-path",curve,term(boolean.Pair,r,Y),bool_implications_conjoin(exact,inSet));
  first=topology_equal_chain(logic_and_left(arcEnds),first);last=topology_equal_chain(logic_and_right(arcEnds),last);
  /* walkStart is graph evaluation at zero, also for a continuous graph.
     Keep the rest of the walk interface folded. */
  FolFold startView;fol_unfold_begin(&startView,require_walk_start(topology_state));
  Theorem result=bool_implications_conjoin(path,bool_implications_conjoin(logic_and_left(arcParts),bool_implications_conjoin(first,last))),def=topology_opened(arcJoined,X,Y);result=fol_exists_intro(get_thm(def)->f,curve,result);result=logic_rewrite_reverse(topology_matched(result,get_thm(def)->f),def);result=walk_finish("rectilinear-joined-arc",result);fol_fold_end(&startView);
  for(int k=9;k>=0;--k)fol_fold_end(extra+k);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

/* These are compositions of the reachability interfaces.  In particular,
   the parametrization and refinement witnesses need not be reopened. */
static Theorem open_joined_arc(bool connected) {
  const char *source=connected?"open-connected-rectilinear-joined":"open-path-joined-rectilinear";
  const char *name=connected?"open-connected-arc-joined":"open-path-joined-arc";
  require_topology_theorem(topology_state,jordan_challenge(source));
  require_topology_theorem(topology_state,jordan_challenge("rectilinear-joined-arc"));
  Symbol ops[]={require_plane_open(topology_state),require_plane_connected(topology_state),require_path_joined(topology_state),require_rectilinear_joined(topology_state),require_arc_joined(topology_state)};
  FolFold folds[5];for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol challenge=definition_require(topology_state,&jordan_challenge(name)->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),joined=topology_implication(source,X,Y,logic_and_left(given));
  Theorem result=topology_implication("rectilinear-joined-arc",X,Y,bool_implications_conjoin(joined,logic_and_right(given)));
  result=walk_finish(name,result);
  for(int i=4;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem open_connected_arc_joined(void){return open_joined_arc(true);}
static Theorem open_path_joined_arc(void){return open_joined_arc(false);}

static void arc_joining_scopes(FolFold paths[8],FolFold arcs[2]) {
  path_scopes(paths);
  Symbol ops[]={require_arc_joined(topology_state),require_plane_arc(topology_state)};
  for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(arcs+i,ops[i]);}
}
static void arc_joining_end(FolFold paths[8],FolFold arcs[2]) {
  fol_fold_end(arcs+1);fol_fold_end(arcs);path_end(paths);
}
static Theorem arc_joined_subset(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-subset"));path_context_prepare();
  FolFold paths[8],arcs[2];arc_joining_scopes(paths,arcs);
  Symbol joined=require_arc_joined(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),g=term(boolean.And,term(joined,X,a),set_subset(a,b));
  Theorem given=logic_assume(g),ex=logic_rewrite(logic_and_left(given),topology_opened(joined,X,a));Symbol curve=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  Theorem path=topology_implication("path-subset",curve,Y,bool_implications_conjoin(logic_and_left(parts),logic_and_right(given)));
  Theorem def=topology_opened(joined,X,b),result=fol_exists_intro(get_thm(def)->f,curve,bool_implications_conjoin(path,logic_and_right(parts)));
  result=walk_finish("arc-joined-subset",logic_rewrite_reverse(result,def));arc_joining_end(paths,arcs);return result;
}
static Theorem arc_joined_symmetric(void) {
  const char *deps[]={"path-reversed","reversed-endpoints","arc-reversed"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  path_context_prepare();FolFold paths[8],arcs[2];arc_joining_scopes(paths,arcs);
  Symbol joined=require_arc_joined(topology_state),g=term(joined,X,Y),a=unary(boolean.P0,X),b=unary(boolean.P1,X);
  Theorem ex=logic_rewrite(logic_assume(g),topology_opened(joined,X,Y));Symbol curve=fol_witness(get_thm(ex)->y,true),reverse=unary(require_reversed_curve(topology_state),curve);
  Theorem parts=fol_exists_eliminate(ex),old=logic_and_right(parts),ends=logic_and_right(old);
  Theorem path=topology_implication("path-reversed",curve,Y,logic_and_left(parts)),arc=topology_implication("arc-reversed",curve,curve,logic_and_left(old));
  Theorem swapped=logic_from_truth(g,topology_truth("reversed-endpoints",curve,curve));
  Theorem first=topology_equal_chain(logic_and_left(swapped),logic_and_right(ends)),last=topology_equal_chain(logic_and_right(swapped),logic_and_left(ends));
  Theorem def=topology_opened(joined,term(boolean.Pair,b,a),Y),result=fol_exists_intro(get_thm(def)->f,reverse,bool_implications_conjoin(path,bool_implications_conjoin(arc,bool_implications_conjoin(first,last))));
  result=walk_finish("arc-joined-symmetric",logic_rewrite_reverse(result,def));arc_joining_end(paths,arcs);return result;
}
