/* The existing graph image is the vertex set; no second encoding is needed. */
static Theorem walk_vertices_finite(void) {
  require_list_theorem(topology_state,list_challenge("list-image-finite"));
  require_list_theorem(topology_state,list_challenge("to-list-identity"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[2];
  concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol finite=require_finite(topology_state),image=require_function_image(topology_state);
  fol_fold_begin(extra,finite);fol_fold_begin(extra+1,image);
  Symbol g=unary(require_rectilinear_walk(topology_state),X);
  Theorem list=topology_walk_vertex_list(X,logic_assume(g));
  Theorem fixed=walk_list_law("to-list-identity",X,X,list);
  Theorem result=logic_from_truth(g,list_truth(topology_state,"list-image-finite",X,X));
  Theorem change=fol_predicate_congruence(fixed,unary(finite,unary(image,context.Bvar0)));
  result=fol_eq_rewrite_bounded(result,change,NULL);
  result=walk_finish("walk-vertices-finite",result);
  fol_fold_end(extra+1);fol_fold_end(extra);concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
static Theorem walk_coordinate_grid(void) {
  const char *deps[]={"walk-vertices-finite","coordinate-grid-finite","coordinate-grid-real","coordinate-grid-member","walk-vertex-range"};for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[2];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol gridOp=require_coordinate_grid(topology_state),vertex=require_grid_vertex(topology_state),ops[]={gridOp,vertex};for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol valid=require_rectilinear_walk(topology_state),graph=(X),n=topology_walk_count(X),range=unary(require_function_image(topology_state),graph),grid=unary(gridOp,range),g=unary(valid,X),next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state);
  Theorem given=logic_assume(g),parts=fol_rewrite(given,topology_walk_structure(X)),natural=logic_and_left(parts),rangeTyped=logic_and_left(logic_and_right(logic_and_right(logic_and_right(parts))));
  Theorem fin=topology_implication("walk-vertices-finite",X,X,given),finiteGrid=topology_implication("coordinate-grid-finite",range,range,fin),realGrid=logic_from_truth(g,topology_truth("coordinate-grid-real",range,range));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("walk-coordinate-grid")->recipe);ThmBody implication=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl),goal=topology_application(implication.y,boolean.And),tail=topology_application(goal.y,boolean.And);Symbol every=tail.y,k=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem bound=topology_matched(logic_and_right(logic_assume(h)),set_in(k,unary(next,n)));bound=logic_eq_rewrite(bound,topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,logic_weaken(h,natural)),k,true));
  Symbol value=term(apply,graph,k);Theorem member=topology_implication("walk-vertex-range",X,k,bool_implications_conjoin(logic_weaken(h,given),bound));member=topology_matched(member,set_in(value,range));
  Theorem typed=topology_subset_member(value,range,require_complex_set(topology_state),topology_matched(logic_weaken(h,rangeTyped),set_subset(range,require_complex_set(topology_state))),member);
  Theorem point=topology_implication("coordinate-grid-member",range,value,bool_implications_conjoin(member,typed));point=topology_matched(point,term(vertex,value,grid));
  Theorem all=fol_all_intro(every,logic_curry(topology_matched(point,at.y))),result=walk_finish("walk-coordinate-grid",bool_implications_conjoin(finiteGrid,bool_implications_conjoin(realGrid,all)));
  for(int i=1;i>=0;--i)fol_fold_end(extra+i);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
static Theorem walk_grid_refinement(void) {
  require_topology_theorem(topology_state,jordan_challenge("walk-coordinate-grid"));require_topology_theorem(topology_state,jordan_challenge("finite-walk-grid-refinement"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol g=unary(require_rectilinear_walk(topology_state),X),range=unary(require_function_image(topology_state),(X)),grid=unary(require_coordinate_grid(topology_state),range);
  Theorem given=logic_assume(g),facts=topology_implication("walk-coordinate-grid",X,X,given),rest=logic_and_right(facts);
  Theorem premise=bool_implications_conjoin(logic_and_left(facts),bool_implications_conjoin(logic_and_left(rest),bool_implications_conjoin(given,logic_and_right(rest))));
  Theorem result=walk_finish("walk-grid-refinement",topology_implication("finite-walk-grid-refinement",X,grid,premise));
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
