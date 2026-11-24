static Theorem grid_vertex_lines(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-lines-membership"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol vertex=require_grid_vertex(topology_state),g=term(vertex,X,Y);
  Theorem parts=logic_rewrite(logic_assume(g),topology_opened(vertex,X,Y)),both=logic_and_right(parts);ThmBody claims=topology_application(get_thm(both)->y,boolean.And);
  Theorem either=logic_or_intro(logic_and_left(both),claims.y,false),law=grid_lines_member(Y,X);
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(logic_and_left(parts),either),get_thm(law)->f),law);
  result=walk_finish("grid-vertex-lines",result);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem grid_walk_trace_lines(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-vertex-lines"));require_topology_theorem(topology_state,jordan_challenge("grid-edge-trace-lines"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],walk[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol start=require_walk_start(topology_state),trace=require_walk_trace(topology_state),edges=require_walk_edges(topology_state),nat=require_natural(topology_state),to=require_to_nat(topology_state),ops[]={start,trace,edges,nat,to};
  fol_prove_unary(start);fol_prove_unary(trace);
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);if(i==2)fol_fold_binder_begin(walk+i,ops[i],2);else fol_fold_begin(walk+i,ops[i]);}
  Symbol n=topology_walk_count(X),f=X,lines=unary(require_grid_lines(topology_state),Y),edge=require_grid_edge(topology_state),apply=require_graph_apply(topology_state),axisTrace=require_axis_trace(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-walk-trace-lines")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),nn=logic_and_left(given),rest=logic_and_right(given),first=topology_implication("grid-vertex-lines",start,Y,logic_and_left(rest));
  Symbol predicate=term(edge,context.Bvar0,ctx_lift(Y));Theorem all=logic_rewrite(topology_matched(logic_and_right(rest),term(edges,X,predicate)),topology_opened(edges,X,predicate));
  Theorem def=topology_opened(trace,X,X);ThmBody sum=topology_application(get_thm(def)->f,sets.Union2),indexed=topology_application(sum.y,sets.Iunion);
  Symbol z=set_subset_witness(trace,lines),h=term(boolean.And,g,set_in(z,trace));
  Theorem member=logic_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(z),def)),cases=logic_rewrite(member,set_union2_membership(z,sum.x,sum.y));
  Symbol left=term(boolean.And,h,set_in(z,sum.x)),right=term(boolean.And,h,set_in(z,sum.y));
  Theorem same=logic_rewrite(logic_and_right(logic_assume(left)),set_singleton_membership(z,start)),change=topology_guarded_argument(sets.In,logic_eq_symmetry(same),lines,false);
  Theorem base=logic_eq_rewrite(topology_matched(logic_weaken(left,first),topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem ex=logic_rewrite(logic_and_right(logic_assume(right)),set_iunion_membership(z,indexed.x,indexed.y));Symbol k=fol_witness(get_thm(ex)->y,true);
  Theorem at=fol_exists_eliminate(ex),bound=logic_and_left(at),fixed=topology_walk_fixed_natural(n,topology_matched(logic_weaken(right,nn),unary(nat,n)));
  bound=logic_eq_rewrite(topology_matched(bound,set_in(k,unary(to,n))),topology_guarded_argument(sets.In,fixed,k,true));
  Theorem rule=fol_all_eliminate(logic_weaken(right,all),k),isEdge=logic_apply(rule,topology_matched(bound,topology_application(get_thm(rule)->y,boolean.Impl).x));
  Symbol p=term(apply,f,k),q=term(apply,f,unary(require_natural_successor(topology_state),k)),piece=term(axisTrace,p,q);
  Theorem included=topology_implication("grid-edge-trace-lines",term(boolean.Pair,p,q),Y,isEdge);
  Theorem step=topology_subset_member(z,piece,lines,topology_matched(included,set_subset(piece,lines)),topology_matched(logic_and_right(at),set_in(z,piece)));
  Theorem result=walk_finish("grid-walk-trace-lines",set_subset_intro(trace,lines,logic_curry(logic_or_cases(cases,base,step))));
  for(int i=4;i>=0;--i)fol_fold_end(walk+i);
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem grid_polygon_lines(void) {
  const char *deps[]={"grid-walk-trace-lines","grid-edge-trace-lines","grid-edge-vertices"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],linesFold;topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol linesOp=require_grid_lines(topology_state);fol_prove_unary(linesOp);proof_recipes_add_constructor(linesOp);fol_fold_begin(&linesFold,linesOp);
  Symbol polygon=require_grid_polygon(topology_state),g=term(polygon,X,Y),start=require_walk_start(topology_state),end=require_walk_end(topology_state),trace=require_walk_trace(topology_state),closing=term(require_axis_trace(topology_state),end,start),lines=unary(linesOp,Y);
  Theorem parts=logic_rewrite(logic_assume(g),topology_opened(polygon,X,Y)),simple=logic_and_left(parts),rest=logic_and_right(parts),edges=logic_and_left(rest),edge=logic_and_left(logic_and_right(rest));
  Theorem vertices=topology_implication("grid-edge-vertices",term(boolean.Pair,end,start),Y,edge),nn=topology_polygon_natural(simple);
  Theorem openPart=topology_implication("grid-walk-trace-lines",X,Y,bool_implications_conjoin(nn,bool_implications_conjoin(logic_and_right(vertices),edges))),closePart=topology_implication("grid-edge-trace-lines",term(boolean.Pair,end,start),Y,edge);
  Theorem unionLaw=set_union_subset(trace,closing,lines);
  Theorem result=bool_implication_transitive(topology_matched(bool_implications_conjoin(openPart,closePart),get_thm(unionLaw)->x),unionLaw);
  Theorem traceDef=topology_opened(require_polygon_trace(topology_state),X,X),change=proof_congruence(sets.Subset,proof_symm(traceDef),proof_refl(lines));
  result=logic_rewrite(topology_matched(result,get_thm(change)->out),change);result=walk_finish("grid-polygon-lines",result);
  fol_fold_end(&linesFold);topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}
static Theorem grid_cell_polygon_disjoint(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-cell-lines-disjoint"));require_topology_theorem(topology_state,jordan_challenge("grid-polygon-lines"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[2];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol polygon=require_grid_polygon(topology_state),trace=require_polygon_trace(topology_state),ops[]={polygon,trace};for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(named+i,ops[i]);}
  Symbol c=boolean.P0,w=boolean.P1,inside=term(require_open_rectangle(topology_state),unary(boolean.P0,c),unary(boolean.P1,c)),boundary=unary(trace,w),lines=unary(require_grid_lines(topology_state),Y),g=term(boolean.And,term(require_grid_cell(topology_state),c,Y),term(polygon,w,Y));
  Theorem given=logic_assume(g),disjoint=topology_implication("grid-cell-lines-disjoint",c,Y,logic_and_left(given)),subset=topology_implication("grid-polygon-lines",w,Y,logic_and_right(given)),law=set_disjoint_subset(inside,lines,boundary);
  Theorem result=walk_finish("grid-cell-polygon-disjoint",bool_implication_transitive(topology_matched(bool_implications_conjoin(disjoint,subset),get_thm(law)->x),law));
  fol_fold_end(named+1);fol_fold_end(named);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
