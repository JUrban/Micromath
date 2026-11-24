static Theorem grid_cell_polygon_complement(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-cell-polygon-disjoint"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[3];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol polygon=require_grid_polygon(topology_state),trace=require_polygon_trace(topology_state),complement=require_plane_complement(topology_state),ops[]={polygon,trace,complement};
  fol_prove_unary(complement);
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(named+i,ops[i]);}
  Symbol c=boolean.P0,w=boolean.P1,inside=term(require_open_rectangle(topology_state),unary(boolean.P0,c),unary(boolean.P1,c)),boundary=unary(trace,w),outside=unary(complement,boundary),g=term(boolean.And,term(require_grid_cell(topology_state),c,Y),term(polygon,w,Y));
  Theorem disjoint=topology_implication("grid-cell-polygon-disjoint",X,Y,logic_assume(g));
  Symbol p=set_subset_witness(inside,outside),h=term(boolean.And,g,set_in(p,inside));Theorem member=logic_and_right(logic_assume(h));
  Theorem typed=logic_and_left(logic_rewrite(member,rectangle_member(unary(boolean.P0,c),unary(boolean.P1,c),p)));
  Theorem absent=set_disjoint_member(inside,boundary,p,logic_weaken(h,disjoint),member);
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(typed,absent),plane_complement_member(p,boundary));
  result=set_subset_intro(inside,outside,logic_curry(result));
  for(int i=2;i>=0;--i)fol_fold_end(named+i);
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem grid_cell_polygon_component(void) {
  const char *deps[]={"grid-cell-polygon-complement","rectangle-path-connected","path-connected-subset-component"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol polygon=require_grid_polygon(topology_state),trace=require_polygon_trace(topology_state),complement=require_plane_complement(topology_state),pc=require_path_connected(topology_state),component=require_path_component(topology_state),ops[]={polygon,trace,complement,pc,component};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(named+i,ops[i]);}
  Symbol c=boolean.P0,w=boolean.P1,mesh=unary(boolean.P0,Y),p=unary(boolean.P1,Y),a=unary(boolean.P0,c),b=unary(boolean.P1,c),inside=term(require_open_rectangle(topology_state),a,b),outside=unary(complement,unary(trace,w));
  Symbol g=term(boolean.And,term(boolean.And,term(require_grid_cell(topology_state),c,mesh),term(polygon,w,mesh)),set_in(p,inside));Theorem given=logic_assume(g);
  Theorem subset=topology_implication("grid-cell-polygon-complement",X,mesh,logic_and_left(given));
  Theorem connected=logic_from_truth(g,topology_truth("rectangle-path-connected",a,b));
  Theorem result=topology_implication("path-connected-subset-component",term(boolean.Pair,p,inside),outside,bool_implications_conjoin(connected,bool_implications_conjoin(subset,logic_and_right(given))));
  for(int i=4;i>=0;--i)fol_fold_end(named+i);
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

static Theorem rectangle_nonempty(void) {
  require_topology_theorem(topology_state,jordan_challenge("rectangle-coordinates"));
  require_real_theorem(topology_state,real_challenge("real-rational-density"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],rat;cell_scopes(folds,coordinates,axis,grid,extra);
  fol_fold_begin(&rat,require_rational(topology_state));
  Symbol lt=require_real_less(topology_state),a[]={boolean.P0,unary(boolean.P0,Y)},b[]={boolean.P1,unary(boolean.P1,Y)},g=term(boolean.And,term(lt,a[0],b[0]),term(lt,a[1],b[1])),points[2];Theorem bounds[2];
  for(unsigned i=0;i<2;++i){
    Theorem ex=real_use("real-rational-density",a[i],b[i],i?logic_and_right(logic_assume(g)):logic_and_left(logic_assume(g)));
    points[i]=fol_witness(get_thm(ex)->y,true);bounds[i]=logic_and_right(fol_exists_eliminate(ex));
  }
  Symbol p=term(require_complex_pair(topology_state),points[0],points[1]),set=term(require_open_rectangle(topology_state),X,Y);
  Theorem law=rectangle_coordinates_at(X,Y,term(boolean.Pair,points[0],points[1]));
  Theorem member=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(bounds[0],bounds[1]),get_thm(law)->f),law);
  Theorem result=set_member_nonempty(set,p,member);
  fol_fold_end(&rat);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem grid_cell_nonempty(void) {
  require_topology_theorem(topology_state,jordan_challenge("rectangle-nonempty"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol cell=require_grid_cell(topology_state),next=require_next_coordinate(topology_state),g=term(cell,X,Y);
  Theorem parts=logic_rewrite(logic_assume(g),topology_opened(cell,X,Y)),orders[2];Symbol spans[]={boolean.P0,boolean.P1},sets[]={unary(boolean.P0,Y),unary(boolean.P1,Y)};
  for(unsigned i=0;i<2;++i){Theorem spec=logic_rewrite(i?logic_and_right(parts):logic_and_left(parts),topology_opened(next,spans[i],sets[i]));orders[i]=logic_and_left(logic_and_right(logic_and_right(spec)));}
  Theorem result=topology_implication("rectangle-nonempty",spans[0],spans[1],bool_implications_conjoin(orders[0],orders[1]));
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

static Theorem grid_cell_closed_closure(void) {
  require_topology_theorem(topology_state,jordan_challenge("rectangle-closed-closure"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol cell=require_grid_cell(topology_state),next=require_next_coordinate(topology_state),g=term(cell,X,Y);
  Theorem parts=logic_rewrite(logic_assume(g),topology_opened(cell,X,Y)),orders[2];Symbol spans[]={boolean.P0,boolean.P1},sets[]={unary(boolean.P0,Y),unary(boolean.P1,Y)};
  for(unsigned i=0;i<2;++i){Theorem spec=logic_rewrite(i?logic_and_right(parts):logic_and_left(parts),topology_opened(next,spans[i],sets[i]));orders[i]=logic_and_left(logic_and_right(logic_and_right(spec)));}
  Theorem result=topology_implication("rectangle-closed-closure",spans[0],spans[1],bool_implications_conjoin(orders[0],orders[1]));
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem grid_cell_boundary_component(void) {
  const char *deps[]={"grid-cell-closed-closure","grid-cell-polygon-complement","rectangle-path-connected","grid-polygon-complement-open","closure-component"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol polygon=require_grid_polygon(topology_state),trace=require_polygon_trace(topology_state),comp=require_plane_complement(topology_state),closure=require_plane_closure(topology_state),closed=require_closed_rectangle(topology_state),pc=require_path_connected(topology_state),component=require_path_component(topology_state),ops[]={polygon,trace,comp,closure,closed,pc,component};
  for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(named+i,ops[i]);}
  Symbol c=boolean.P0,w=boolean.P1,mesh=unary(boolean.P0,Y),p=unary(boolean.P1,Y),a=unary(boolean.P0,c),b=unary(boolean.P1,c),inside=term(require_open_rectangle(topology_state),a,b),boundary=term(closed,a,b),outside=unary(comp,unary(trace,w));
  Symbol g=term(boolean.And,term(boolean.And,term(require_grid_cell(topology_state),c,mesh),term(polygon,w,mesh)),term(boolean.And,set_in(p,boundary),set_in(p,outside)));
  Theorem given=logic_assume(g),shapes=logic_and_left(given),member=logic_and_right(given);
  Theorem inclusion=topology_implication("grid-cell-closed-closure",c,mesh,logic_and_left(shapes));
  Theorem adherent=topology_subset_member(p,boundary,unary(closure,inside),inclusion,logic_and_left(member));
  Theorem subset=topology_implication("grid-cell-polygon-complement",X,mesh,shapes);
  Theorem open=topology_implication("grid-polygon-complement-open",w,mesh,logic_and_right(shapes));
  Theorem connected=logic_from_truth(g,topology_truth("rectangle-path-connected",a,b));
  Theorem result=topology_implication("closure-component",term(boolean.Pair,p,inside),outside,bool_implications_conjoin(open,bool_implications_conjoin(connected,bool_implications_conjoin(subset,bool_implications_conjoin(logic_and_right(member),adherent)))));
  for(int i=6;i>=0;--i)fol_fold_end(named+i);
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

static Theorem grid_cells_common_boundary_component(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-cell-boundary-component"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol polygon=require_grid_polygon(topology_state),trace=require_polygon_trace(topology_state),comp=require_plane_complement(topology_state),closed=require_closed_rectangle(topology_state),component=require_path_component(topology_state),ops[]={polygon,trace,comp,closed,component};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(named+i,ops[i]);}
  Symbol cells=boolean.P0,w=boolean.P1,c[]={unary(boolean.P0,cells),unary(boolean.P1,cells)},p=unary(boolean.P1,Y),outside=unary(comp,unary(trace,w)),inside[2];
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-cells-common-boundary-component")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;Theorem given=logic_assume(g),shapes=logic_and_left(given),point=logic_and_right(given),cellProofs=logic_and_left(shapes),members=logic_and_left(point),inclusions[2];
  for(unsigned i=0;i<2;++i){
    inside[i]=term(require_open_rectangle(topology_state),unary(boolean.P0,c[i]),unary(boolean.P1,c[i]));
    Theorem premise=bool_implications_conjoin(bool_implications_conjoin(i?logic_and_right(cellProofs):logic_and_left(cellProofs),logic_and_right(shapes)),bool_implications_conjoin(i?logic_and_right(members):logic_and_left(members),logic_and_right(point)));
    inclusions[i]=topology_implication("grid-cell-boundary-component",term(boolean.Pair,c[i],w),Y,premise);
  }
  Theorem law=set_union_subset(inside[0],inside[1],term(component,p,outside));
  Theorem result=bool_implication_transitive(topology_matched(bool_implications_conjoin(inclusions[0],inclusions[1]),get_thm(law)->x),law);
  for(int i=4;i>=0;--i)fol_fold_end(named+i);
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

static Theorem grid_cell_point_member(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-cell-nonempty"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],pointFold;cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol point=require_grid_cell_point(topology_state),cell=require_grid_cell(topology_state),inside=term(require_open_rectangle(topology_state),boolean.P0,boolean.P1),g=term(cell,X,Y);
  fol_prove_unary(point);proof_recipes_add_constructor(point);fol_fold_begin(&pointFold,point);
  Theorem nonempty=topology_implication("grid-cell-nonempty",X,Y,logic_assume(g));
  Theorem member=bool_implication_transitive(topology_matched(nonempty,unary(boolean.Not,eq_value(inside,boolean.False))),set_nonempty_member(inside));
  Theorem def=topology_opened(point,X,X);Symbol predicate=topology_application(get_thm(def)->f,quantifiers.Choice).x,ex=quant_exists(predicate);
  Theorem exists=fol_exists_intro(ex,set_nonempty_witness(inside),member),chosen=fol_exists_eliminate(exists);
  Theorem result=logic_rewrite(chosen,proof_congruence(sets.In,proof_symm(def),proof_refl(inside)));
  result=walk_finish("grid-cell-point-member",result);fol_fold_end(&pointFold);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

/* Boundary coverage includes sides and vertices; no geometric case split. */
static void cell_coverage_scopes(FolFold named[7]) {
  Symbol ops[]={require_grid_polygon(topology_state),require_polygon_trace(topology_state),require_plane_complement(topology_state),require_closed_rectangle(topology_state),require_path_component(topology_state),require_grid_cell_point(topology_state),require_path_joined(topology_state)};
  fol_prove_unary(ops[5]);for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(named+i,ops[i]);}
}
static void cell_coverage_end(FolFold named[7]) {for(int i=6;i>=0;--i)fol_fold_end(named+i);}
static Theorem grid_cell_boundary_joined(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-cell-boundary-component"));require_topology_theorem(topology_state,jordan_challenge("grid-cell-point-member"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7];cell_scopes(folds,coordinates,axis,grid,extra);cell_coverage_scopes(named);
  Symbol c=boolean.P0,w=boolean.P1,mesh=unary(boolean.P0,Y),p=unary(boolean.P1,Y),point=unary(require_grid_cell_point(topology_state),c),inside=term(require_open_rectangle(topology_state),unary(boolean.P0,c),unary(boolean.P1,c)),outside=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),w));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-cell-boundary-joined")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem inclusion=topology_implication("grid-cell-boundary-component",X,Y,logic_assume(g));
  Theorem member=topology_implication("grid-cell-point-member",c,mesh,logic_and_left(logic_and_left(logic_assume(g))));
  member=topology_subset_member(point,inside,term(require_path_component(topology_state),p,outside),inclusion,member);
  Theorem result=logic_and_right(logic_rewrite(member,topology_component_member(point,p,outside)));
  result=walk_finish("grid-cell-boundary-joined",result);cell_coverage_end(named);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem grid_closed_cell_component(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-cell-boundary-joined"));require_topology_theorem(topology_state,jordan_challenge("path-joined-symmetric"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7];cell_scopes(folds,coordinates,axis,grid,extra);cell_coverage_scopes(named);
  Symbol c=boolean.P0,w=boolean.P1,point=unary(require_grid_cell_point(topology_state),c),outside=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),w)),rectangle=term(require_closed_rectangle(topology_state),unary(boolean.P0,c),unary(boolean.P1,c)),piece=set_intersect2(rectangle,outside),component=term(require_path_component(topology_state),point,outside);
  Symbol g=term(boolean.And,term(require_grid_cell(topology_state),c,Y),term(require_grid_polygon(topology_state),w,Y)),p=set_subset_witness(piece,component),h=term(boolean.And,g,set_in(p,piece));
  Theorem members=logic_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(p,rectangle,outside));
  Theorem joined=topology_implication("grid-cell-boundary-joined",X,term(boolean.Pair,Y,p),bool_implications_conjoin(logic_and_left(logic_assume(h)),members));
  joined=topology_implication("path-joined-symmetric",term(boolean.Pair,p,point),outside,joined);
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_right(members),joined),topology_component_member(p,point,outside));
  Theorem result=set_subset_intro(piece,component,logic_curry(member));
  result=walk_finish("grid-closed-cell-component",result);cell_coverage_end(named);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem grid_cells_common_boundary_equal(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-cell-boundary-joined"));require_topology_theorem(topology_state,jordan_challenge("path-component-equal"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7];cell_scopes(folds,coordinates,axis,grid,extra);cell_coverage_scopes(named);
  Symbol cells=boolean.P0,w=boolean.P1,c[]={unary(boolean.P0,cells),unary(boolean.P1,cells)},p=unary(boolean.P1,Y),outside=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),w));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-cells-common-boundary-equal")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),shapes=logic_and_left(given),point=logic_and_right(given),cellProofs=logic_and_left(shapes),members=logic_and_left(point),equalities[2];
  for(unsigned i=0;i<2;++i){
    Theorem premise=bool_implications_conjoin(bool_implications_conjoin(i?logic_and_right(cellProofs):logic_and_left(cellProofs),logic_and_right(shapes)),bool_implications_conjoin(i?logic_and_right(members):logic_and_left(members),logic_and_right(point)));
    Theorem joined=topology_implication("grid-cell-boundary-joined",term(boolean.Pair,c[i],w),Y,premise);
    equalities[i]=topology_implication("path-component-equal",term(boolean.Pair,p,unary(require_grid_cell_point(topology_state),c[i])),outside,joined);
  }
  Theorem result=topology_equal_chain(logic_eq_symmetry(equalities[0]),equalities[1]);
  result=walk_finish("grid-cells-common-boundary-equal",result);cell_coverage_end(named);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
