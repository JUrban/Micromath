/* Coordinate lines and the open cells between consecutive coordinates. */
static void cell_scopes(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold grid[5],FolFold extra[5]) {
  fol_prove_unary(require_grid_lines(topology_state));
  fol_prove_unary(require_complex_real_part(topology_state));
  fol_prove_unary(require_complex_imag_part(topology_state));
  grid_geometry_scopes(folds,coordinates,axis,grid);
  Symbol ops[]={require_grid_lines(topology_state),require_open_rectangle(topology_state),require_grid_cell(topology_state),require_complex_real_part(topology_state),require_complex_imag_part(topology_state)};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
}
static void cell_end_scopes(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold grid[5],FolFold extra[5]) {
  for(int i=4;i>=0;--i)fol_fold_end(extra+i);
  grid_geometry_end(folds,coordinates,axis,grid);
}
static Theorem grid_lines_member_schema(Symbol gridValue,Symbol point,Symbol unused) {
  (void)unused;
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Theorem def=topology_opened(require_grid_lines(topology_state),gridValue,gridValue);ThmBody selection=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem result=topology_chain(proof_congruence(sets.In,proof_refl(point),def),set_select_membership(point,selection.x,selection.y));
  result=topology_chain(result,proof_congruence(boolean.And,proof_refl(set_in(point,selection.x)),fol_evaluate(point,selection.y)));
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem grid_lines_member(Symbol gridValue,Symbol point) {
  static const ProofRecipe r={.library=true,.name="topology grid lines membership.v2",.arity=2,.equation=true,.derive=grid_lines_member_schema};
  return proof_recipe_apply(&r,gridValue,point,Y);
}
static Theorem rectangle_member_schema(Symbol horizontal,Symbol vertical,Symbol point) {
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Theorem def=topology_opened(require_open_rectangle(topology_state),horizontal,vertical);ThmBody selection=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem result=topology_chain(proof_congruence(sets.In,proof_refl(point),def),set_select_membership(point,selection.x,selection.y));
  result=topology_chain(result,proof_congruence(boolean.And,proof_refl(set_in(point,selection.x)),fol_evaluate(point,selection.y)));
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem rectangle_member(Symbol horizontal,Symbol vertical,Symbol point) {
  static const ProofRecipe r={.library=true,.name="topology open rectangle membership.v2",.arity=3,.equation=true,.derive=rectangle_member_schema};
  return proof_recipe_apply(&r,horizontal,vertical,point);
}
static Theorem grid_lines_membership(void){return eq_introduce(grid_lines_member(X,Y));}
static Theorem open_rectangle_membership(void){return eq_introduce(rectangle_member(boolean.P0,boolean.P1,Y));}

static Theorem grid_edge_trace_lines(void) {
  const char *deps[]={"grid-lines-membership","grid-edge-trace-fixed","axis-trace-complex"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol edge=require_grid_edge(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),g=term(edge,X,Y),p=boolean.P0,q=boolean.P1,trace=term(require_axis_trace(topology_state),p,q),lines=unary(require_grid_lines(topology_state),Y),z=set_subset_witness(trace,lines),h=term(boolean.And,g,set_in(z,trace));
  Theorem given=logic_assume(g),parts=logic_rewrite(given,topology_opened(edge,X,Y)),alternatives=logic_and_right(parts);
  Theorem fixed=topology_implication("grid-edge-trace-fixed",term(boolean.Pair,X,z),Y,bool_implications_conjoin(logic_weaken(h,given),logic_and_right(logic_assume(h))));
  Theorem complex=topology_subset_member(z,trace,require_complex_set(topology_state),logic_from_truth(h,topology_truth("axis-trace-complex",p,q)),logic_and_right(logic_assume(h)));
  ThmBody choices=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol conditions[]={choices.x,choices.y},setsAt[]={unary(boolean.P0,Y),unary(boolean.P1,Y)},claims[]={set_in(unary(re,z),setsAt[0]),set_in(unary(im,z),setsAt[1])};Theorem branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol local=term(boolean.And,h,conditions[i]);Theorem selected=logic_and_right(logic_assume(local)),equal=logic_and_left(selected),member=logic_and_left(logic_and_right(selected));
    Theorem rule=logic_weaken(local,i?logic_and_right(fixed):logic_and_left(fixed)),same=logic_apply(rule,topology_matched(equal,topology_application(get_thm(rule)->y,boolean.Impl).x));
    Theorem change=topology_guarded_argument(sets.In,logic_eq_symmetry(same),setsAt[i],false);
    member=logic_eq_rewrite(topology_matched(member,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
    branches[i]=logic_or_intro(topology_matched(member,claims[i]),claims[1-i],i);
  }
  Theorem location=logic_or_cases(logic_weaken(h,alternatives),branches[0],branches[1]),member=bool_implications_conjoin(complex,location),law=grid_lines_member(Y,z);
  member=logic_rewrite_reverse(topology_matched(member,get_thm(law)->f),law);
  Theorem result=walk_finish("grid-edge-trace-lines",set_subset_intro(trace,lines,logic_curry(member)));
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

static Theorem grid_cell_lines_disjoint(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-lines-membership"));require_topology_theorem(topology_state,jordan_challenge("open-rectangle-membership"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol cell=require_grid_cell(topology_state),rectangle=require_open_rectangle(topology_state),next=require_next_coordinate(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),g=term(cell,X,Y),a=boolean.P0,b=boolean.P1,inside=term(rectangle,a,b),lines=unary(require_grid_lines(topology_state),Y);
  Theorem cells=logic_rewrite(logic_assume(g),topology_opened(cell,X,Y)),def=set_disjoint_definition(inside,lines);Symbol every=get_thm(def)->f,z=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(z,fol_body(every,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x),local=term(boolean.And,h,set_in(z,lines));
  Theorem rectangleLaw=rectangle_member(a,b,z),box=logic_rewrite(topology_matched(logic_weaken(local,logic_and_right(logic_assume(h))),get_thm(rectangleLaw)->out),rectangleLaw);
  Theorem lineLaw=grid_lines_member(Y,z),line=logic_rewrite(topology_matched(logic_and_right(logic_assume(local)),get_thm(lineLaw)->out),lineLaw),cases=logic_and_right(line);
  ThmBody options=topology_application(get_thm(cases)->y,boolean.Or);Symbol conditions[]={options.x,options.y},coords[]={unary(re,z),unary(im,z)},intervals[]={a,b},grids[]={unary(boolean.P0,Y),unary(boolean.P1,Y)};Theorem branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol guard=term(boolean.And,local,conditions[i]);Theorem adjacent=logic_weaken(guard,i?logic_and_right(cells):logic_and_left(cells));
    Theorem parts=logic_rewrite(topology_matched(adjacent,term(next,intervals[i],grids[i])),topology_opened(next,intervals[i],grids[i])),all=logic_and_right(logic_and_right(logic_and_right(parts)));
    Theorem rule=fol_all_eliminate(all,coords[i]),excluded=logic_apply(rule,topology_matched(logic_and_right(logic_assume(guard)),topology_application(get_thm(rule)->y,boolean.Impl).x));
    Theorem bounds=logic_and_right(box),strict=logic_weaken(guard,i?logic_and_right(bounds):logic_and_left(bounds));Symbol forbidden=topology_application(get_thm(excluded)->y,boolean.Not).x;
    branches[i]=logic_contradiction(topology_matched(strict,forbidden),excluded,boolean.False);
  }
  Theorem no=topology_negate_after_contradiction(logic_or_cases(cases,branches[0],branches[1])),all=fol_all_intro(every,logic_curry(topology_matched(no,at.y)));
  Theorem result=walk_finish("grid-cell-lines-disjoint",logic_rewrite_reverse(all,def));cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

static Theorem grid_cell_edge_disjoint(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-cell-lines-disjoint"));
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-trace-lines"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol c=boolean.P0,e=boolean.P1,cell=require_grid_cell(topology_state),edge=require_grid_edge(topology_state),g=term(boolean.And,term(cell,c,Y),term(edge,e,Y)),inside=term(require_open_rectangle(topology_state),unary(boolean.P0,c),unary(boolean.P1,c)),trace=term(require_axis_trace(topology_state),unary(boolean.P0,e),unary(boolean.P1,e)),lines=unary(require_grid_lines(topology_state),Y);
  Theorem given=logic_assume(g),disjoint=topology_implication("grid-cell-lines-disjoint",c,Y,logic_and_left(given)),subset=topology_implication("grid-edge-trace-lines",e,Y,logic_and_right(given));
  Theorem law=set_disjoint_subset(inside,lines,trace);
  Theorem result=walk_finish("grid-cell-edge-disjoint",bool_implication_transitive(topology_matched(bool_implications_conjoin(disjoint,subset),get_thm(law)->x),law));cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
