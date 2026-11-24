/* Finite coordinate brackets cover grid lines and vertices as well as interiors. */
static Theorem finite_grid_cell_cover(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-grid-bracket"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7],finiteFold;cell_scopes(folds,coordinates,axis,grid,extra);cell_coverage_scopes(named);fol_fold_begin(&finiteFold,require_finite(topology_state));
  Symbol mesh=unary(boolean.P0,Y),p=unary(boolean.P1,Y),spans[]={boolean.P0,boolean.P1},sets[]={unary(boolean.P0,mesh),unary(boolean.P1,mesh)};
  Symbol challenge=definition_require(topology_state,&jordan_challenge("finite-grid-cell-cover")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem given=logic_assume(g),box=logic_and_left(given),rectangleLaw=rectangle_member(spans[0],spans[1],p);
  Theorem member=logic_rewrite(topology_matched(logic_and_right(given),get_thm(rectangleLaw)->out),rectangleLaw),bounds=logic_and_right(member),adjacent[2],sides[2];Symbol chosen[2];
  for(unsigned i=0;i<2;++i){
    Symbol coordinate=unary(i?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),p),a=unary(boolean.P0,spans[i]);
    Theorem spec=i?logic_and_right(box):logic_and_left(box),rest=logic_and_right(spec),interval=i?logic_and_right(bounds):logic_and_left(bounds);
    Theorem lower=topology_strict_to_weak(a,coordinate,logic_and_left(interval));
    Theorem premise=bool_implications_conjoin(logic_and_left(spec),bool_implications_conjoin(logic_and_left(rest),bool_implications_conjoin(logic_and_right(rest),bool_implications_conjoin(lower,logic_and_right(interval)))));
    Theorem ex=topology_implication("finite-grid-bracket",spans[i],term(boolean.Pair,sets[i],coordinate),premise);
    chosen[i]=fol_witness(get_thm(ex)->y,true);Theorem selected=fol_exists_eliminate(ex);adjacent[i]=logic_and_left(selected);Theorem bracketing=logic_and_right(selected);
    sides[i]=bool_implications_conjoin(logic_and_left(bracketing),topology_strict_to_weak(coordinate,unary(boolean.P1,chosen[i]),logic_and_right(bracketing)));
  }
  Symbol cell=term(boolean.Pair,chosen[0],chosen[1]);
  Theorem definition=topology_opened(require_grid_cell(topology_state),cell,mesh);
  Theorem valid=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(adjacent[0],adjacent[1]),get_thm(definition)->f),definition);
  Theorem inside=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(member),bool_implications_conjoin(sides[0],sides[1])),closed_rectangle_member(chosen[0],chosen[1],p));
  Theorem result=fol_exists_intro(law.y,cell,bool_implications_conjoin(valid,inside));
  fol_fold_end(&finiteFold);cell_coverage_end(named);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem finite_grid_component_cover(void) {
  const char *deps[]={"finite-grid-cell-cover","grid-cell-boundary-joined","path-component-equal"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7],finiteFold;cell_scopes(folds,coordinates,axis,grid,extra);cell_coverage_scopes(named);fol_fold_begin(&finiteFold,require_finite(topology_state));
  Symbol rectangle=boolean.P0,w=boolean.P1,p=unary(boolean.P1,Y),outside=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),w));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("finite-grid-component-cover")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem given=logic_assume(g),shape=logic_and_left(given),polygon=logic_and_left(logic_and_right(given)),outsideMember=logic_and_right(logic_and_right(given));
  Theorem ex=topology_implication("finite-grid-cell-cover",rectangle,Y,shape);Symbol cell=fol_witness(get_thm(ex)->y,true);Theorem selected=fol_exists_eliminate(ex),valid=logic_and_left(selected);
  Theorem joined=topology_implication("grid-cell-boundary-joined",term(boolean.Pair,cell,w),Y,bool_implications_conjoin(bool_implications_conjoin(valid,polygon),bool_implications_conjoin(logic_and_right(selected),outsideMember)));
  Theorem equal=topology_implication("path-component-equal",term(boolean.Pair,p,unary(require_grid_cell_point(topology_state),cell)),outside,joined);
  Theorem result=fol_exists_intro(law.y,cell,bool_implications_conjoin(valid,equal));
  fol_fold_end(&finiteFold);cell_coverage_end(named);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

static Theorem grid_cells_member_schema(Symbol point,Symbol mesh,Symbol unused) {
  (void)unused;FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Theorem def=topology_opened(require_grid_cells(topology_state),mesh,mesh);ThmBody selection=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem result=topology_chain(proof_congruence(sets.In,proof_refl(point),def),set_select_membership(point,selection.x,selection.y));
  result=topology_chain(result,proof_congruence(boolean.And,proof_refl(set_in(point,selection.x)),fol_evaluate(point,selection.y)));
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem grid_cells_member(Symbol point,Symbol mesh) {
  static const ProofRecipe r={.library=true,.name="geometry grid cells membership.v2",.arity=2,.equation=true,.derive=grid_cells_member_schema};
  return proof_recipe_apply(&r,point,mesh,Y);
}
static Theorem grid_cells_membership(void) {return eq_introduce(grid_cells_member(Y,X));}
static Theorem grid_cells_valid(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-cells-membership"));
  Symbol cells=unary(require_grid_cells(topology_state),X),g=set_in(Y,cells);
  return logic_and_right(logic_rewrite(logic_assume(g),grid_cells_member(Y,X)));
}
static Theorem grid_cells_finite(void) {
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-product"));require_cardinal_theorem(topology_state,cardinal_challenge("finite-subset"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],finiteFold;cell_scopes(folds,coordinates,axis,grid,extra);Symbol finite=require_finite(topology_state);fol_fold_begin(&finiteFold,finite);
  Symbol product=definition_symbol(topology_state,"set.CartProd"),a=boolean.P0,b=boolean.P1,g=term(boolean.And,unary(finite,a),unary(finite,b)),rows[2];Theorem fin[2],given=logic_assume(g);
  Symbol axes[]={a,b};for(unsigned i=0;i<2;++i){
    rows[i]=term(product,axes[i],axes[i]);Theorem premise=i?logic_and_right(given):logic_and_left(given);
    Theorem law=logic_from_truth(g,topology_cardinal_truth("finite-product",axes[i],axes[i]));
    fin[i]=logic_and_left(logic_apply(law,topology_matched(bool_implications_conjoin(premise,premise),topology_application(get_thm(law)->y,boolean.Impl).x)));
  }
  Symbol records=term(product,rows[0],rows[1]),cells=unary(require_grid_cells(topology_state),X);
  Theorem law=logic_from_truth(g,topology_cardinal_truth("finite-product",rows[0],rows[1]));
  Theorem allFinite=logic_and_left(logic_apply(law,topology_matched(bool_implications_conjoin(fin[0],fin[1]),topology_application(get_thm(law)->y,boolean.Impl).x)));
  Theorem def=topology_opened(require_grid_cells(topology_state),X,X);ThmBody selection=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem inclusion=topology_chain(proof_equation(set_select_subset(selection.x,selection.y)),proof_congruence(sets.Subset,proof_symm(def),proof_refl(selection.x)));
  Theorem premise=bool_implications_conjoin(allFinite,topology_matched(logic_from_truth(g,inclusion),set_subset(cells,records)));
  Theorem subsetLaw=logic_from_truth(g,topology_cardinal_truth("finite-subset",cells,records));
  Theorem result=logic_apply(subsetLaw,topology_matched(premise,topology_application(get_thm(subsetLaw)->y,boolean.Impl).x));
  fol_fold_end(&finiteFold);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

static Theorem grid_cell_record_validity(void) {
  Symbol cell=require_grid_cell(topology_state);Theorem def=topology_opened(require_grid_cell_record(topology_state),X,X);Symbol record=get_thm(def)->f;
  Theorem left=topology_opened(cell,record,Y),right=topology_opened(cell,X,Y);
  Theorem equal=topology_chain(topology_chain(left,fol_equal(get_thm(left)->f,get_thm(right)->f)),proof_symm(right));
  return eq_introduce(topology_chain(proof_congruence(cell,def,proof_refl(Y)),equal));
}
static Theorem grid_cell_record_geometry(void) {
  Symbol closed=require_closed_rectangle(topology_state),point=require_grid_cell_point(topology_state);Theorem def=topology_opened(require_grid_cell_record(topology_state),X,X);Symbol record=get_thm(def)->f;
  Theorem left=topology_opened(closed,unary(boolean.P0,record),unary(boolean.P1,record)),right=topology_opened(closed,boolean.P0,boolean.P1);
  Theorem equal=topology_chain(topology_chain(left,fol_equal(get_thm(left)->f,get_thm(right)->f)),proof_symm(right));
  Theorem rectangle=eq_introduce(topology_chain(proof_congruence(closed,proof_diagonal_congruence(boolean.P0,def),proof_diagonal_congruence(boolean.P1,def)),equal));
  Symbol open=require_open_rectangle(topology_state);
  left=topology_opened(open,unary(boolean.P0,record),unary(boolean.P1,record));right=topology_opened(open,boolean.P0,boolean.P1);
  Theorem inside=topology_chain(topology_chain(left,fol_equal(get_thm(left)->f,get_thm(right)->f)),proof_symm(right));
  Theorem predicate=proof_congruence(sets.In,proof_refl(context.Bvar0),proof_diagonal_congruence(context.Lift,inside));
  equal=topology_chain(topology_chain(topology_opened(point,record,record),proof_diagonal_congruence(quantifiers.Choice,predicate)),proof_symm(topology_opened(point,X,X)));
  Theorem representative=eq_introduce(topology_chain(proof_diagonal_congruence(point,def),equal));
  return logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,proof_equation(rectangle)),logic_from_truth(boolean.True,proof_equation(representative))));
}
static Theorem pair_product_member(Symbol a,Symbol b,Symbol first,Symbol second,Theorem am,Theorem bm) {
  Symbol g=get_thm(am)->x,pair=term(boolean.Pair,a,b),shape=term(boolean.Pair,unary(boolean.P0,pair),unary(boolean.P1,pair));
  Theorem eq=topology_exact_under(g,fol_equal(pair,shape));
  Theorem law=set_product_membership(pair,first,second),body=bool_implications_conjoin(eq,bool_implications_conjoin(am,bm));
  return logic_rewrite_reverse(topology_matched(body,get_thm(law)->f),law);
}
static Theorem grid_cell_record_member(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-cell-record-validity"));require_topology_theorem(topology_state,jordan_challenge("grid-cells-membership"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol cell=require_grid_cell(topology_state),next=require_next_coordinate(topology_state),g=term(cell,X,Y),spans[]={boolean.P0,boolean.P1},axisSets[]={unary(boolean.P0,Y),unary(boolean.P1,Y)},records[2],products[2],product=definition_symbol(topology_state,"set.CartProd");Theorem members[2];
  Theorem given=logic_assume(g),parts=logic_rewrite(given,topology_opened(cell,X,Y));
  for(unsigned i=0;i<2;++i){
    Theorem spec=logic_rewrite(i?logic_and_right(parts):logic_and_left(parts),topology_opened(next,spans[i],axisSets[i]));
    Theorem ends=logic_and_left(logic_and_right(spec));Symbol a=unary(boolean.P0,spans[i]),b=unary(boolean.P1,spans[i]);
    records[i]=term(boolean.Pair,a,b);products[i]=term(product,axisSets[i],axisSets[i]);
    members[i]=pair_product_member(a,b,axisSets[i],axisSets[i],logic_and_left(ends),logic_and_right(ends));
  }
  Theorem member=pair_product_member(records[0],records[1],products[0],products[1],members[0],members[1]);
  Symbol record=unary(require_grid_cell_record(topology_state),X);Theorem definition=topology_opened(require_grid_cell_record(topology_state),X,X);
  member=logic_rewrite(member,proof_congruence(sets.In,proof_symm(definition),proof_refl(term(product,products[0],products[1]))));
  Theorem validity=logic_from_truth(g,topology_truth("grid-cell-record-validity",X,Y));
  Theorem valid=logic_eq_rewrite(given,logic_eq_symmetry(validity));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(member,valid),grid_cells_member(record,Y));
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

static Theorem finite_grid_set_cover_common(bool components) {
  const char *source=components?"finite-grid-component-cover":"finite-grid-cell-cover",*target=components?"finite-grid-set-component-cover":"finite-grid-set-cover";
  require_topology_theorem(topology_state,jordan_challenge(source));require_topology_theorem(topology_state,jordan_challenge("grid-cell-record-member"));require_topology_theorem(topology_state,jordan_challenge("grid-cell-record-geometry"));
  fol_prove_unary(require_grid_cells(topology_state));fol_prove_unary(require_grid_cell_record(topology_state));
  FolFold cellsFold;fol_fold_begin(&cellsFold,require_grid_cells(topology_state));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7],finiteFold;cell_scopes(folds,coordinates,axis,grid,extra);cell_coverage_scopes(named);fol_fold_begin(&finiteFold,require_finite(topology_state));
  Symbol challenge=definition_require(topology_state,&jordan_challenge(target)->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x,mesh=unary(boolean.P0,Y),p=unary(boolean.P1,Y);
  Theorem ex=topology_implication(source,X,Y,logic_assume(g));Symbol cell=fol_witness(get_thm(ex)->y,true),record=unary(require_grid_cell_record(topology_state),cell);Theorem selected=fol_exists_eliminate(ex),valid=logic_and_left(selected),fact=logic_and_right(selected);
  Theorem member=topology_implication("grid-cell-record-member",cell,mesh,valid),geometry=logic_from_truth(g,topology_truth("grid-cell-record-geometry",cell,cell));
  if(components){
    Symbol outside=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),boolean.P1));
    Theorem change=topology_guarded_argument(require_path_component(topology_state),logic_eq_symmetry(logic_and_right(geometry)),outside,false);
    fact=topology_equal_chain(fact,change);
  }else{
    Theorem change=topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_left(geometry)),p,true);
    fact=logic_eq_rewrite(topology_matched(fact,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  }
  Theorem result=fol_exists_intro(law.y,record,bool_implications_conjoin(member,fact));
  fol_fold_end(&finiteFold);cell_coverage_end(named);cell_end_scopes(folds,coordinates,axis,grid,extra);fol_fold_end(&cellsFold);return result;
}
static Theorem finite_grid_set_cover(void){return finite_grid_set_cover_common(false);}
static Theorem finite_grid_set_component_cover(void){return finite_grid_set_cover_common(true);}
