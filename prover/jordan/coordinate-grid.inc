/* Coordinate images provide finite grids without choosing mesh sizes. */
static void coordinate_grid_scopes(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold extra[5]) {
  (void)fol_prove_unary(require_complex_real_part(topology_state));
  (void)fol_prove_unary(require_complex_imag_part(topology_state));
  topology_axis_scopes(folds,coordinates,axis);
  Symbol ops[]={require_coordinate_grid(topology_state),require_grid_vertex(topology_state),require_finite(topology_state),require_complex_real_part(topology_state),require_complex_imag_part(topology_state)};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
}
static void coordinate_grid_end(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold extra[5]) {
  for(int i=4;i>=0;--i)fol_fold_end(extra+i);
  topology_axis_end(folds,coordinates,axis);
}
static Theorem coordinate_grid_projection(Symbol points,unsigned side) {
  Symbol grid=require_coordinate_grid(topology_state),projection=side?boolean.P1:boolean.P0;
  Theorem def=topology_opened(grid,points,points);ThmBody pair=topology_application(get_thm(def)->f,boolean.Pair);
  return topology_chain(proof_diagonal_congruence(projection,def),fol_equal(unary(projection,get_thm(def)->f),side?pair.y:pair.x));
}
static Theorem coordinate_grid_finite(void) {
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-image"));
  FolFold folds[12],coordinates[8],axis[3],extra[5];coordinate_grid_scopes(folds,coordinates,axis,extra);
  Symbol finite=require_finite(topology_state),g=unary(finite,X);Theorem result[2];
  for(unsigned i=0;i<2;++i){Theorem shape=coordinate_grid_projection(X,i);ThmBody image=topology_application(get_thm(shape)->f,sets.Image);
    Theorem law=topology_cardinal_truth("finite-image",X,image.y);ThmBody arrow=topology_application(get_thm(law)->f,boolean.Impl);
    result[i]=logic_apply(logic_from_truth(g,law),topology_matched(logic_assume(g),arrow.x));
    result[i]=logic_rewrite_reverse(topology_matched(result[i],unary(finite,get_thm(shape)->f)),proof_diagonal_congruence(finite,shape));
  }
  Theorem answer=walk_finish("coordinate-grid-finite",bool_implications_conjoin(result[0],result[1]));coordinate_grid_end(folds,coordinates,axis,extra);return answer;
}
static Theorem coordinate_grid_real(void) {
  require_complex_theorem(topology_state,complex_challenge("cpx-real-valid"));require_complex_theorem(topology_state,complex_challenge("cpx-imag-valid"));require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold folds[12],coordinates[8],axis[3],extra[5];coordinate_grid_scopes(folds,coordinates,axis,extra);
  Symbol reals=require_real_set(topology_state),ops[]={require_complex_real_part(topology_state),require_complex_imag_part(topology_state)};Theorem results[2];
  for(unsigned i=0;i<2;++i){Theorem shape=coordinate_grid_projection(X,i);Symbol image=get_thm(shape)->f;ThmBody body=topology_application(image,sets.Image);Symbol z=set_subset_witness(image,reals),g=term(boolean.And,boolean.True,set_in(z,image));
    Theorem origin=logic_rewrite(logic_and_right(logic_assume(g)),set_image_membership(z,X,body.y));Symbol w=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);Symbol value=unary(ops[i],w);
    Theorem same=topology_matched(logic_and_right(origin),eq_value(z,value));
    Theorem typed=logic_from_truth(g,complex_truth(topology_state,i?"cpx-imag-valid":"cpx-real-valid",w,w));typed=logic_rewrite_reverse(typed,real_eq("real-set-membership",value,value));
    Theorem member=logic_eq_rewrite(typed,topology_guarded_argument(sets.In,logic_eq_symmetry(same),reals,false));
    Theorem subset=logic_close(set_subset_intro(image,reals,logic_curry(member)));
    results[i]=logic_from_truth(boolean.True,topology_chain(subset,proof_congruence(sets.Subset,proof_symm(shape),proof_refl(reals))));
  }
  Theorem answer=walk_finish("coordinate-grid-real",logic_close(bool_implications_conjoin(results[0],results[1])));coordinate_grid_end(folds,coordinates,axis,extra);return answer;
}
static Theorem coordinate_grid_member(void) {
  FolFold folds[12],coordinates[8],axis[3],extra[5];coordinate_grid_scopes(folds,coordinates,axis,extra);
  Symbol g=term(boolean.And,set_in(Y,X),set_in(Y,require_complex_set(topology_state))),ops[]={require_complex_real_part(topology_state),require_complex_imag_part(topology_state)};Theorem given=logic_assume(g),results[2];
  for(unsigned i=0;i<2;++i){Theorem shape=coordinate_grid_projection(X,i);ThmBody image=topology_application(get_thm(shape)->f,sets.Image);Symbol value=unary(ops[i],Y);Theorem law=set_image_membership(value,X,image.y);
    Theorem origin=fol_exists_intro(get_thm(law)->f,Y,bool_implications_conjoin(logic_and_left(given),logic_from_truth(g,proof_equation(eq_reflexive(value)))));
    results[i]=logic_rewrite_reverse(logic_rewrite_reverse(origin,law),proof_congruence(sets.In,proof_refl(value),shape));
  }
  Symbol grid=unary(require_coordinate_grid(topology_state),X);Theorem def=topology_opened(require_grid_vertex(topology_state),Y,grid),facts=bool_implications_conjoin(logic_and_right(given),bool_implications_conjoin(results[0],results[1]));
  Theorem answer=walk_finish("coordinate-grid-member",logic_rewrite_reverse(topology_matched(facts,get_thm(def)->f),def));coordinate_grid_end(folds,coordinates,axis,extra);return answer;
}

static Theorem coordinate_grid_contained(void) {
  FolFold folds[12],coordinates[8],axis[3],extra[5];coordinate_grid_scopes(folds,coordinates,axis,extra);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("coordinate-grid-contained")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Symbol ops[]={require_complex_real_part(topology_state),require_complex_imag_part(topology_state)},projections[]={boolean.P0,boolean.P1};Theorem results[2];
  for(unsigned i=0;i<2;++i){
    Theorem shape=coordinate_grid_projection(X,i);Symbol image=get_thm(shape)->f,target=unary(projections[i],Y);ThmBody body=topology_application(image,sets.Image);
    Symbol z=set_subset_witness(image,target),h=term(boolean.And,g,set_in(z,image));
    Theorem origin=logic_rewrite(logic_and_right(logic_assume(h)),set_image_membership(z,X,body.y));Symbol w=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
    Theorem rule=fol_all_eliminate(logic_weaken(h,logic_assume(g)),w),vertex=logic_apply(rule,topology_matched(logic_and_left(origin),topology_application(get_thm(rule)->y,boolean.Impl).x));
    Theorem def=topology_opened(require_grid_vertex(topology_state),w,Y),members=logic_and_right(logic_rewrite(topology_matched(vertex,get_thm(def)->out),def));
    Symbol value=unary(ops[i],w);Theorem same=topology_matched(logic_and_right(origin),eq_value(z,value));
    Theorem member=logic_eq_rewrite(topology_matched(i?logic_and_right(members):logic_and_left(members),set_in(value,target)),topology_guarded_argument(sets.In,logic_eq_symmetry(same),target,false));
    Theorem subset=set_subset_intro(image,target,logic_curry(member));
    results[i]=logic_rewrite(subset,proof_congruence(sets.Subset,proof_symm(shape),proof_refl(target)));
  }
  Theorem result=bool_implications_conjoin(results[0],results[1]);coordinate_grid_end(folds,coordinates,axis,extra);return result;
}
