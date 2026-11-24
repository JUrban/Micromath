/* Prepare the finite-family union instance, rather than repeat an induction. */
static Theorem finite_sets_union(Symbol family,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol finite=require_finite(topology_state),predicate=unary(finite,context.Bvar0),every=quant_all_implies(set_in(context.Bvar0,ctx_lift(family)),predicate),g=term(boolean.And,unary(finite,family),every);
  FolFold fold;proof_recipes_add_constructor(finite);fol_fold_begin(&fold,finite);
  Theorem law=topology_cardinal_truth("finite-union-closure",family,predicate);ThmBody arrow=topology_application(get_thm(law)->f,boolean.Impl),premise=topology_application(arrow.x,boolean.And),rest=topology_application(premise.y,boolean.And),tail=topology_application(rest.y,boolean.And);
  Theorem empty=logic_from_truth(g,topology_cardinal_truth("finite-empty",X,Y)),evaluation=topology_chain(ite_round_definition(ctx_let(boolean.False,predicate)),fol_evaluate(boolean.False,predicate));empty=logic_rewrite_reverse(topology_matched(empty,get_thm(evaluation)->f),evaluation);
  Symbol pair=fol_witness(tail.x,false),a=unary(boolean.P0,pair),b=unary(boolean.P1,pair),both=term(boolean.And,unary(finite,a),unary(finite,b)),h=term(boolean.And,g,both);
  Theorem unionLaw=topology_cardinal_truth("finite-union",a,b);ThmBody unionArrow=topology_application(get_thm(unionLaw)->f,boolean.Impl);
  Theorem closure=logic_apply(logic_from_truth(h,unionLaw),topology_matched(logic_and_right(logic_assume(h)),unionArrow.x));closure=fol_all_intro(tail.x,logic_curry(closure));
  Theorem given=logic_assume(g),facts=bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(empty,bool_implications_conjoin(closure,logic_and_right(given))));
  Theorem result=logic_apply(logic_from_truth(g,law),topology_matched(facts,arrow.x));evaluation=topology_chain(ite_round_definition(ctx_let(set_bigunion(family),predicate)),fol_evaluate(set_bigunion(family),predicate));result=logic_rewrite(result,evaluation);fol_fold_end(&fold);return result;
}
static Theorem walk_family_vertices_finite(void) {
  const char *cardDeps[]={"finite-image","finite-union-closure","finite-empty","finite-union"};for(unsigned i=0;i<4;++i)require_cardinal_theorem(topology_state,cardinal_challenge(cardDeps[i]));
  require_topology_theorem(topology_state,jordan_challenge("walk-vertices-finite"));
  const ProofRecipe recipe={.library=true,.name="finite union of finite sets.v2",.arity=1,.derive=finite_sets_union};(void)proof_recipe_apply(&recipe,X,Y,Y);
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[3];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol finite=require_finite(topology_state),op=require_walk_family_vertices(topology_state),range=require_function_image(topology_state),ops[]={finite,op,range};for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol challenge=definition_require(topology_state,&jordan_challenge("walk-family-vertices-finite")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;Theorem given=logic_assume(g),def=topology_opened(op,X,X);ThmBody indexed=topology_application(get_thm(def)->f,sets.Iunion);
  Symbol family=set_image(X,indexed.y);Theorem law=proof_recipe_apply(&recipe,family,Y,Y);Symbol every=topology_application(get_thm(law)->x,boolean.And).y,z=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(z,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem origin=logic_rewrite(topology_matched(logic_and_right(logic_assume(h)),set_in(z,family)),set_image_membership(z,X,indexed.y));Symbol w=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);origin=topology_matched(origin,term(boolean.And,set_in(w,X),eq_value(z,unary(range,w))));
  Theorem valid=logic_apply(fol_all_eliminate(logic_weaken(h,logic_and_right(given)),w),logic_and_left(origin));Theorem fin=topology_implication("walk-vertices-finite",w,w,valid);
  fin=logic_eq_rewrite(topology_matched(fin,unary(finite,unary(range,w))),fol_predicate_congruence(logic_eq_symmetry(logic_and_right(origin)),unary(finite,context.Bvar0)));
  Theorem all=fol_all_intro(every,logic_curry(topology_matched(fin,at.y))),imageLaw=topology_cardinal_truth("finite-image",X,indexed.y);ThmBody imageArrow=topology_application(get_thm(imageLaw)->f,boolean.Impl);
  Theorem finiteFamily=logic_apply(logic_from_truth(g,imageLaw),topology_matched(logic_and_left(given),imageArrow.x));
  Theorem result=bool_implication_transitive(topology_matched(bool_implications_conjoin(finiteFamily,all),get_thm(law)->x),law);
  Theorem shape=topology_chain(set_bigunion_image(X,indexed.y),proof_symm(def));result=logic_rewrite(result,proof_diagonal_congruence(finite,shape));result=walk_finish("walk-family-vertices-finite",result);
  for(int i=2;i>=0;--i)fol_fold_end(extra+i);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
static Theorem walk_family_vertices_member(void) {
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[2];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol op=require_walk_family_vertices(topology_state),rangeOp=require_function_image(topology_state),ops[]={op,rangeOp};for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol target=unary(op,X),range=unary(rangeOp,Y),g=set_in(Y,X),z=set_subset_witness(range,target),h=term(boolean.And,g,set_in(z,range));Theorem def=topology_opened(op,X,X);ThmBody indexed=topology_application(get_thm(def)->f,sets.Iunion);
  Theorem law=set_iunion_membership(z,X,indexed.y),origin=fol_exists_intro(get_thm(law)->f,Y,logic_assume(h));
  Theorem member=logic_rewrite_reverse(logic_rewrite_reverse(origin,law),proof_congruence(sets.In,proof_refl(z),def));
  Theorem result=walk_finish("walk-family-vertices-member",set_subset_intro(range,target,logic_curry(member)));
  for(int i=1;i>=0;--i)fol_fold_end(extra+i);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
static Theorem walk_family_grid_refinement(void) {
  const char *deps[]={"walk-family-vertices-finite","walk-family-vertices-member","coordinate-grid-finite","coordinate-grid-real","coordinate-grid-member","walk-vertex-range","finite-walk-grid-refinement"};for(unsigned i=0;i<7;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[4];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol op=require_walk_family_vertices(topology_state),gridOp=require_coordinate_grid(topology_state),vertex=require_grid_vertex(topology_state),rangeOp=require_function_image(topology_state),ops[]={op,gridOp,vertex,rangeOp};for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol challenge=definition_require(topology_state,&jordan_challenge("walk-family-grid-refinement")->recipe);ThmBody goal=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=goal.x,every=goal.y,w=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(w,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x),points=unary(op,X),grid=unary(gridOp,points);
  Theorem given=logic_assume(g),finitePoints=topology_implication("walk-family-vertices-finite",X,X,given),finiteGrid=topology_implication("coordinate-grid-finite",points,points,finitePoints),realGrid=logic_from_truth(g,topology_truth("coordinate-grid-real",points,points));
  Theorem member=topology_matched(logic_and_right(logic_assume(h)),set_in(w,X)),valid=logic_apply(fol_all_eliminate(logic_weaken(h,logic_and_right(given)),w),member),included=topology_implication("walk-family-vertices-member",X,w,member);
  Symbol validOp=require_rectilinear_walk(topology_state),n=topology_walk_count(w),graph=(w),range=unary(rangeOp,graph),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state);
  Theorem detail=fol_rewrite(topology_matched(valid,unary(validOp,w)),topology_walk_structure(w)),natural=logic_and_left(detail),typedRange=logic_and_left(logic_and_right(logic_and_right(logic_and_right(detail))));
  Theorem refineLaw=topology_truth("finite-walk-grid-refinement",w,grid);ThmBody implication=topology_application(get_thm(refineLaw)->f,boolean.Impl),premise=topology_application(implication.x,boolean.And),rest=topology_application(premise.y,boolean.And),tail=topology_application(rest.y,boolean.And);Symbol vertices=tail.y,k=fol_witness(vertices,false);ThmBody vat=topology_application(get_thm(fol_evaluate(k,fol_body(vertices,false)))->f,boolean.Impl);Symbol local=term(boolean.And,h,vat.x);
  Theorem bound=topology_matched(logic_and_right(logic_assume(local)),set_in(k,unary(next,n)));bound=logic_eq_rewrite(bound,topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,logic_weaken(local,natural)),k,true));
  Symbol value=term(apply,graph,k);Theorem inRange=topology_implication("walk-vertex-range",w,k,bool_implications_conjoin(logic_weaken(local,valid),bound));inRange=topology_matched(inRange,set_in(value,range));
  Theorem typed=topology_subset_member(value,range,require_complex_set(topology_state),topology_matched(logic_weaken(local,typedRange),set_subset(range,require_complex_set(topology_state))),inRange),inPoints=topology_subset_member(value,range,points,topology_matched(logic_weaken(local,included),set_subset(range,points)),inRange);
  Theorem point=topology_implication("coordinate-grid-member",points,value,bool_implications_conjoin(inPoints,typed));Theorem allVertices=fol_all_intro(vertices,logic_curry(topology_matched(point,vat.y)));
  Theorem assumptions=bool_implications_conjoin(logic_weaken(h,finiteGrid),bool_implications_conjoin(logic_weaken(h,realGrid),bool_implications_conjoin(valid,allVertices)));
  Theorem result=logic_apply(logic_from_truth(h,refineLaw),topology_matched(assumptions,implication.x));result=fol_all_intro(every,logic_curry(topology_matched(result,at.y)));result=walk_finish("walk-family-grid-refinement",result);
  for(int i=3;i>=0;--i)fol_fold_end(extra+i);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
