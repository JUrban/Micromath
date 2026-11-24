static Theorem strict_unequal_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol lt=require_real_less(topology_state),le=require_real_le(topology_state),g=term(lt,a,b),h=term(boolean.And,g,eq_value(a,b));
  Theorem denied=logic_rewrite(logic_and_left(logic_assume(h)),topology_opened(lt,a,b));
  Theorem positive=logic_eq_rewrite(logic_from_truth(h,le_reflexive(a)),topology_guarded_argument(le,logic_and_right(logic_assume(h)),a,false));
  return topology_negate_after_contradiction(logic_contradiction(positive,denied,boolean.False));
}
Theorem topology_strict_unequal(Symbol a,Symbol b,Theorem order) {
  static const ProofRecipe r={.library=true,.name="topology strict order excludes equality.v2",.arity=2,.derive=strict_unequal_schema};
  Theorem law=proof_recipe_apply(&r,a,b,Y);return bool_implication_transitive(topology_matched(order,get_thm(law)->x),law);
}
static Theorem coordinate_edge_interior_point(bool vertical) {
  const char *covers=vertical?"vertical-segment-covers":"horizontal-segment-covers",*name=vertical?"vertical-edge-interior-point":"horizontal-edge-interior-point";
  require_topology_theorem(topology_state,jordan_challenge(covers));require_topology_theorem(topology_state,jordan_challenge("edge-interior-membership"));
  const char *deps[]={"cpx-pair-real","cpx-pair-imag"};for(unsigned i=0;i<2;++i)require_complex_theorem(topology_state,complex_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-le-linear"));require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],named[2],coords[2];edge_interior_scopes(folds,coordinates,axis,grid,named);
  Symbol a=boolean.P0,b=boolean.P1,c=unary(boolean.P0,Y),t=unary(boolean.P1,Y),pair=require_complex_pair(topology_state),moving=vertical?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),stationary=vertical?require_complex_real_part(topology_state):require_complex_imag_part(topology_state),segment=vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),image=require_curve_image(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge(name)->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x,values[]={a,b,t},points[3];
  Theorem given=logic_assume(g),types=logic_and_left(given),order=logic_and_right(given),type[3]={logic_and_left(logic_and_left(types)),logic_and_right(logic_and_left(types)),logic_and_right(logic_and_right(types))},fixedType=logic_and_left(logic_and_right(types)),varying[3],fixed[2];
  for(unsigned i=0;i<3;++i){
    Symbol x=vertical?c:values[i],y=vertical?values[i]:c;points[i]=term(pair,x,y);
    varying[i]=topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,vertical?"cpx-pair-imag":"cpx-pair-real",x,y)),real_fixed(values[i],type[i]));
    if(i<2)fixed[i]=topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,vertical?"cpx-pair-real":"cpx-pair-imag",x,y)),real_fixed(c,fixedType));
  }
  Theorem strict=topology_weak_strict(a,t,b,topology_strict_to_weak(a,t,logic_and_left(order)),logic_and_right(order)),condition;
  if(vertical)condition=topology_equal_chain(fixed[0],logic_eq_symmetry(fixed[1]));
  else {
    Theorem different=topology_strict_unequal(a,b,strict);
    Theorem same=topology_equal_chain(topology_guarded_argument(equality_axioms.Eq,varying[0],unary(moving,points[1]),false),topology_guarded_argument(equality_axioms.Eq,varying[1],a,true));
    condition=logic_eq_rewrite(different,fol_object_congruence(logic_eq_symmetry(same),unary(boolean.Not,context.Bvar0)));
  }
  Theorem selected=topology_axis_trace_selected(points[0],points[1],vertical,condition);
  Theorem pairEq=topology_equal_chain(topology_guarded_argument(boolean.Pair,varying[0],unary(moving,points[1]),false),topology_guarded_argument(boolean.Pair,varying[1],a,true));
  Symbol varyingPair=term(boolean.Pair,a,b);
  Theorem curveEq=topology_equal_chain(topology_guarded_argument(segment,pairEq,unary(stationary,points[0]),false),topology_guarded_argument(segment,fixed[0],varyingPair,true));
  selected=topology_equal_chain(selected,fol_object_congruence(curveEq,unary(image,context.Bvar0)));
  Theorem within=logic_rewrite_reverse(bool_implications_conjoin(type[2],bool_implications_conjoin(topology_strict_to_weak(a,t,logic_and_left(order)),topology_strict_to_weak(t,b,logic_and_right(order)))),topology_interval_member(t,a,b));
  Theorem member=topology_implication(covers,varyingPair,term(boolean.Pair,c,t),within);
  Theorem change=topology_guarded_argument(sets.In,logic_eq_symmetry(selected),points[2],true);
  member=logic_eq_rewrite(topology_matched(member,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  fol_prove_unary(moving);fol_prove_unary(stationary);fol_fold_begin(coords,moving);fol_fold_begin(coords+1,stationary);
  Theorem no[2];for(unsigned i=0;i<2;++i){
    Symbol h=term(boolean.And,g,eq_value(points[2],points[i]));Theorem equal=fol_object_congruence(logic_and_right(logic_assume(h)),unary(moving,context.Bvar0));
    equal=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(logic_weaken(h,varying[2])),equal),logic_weaken(h,varying[i]));
    Theorem different=i?topology_strict_unequal(t,b,logic_and_right(order)):logic_rewrite(topology_strict_unequal(a,t,logic_and_left(order)),proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,t)));
    no[i]=topology_negate_after_contradiction(logic_contradiction(equal,logic_weaken(h,different),boolean.False));
  }
  Symbol ends=term(sets.Upair,points[0],points[1]),atoms[]={eq_value(points[2],points[0]),eq_value(points[2],points[1])};
  Theorem absent=bool_implications_conjoin(no[0],no[1]);absent=logic_rewrite(absent,boolean_equation(get_thm(absent)->y,unary(boolean.Not,term(boolean.Or,atoms[0],atoms[1])),2,atoms));
  absent=logic_rewrite_reverse(absent,proof_diagonal_congruence(boolean.Not,set_upair_membership(points[2],points[0],points[1])));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(member,absent),edge_interior_member(term(boolean.Pair,points[0],points[1]),points[2]));
  (void)ends;fol_fold_end(coords+1);fol_fold_end(coords);edge_interior_end(folds,coordinates,axis,grid,named);return result;
}
static Theorem horizontal_edge_interior_point(void){return coordinate_edge_interior_point(false);}
static Theorem vertical_edge_interior_point(void){return coordinate_edge_interior_point(true);}

static Theorem closed_rectangle_coordinates_schema(Symbol horizontal,Symbol vertical,Symbol coordinates) {
  return rectangle_pair_coordinates(true,horizontal,vertical,coordinates);
}
static Theorem closed_rectangle_coordinates_at(Symbol horizontal,Symbol vertical,Symbol coordinates) {
  static const ProofRecipe r={.library=true,.name="topology closed rectangle pair coordinates.v2",.arity=3,.equation=true,.derive=closed_rectangle_coordinates_schema};
  return proof_recipe_apply(&r,horizontal,vertical,coordinates);
}
static Theorem closed_rectangle_coordinates(void) {
  const char *deps[]={"cpx-pair-valid","cpx-set-membership","cpx-pair-real","cpx-pair-imag"};
  for(unsigned i=0;i<4;++i)require_complex_theorem(topology_state,complex_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Theorem result=eq_introduce(closed_rectangle_coordinates_at(unary(boolean.P0,Y),unary(boolean.P1,Y),X));
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem common_side_witness(bool vertical) {
  const char *local=vertical?"vertical-edge-interior-point":"horizontal-edge-interior-point",*name=vertical?"vertical-common-side-witness":"horizontal-common-side-witness";
  require_topology_theorem(topology_state,jordan_challenge(local));require_topology_theorem(topology_state,jordan_challenge("closed-rectangle-coordinates"));
  require_real_theorem(topology_state,real_challenge("real-rational-density"));require_real_theorem(topology_state,real_challenge("real-normalize-valid"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],named[2],extra[2];edge_interior_scopes(folds,coordinates,axis,grid,named);fol_fold_begin(extra,require_closed_rectangle(topology_state));fol_fold_begin(extra+1,require_rational(topology_state));
  Symbol a=boolean.P0,b=unary(boolean.P0,boolean.P1),c=unary(boolean.P1,boolean.P1),d=unary(boolean.P0,Y),e=unary(boolean.P1,Y),lt=require_real_less(topology_state),pair=require_complex_pair(topology_state),challenge=definition_require(topology_state,&jordan_challenge(name)->recipe);
  ThmBody implication=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=implication.x;Theorem given=logic_assume(g),types=logic_and_left(given),order=logic_and_right(given),normalTypes=logic_and_left(types),varyingTypes=logic_and_right(logic_and_right(types)),normalOrder=logic_and_left(order);
  Theorem ex=real_use("real-rational-density",d,e,logic_and_right(order));Symbol w=fol_witness(get_thm(ex)->y,true),t=unary(require_to_real(topology_state),w);Theorem between=logic_and_right(fol_exists_eliminate(ex));
  Theorem lower=logic_rewrite_reverse(logic_and_left(between),comparison_second_normalized(lt,d,w)),upper=logic_rewrite_reverse(logic_and_right(between),lt_first_normalized(w,e)),typed=logic_from_truth(g,real_truth(topology_state,"real-normalize-valid",w,w));
  Symbol first=term(boolean.Pair,a,b),second=term(boolean.Pair,b,c),point=term(pair,vertical?b:t,vertical?t:b),pointCoords=term(boolean.Pair,vertical?b:t,vertical?t:b);
  Theorem interior=topology_implication(local,Y,term(boolean.Pair,b,t),bool_implications_conjoin(bool_implications_conjoin(varyingTypes,bool_implications_conjoin(logic_and_right(normalTypes),typed)),bool_implications_conjoin(lower,upper)));
  Theorem varying=bool_implications_conjoin(topology_strict_to_weak(d,t,lower),topology_strict_to_weak(t,e,upper)),normal[2],members[2];
  Theorem refl=logic_from_truth(g,le_reflexive(b));
  normal[0]=bool_implications_conjoin(topology_strict_to_weak(a,b,logic_and_left(normalOrder)),refl);
  normal[1]=bool_implications_conjoin(refl,topology_strict_to_weak(b,c,logic_and_right(normalOrder)));
  Symbol spans[]={first,second};
  for(unsigned i=0;i<2;++i){
    Theorem law=closed_rectangle_coordinates_at(vertical?spans[i]:Y,vertical?Y:spans[i],pointCoords);
    members[i]=logic_rewrite_reverse(bool_implications_conjoin(vertical?normal[i]:varying,vertical?varying:normal[i]),law);
  }
  Theorem result=fol_exists_intro(implication.y,point,bool_implications_conjoin(bool_implications_conjoin(members[0],members[1]),interior));
  fol_fold_end(extra+1);fol_fold_end(extra);edge_interior_end(folds,coordinates,axis,grid,named);return result;
}
static Theorem horizontal_common_side_witness(void){return common_side_witness(false);}
static Theorem vertical_common_side_witness(void){return common_side_witness(true);}

/* Consecutive-coordinate premises produce both cells, their common edge,
 * and a common-side point. No boundary witness remains in the hypothesis. */
static Theorem grid_cell_crossing(bool vertical) {
  const char *witnessName=vertical?"vertical-common-side-witness":"horizontal-common-side-witness",*edgeName=vertical?"vertical-grid-edge":"horizontal-grid-edge",*name=vertical?"vertical-grid-cell-crossing":"horizontal-grid-cell-crossing";
  const char *deps[]={witnessName,edgeName,"grid-cells-unused-edge-component","omitted-edge-polygon-complement"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],named[2],extra[7];edge_interior_scopes(folds,coordinates,axis,grid,named);
  Symbol polygon=require_grid_polygon(topology_state),trace=require_polygon_trace(topology_state),omit=require_polygon_omits_edge(topology_state),comp=require_plane_complement(topology_state),closed=require_closed_rectangle(topology_state),component=require_path_component(topology_state),cell=require_grid_cell(topology_state),ops[]={polygon,trace,omit,comp,closed,component,cell};
  for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol triple=boolean.P0,span=boolean.P1,a=unary(boolean.P0,triple),b=unary(boolean.P0,unary(boolean.P1,triple)),c=unary(boolean.P1,unary(boolean.P1,triple)),d=unary(boolean.P0,span),e=unary(boolean.P1,span),mesh=unary(boolean.P0,Y),w=unary(boolean.P1,Y),normal=unary(vertical?boolean.P0:boolean.P1,mesh),varying=unary(vertical?boolean.P1:boolean.P0,mesh),left=term(boolean.Pair,a,b),right=term(boolean.Pair,b,c),next=require_next_coordinate(topology_state);
  Symbol pair=require_complex_pair(topology_state),edge=term(boolean.Pair,term(pair,vertical?b:d,vertical?d:b),term(pair,vertical?b:e,vertical?e:b)),outside=unary(comp,unary(trace,w)),challenge=definition_require(topology_state,&jordan_challenge(name)->recipe);
  ThmBody implication=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=implication.x;Theorem given=logic_assume(g),conditions=logic_and_left(given),rest=logic_and_right(given),normals=logic_and_left(conditions),nexts[]={logic_and_left(normals),logic_and_right(normals),logic_and_right(conditions)},details[3],types[3],order[3];Symbol spans[]={left,right,span};
  for(unsigned i=0;i<3;++i){details[i]=logic_rewrite(nexts[i],topology_opened(next,spans[i],i==2?varying:normal));types[i]=logic_and_left(details[i]);order[i]=logic_and_left(logic_and_right(logic_and_right(details[i])));}
  Theorem witnessPremise=bool_implications_conjoin(bool_implications_conjoin(types[0],bool_implications_conjoin(logic_and_right(types[1]),types[2])),bool_implications_conjoin(bool_implications_conjoin(order[0],order[1]),order[2]));
  Theorem ex=topology_implication(witnessName,triple,span,witnessPremise);Symbol p=fol_witness(get_thm(ex)->y,true);Theorem point=fol_exists_eliminate(ex);
  Symbol endpointSpan=term(boolean.Pair,d,e);
  Theorem nextCanonical=logic_rewrite(nexts[2],topology_chain(topology_opened(next,span,varying),proof_symm(topology_opened(next,endpointSpan,varying))));
  Theorem neighborDef=topology_opened(require_grid_neighbor(topology_state),endpointSpan,varying);ThmBody choices=topology_application(get_thm(neighborDef)->f,boolean.Or);
  Theorem neighbor=logic_rewrite_reverse(logic_or_intro(topology_matched(nextCanonical,choices.x),choices.y,false),neighborDef);
  Theorem fixedMember=logic_and_right(logic_and_left(logic_and_right(details[0])));
  Theorem gridEdge=topology_implication(edgeName,span,term(boolean.Pair,b,mesh),bool_implications_conjoin(neighbor,bool_implications_conjoin(logic_and_right(types[0]),fixedMember)));
  Theorem cells[2];Symbol cellNodes[2];for(unsigned i=0;i<2;++i){
    cellNodes[i]=term(boolean.Pair,vertical?spans[i]:span,vertical?span:spans[i]);Theorem def=topology_opened(cell,cellNodes[i],mesh);
    cells[i]=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(vertical?nexts[i]:nexts[2],vertical?nexts[2]:nexts[i]),get_thm(def)->f),def);
  }
  Theorem unused=bool_implications_conjoin(gridEdge,logic_and_right(rest)),shapes=bool_implications_conjoin(bool_implications_conjoin(cells[0],cells[1]),logic_and_left(rest));
  Symbol packed=term(boolean.Pair,term(boolean.Pair,cellNodes[0],cellNodes[1]),w),data=term(boolean.Pair,mesh,term(boolean.Pair,edge,p));
  Theorem inclusion=topology_implication("grid-cells-unused-edge-component",packed,data,bool_implications_conjoin(shapes,bool_implications_conjoin(unused,point)));
  Theorem inside=topology_implication("omitted-edge-polygon-complement",w,term(boolean.Pair,edge,mesh),bool_implications_conjoin(logic_and_left(rest),unused));
  Symbol edgeInterior=unary(require_grid_edge_interior(topology_state),edge);
  Theorem member=topology_subset_member(p,edgeInterior,outside,topology_matched(inside,set_subset(edgeInterior,outside)),topology_matched(logic_and_right(point),set_in(p,edgeInterior)));
  Theorem result=fol_exists_intro(implication.y,p,bool_implications_conjoin(member,inclusion));
  for(int i=6;i>=0;--i)fol_fold_end(extra+i);
  edge_interior_end(folds,coordinates,axis,grid,named);return result;
}
static Theorem horizontal_grid_cell_crossing(void){return grid_cell_crossing(false);}
static Theorem vertical_grid_cell_crossing(void){return grid_cell_crossing(true);}

static Theorem cell_points_joined(bool vertical) {
  const char *crossing=vertical?"vertical-grid-cell-crossing":"horizontal-grid-cell-crossing",*name=vertical?"vertical-cell-points-joined":"horizontal-cell-points-joined";
  const char *deps[]={crossing,"grid-cell-point-member","path-component-members-joined"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol point=require_grid_cell_point(topology_state),polygon=require_grid_polygon(topology_state),trace=require_polygon_trace(topology_state),comp=require_plane_complement(topology_state),component=require_path_component(topology_state),joined=require_path_joined(topology_state),omit=require_polygon_omits_edge(topology_state),ops[]={point,polygon,trace,comp,component,joined,omit};
  fol_prove_unary(point);for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(named+i,ops[i]);}
  Symbol triple=boolean.P0,span=boolean.P1,a=unary(boolean.P0,triple),b=unary(boolean.P0,unary(boolean.P1,triple)),c=unary(boolean.P1,unary(boolean.P1,triple));
  Symbol intervals[]={term(boolean.Pair,a,b),term(boolean.Pair,b,c)},mesh=unary(boolean.P0,Y),outside=unary(comp,unary(trace,unary(boolean.P1,Y)));
  Symbol challenge=definition_require(topology_state,&jordan_challenge(name)->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),conditions=logic_and_left(given),normal=logic_and_left(conditions),nexts[]={logic_and_left(normal),logic_and_right(normal)},shared=logic_and_right(conditions);
  Theorem ex=topology_implication(crossing,X,Y,given);Symbol p=fol_witness(get_thm(ex)->y,true);Theorem facts=fol_exists_eliminate(ex),inclusion=logic_and_right(facts);Symbol target=term(component,p,outside),inside[2],points[2];Theorem members[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=vertical?intervals[i]:span,v=vertical?span:intervals[i],cell=term(boolean.Pair,h,v);Theorem def=topology_opened(require_grid_cell(topology_state),cell,mesh);
    Theorem valid=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(vertical?nexts[i]:shared,vertical?shared:nexts[i]),get_thm(def)->f),def);
    inside[i]=term(require_open_rectangle(topology_state),h,v);points[i]=unary(point,cell);
    members[i]=topology_implication("grid-cell-point-member",cell,mesh,valid);
    members[i]=topology_matched(members[i],set_in(points[i],inside[i]));
  }
  Symbol united=set_union2(inside[0],inside[1]);inclusion=topology_matched(inclusion,set_subset(united,target));
  for(unsigned i=0;i<2;++i){
    Theorem either=logic_or_intro(members[i],set_in(points[i],inside[1-i]),i);
    Theorem member=logic_rewrite_reverse(either,set_union2_membership(points[i],inside[0],inside[1]));
    members[i]=topology_subset_member(points[i],united,target,inclusion,member);
  }
  Theorem result=topology_implication("path-component-members-joined",term(boolean.Pair,points[0],points[1]),term(boolean.Pair,p,outside),bool_implications_conjoin(members[0],members[1]));
  result=walk_finish(name,result);for(int i=6;i>=0;--i)fol_fold_end(named+i);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem horizontal_cell_points_joined(void){return cell_points_joined(false);}
static Theorem vertical_cell_points_joined(void){return cell_points_joined(true);}
