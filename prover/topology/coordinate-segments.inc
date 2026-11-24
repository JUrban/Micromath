/* All graph and arithmetic representations remain behind named interfaces. */
void topology_coordinate_segment_scopes(FolFold folds[12],FolFold extra[8]) {
  topology_uniform_scopes(folds);
  Symbol ops[]={require_horizontal_curve(topology_state),require_vertical_curve(topology_state),require_horizontal_segment(topology_state),require_vertical_segment(topology_state),require_segment_parameter(topology_state),require_compose_curve(topology_state),require_complex_pair(topology_state),require_real_continuous(topology_state)};
  for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
}
void topology_coordinate_segment_end(FolFold folds[12],FolFold extra[8]) {
  for(int i=7;i>=0;--i)fol_fold_end(extra+i);
  topology_uniform_end(folds);
}
static Theorem real_continuous_value(void) {
  FolFold folds[12],extra[8];topology_coordinate_segment_scopes(folds,extra);
  Symbol rr=require_real_continuous(topology_state),g=term(boolean.And,unary(rr,X),unary(require_real(topology_state),Y));
  Theorem types=logic_and_right(logic_rewrite(logic_and_left(logic_assume(g)),topology_opened(rr,X,X)));
  Theorem result=logic_apply(fol_all_eliminate(types,Y),logic_and_right(logic_assume(g)));
  topology_coordinate_segment_end(folds,extra);return result;
}
static Theorem coordinate_value(bool vertical) {
  require_topology_theorem(topology_state,jordan_challenge("real-graph-value"));
  FolFold folds[12],extra[8];topology_coordinate_segment_scopes(folds,extra);
  Symbol pair=require_complex_pair(topology_state),op=vertical?require_vertical_curve(topology_state):require_horizontal_curve(topology_state),apply=require_graph_apply(topology_state),g=unary(require_real(topology_state),Y);
  Symbol body=term(pair,vertical?ctx_lift(X):context.Bvar0,vertical?context.Bvar0:ctx_lift(X));
  Theorem result=real_graph_value_stored(body,Y,logic_assume(g));
  result=topology_equal_chain(topology_exact_under(g,proof_congruence(apply,topology_opened(op,X,X),proof_refl(Y))),result);
  result=topology_equal_chain(result,topology_exact_under(g,fol_value(Y,body)));
  topology_coordinate_segment_end(folds,extra);return result;
}
static Theorem horizontal_value(void){return coordinate_value(false);}
static Theorem vertical_value(void){return coordinate_value(true);}
static Theorem coordinate_segment_continuous(bool vertical) {
  const char *name=vertical?"continuous-vertical":"continuous-horizontal";
  require_topology_theorem(topology_state,jordan_challenge(name));require_topology_theorem(topology_state,jordan_challenge("continuous-compose"));require_topology_theorem(topology_state,jordan_challenge("segment-parameter-continuous"));
  FolFold folds[12],extra[8];topology_coordinate_segment_scopes(folds,extra);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),curve=unary(vertical?require_vertical_curve(topology_state):require_horizontal_curve(topology_state),Y),segment=term(require_segment_parameter(topology_state),a,b),op=vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state);
  Theorem premise=bool_implications_conjoin(logic_from_truth(boolean.True,topology_truth(name,Y,Y)),logic_from_truth(boolean.True,topology_truth("segment-parameter-continuous",a,b)));
  Theorem result=logic_close(topology_implication("continuous-compose",curve,segment,premise));
  result=topology_chain(result,proof_diagonal_congruence(require_real_complex_continuous(topology_state),proof_symm(topology_opened(op,X,Y))));
  topology_coordinate_segment_end(folds,extra);return result;
}
static Theorem horizontal_segment_continuous(void){return coordinate_segment_continuous(false);}
static Theorem vertical_segment_continuous(void){return coordinate_segment_continuous(true);}
static Theorem coordinate_segment_value(bool vertical) {
  const char *name=vertical?"vertical-value":"horizontal-value";
  require_topology_theorem(topology_state,jordan_challenge(name));require_topology_theorem(topology_state,jordan_challenge("compose-value"));require_topology_theorem(topology_state,jordan_challenge("segment-parameter-continuous"));require_topology_theorem(topology_state,jordan_challenge("real-continuous-value"));
  FolFold folds[12],extra[8];topology_coordinate_segment_scopes(folds,extra);
  Symbol endpoints=unary(boolean.P0,X),fixed=unary(boolean.P1,X),a=unary(boolean.P0,endpoints),b=unary(boolean.P1,endpoints),segment=term(require_segment_parameter(topology_state),a,b),curve=unary(vertical?require_vertical_curve(topology_state):require_horizontal_curve(topology_state),fixed),op=vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),apply=require_graph_apply(topology_state),g=unary(require_real(topology_state),Y),value=term(apply,segment,Y);
  Theorem typed=logic_from_truth(g,topology_truth("segment-parameter-continuous",a,b));
  typed=topology_implication("real-continuous-value",segment,Y,bool_implications_conjoin(typed,logic_assume(g)));
  Theorem result=topology_implication("compose-value",term(boolean.Pair,curve,segment),Y,logic_assume(g));
  result=topology_equal_chain(result,topology_implication(name,fixed,value,typed));
  result=topology_equal_chain(topology_exact_under(g,proof_congruence(apply,topology_opened(op,endpoints,fixed),proof_refl(Y))),result);
  topology_coordinate_segment_end(folds,extra);return result;
}
static Theorem horizontal_segment_value(void){return coordinate_segment_value(false);}
static Theorem vertical_segment_value(void){return coordinate_segment_value(true);}
static Theorem coordinate_segment_endpoints(bool vertical) {
  const char *name=vertical?"vertical-segment-value":"horizontal-segment-value";
  require_topology_theorem(topology_state,jordan_challenge(name));require_topology_theorem(topology_state,jordan_challenge("segment-parameter-endpoints"));require_real_theorem(topology_state,real_challenge("real-normalize-idempotent"));
  FolFold folds[12],extra[8];topology_coordinate_segment_scopes(folds,extra);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),pair=require_complex_pair(topology_state);Theorem results[2];
  Theorem ends=logic_from_truth(boolean.True,topology_truth("segment-parameter-endpoints",a,b));
  for(unsigned i=0;i<2;++i) {
    Symbol point=i?boolean.True:boolean.False;Theorem norm=i?real_one_normalized(topology_state):zero_normalized();
    Theorem typed=topology_chain(real_truth(topology_state,"real-normalize-valid",point,point),proof_diagonal_congruence(require_real(topology_state),norm));
    results[i]=topology_implication(name,term(boolean.Pair,X,Y),point,logic_from_truth(boolean.True,typed));
    Theorem endpoint=i?logic_and_right(ends):logic_and_left(ends);
    results[i]=topology_equal_chain(results[i],topology_guarded_argument(pair,endpoint,Y,vertical));
    results[i]=topology_equal_chain(results[i],topology_exact_under(boolean.True,complex_pair_input_normalized(topology_state,vertical?Y:(i?b:a),vertical?(i?b:a):Y,vertical)));
  }
  Theorem result=logic_close(bool_implications_conjoin(results[0],results[1]));topology_coordinate_segment_end(folds,extra);return result;
}
static Theorem horizontal_segment_endpoints(void){return coordinate_segment_endpoints(false);}
static Theorem vertical_segment_endpoints(void){return coordinate_segment_endpoints(true);}

/* Range interfaces expose only coordinates, not the graph representation. */
static Theorem coordinate_segment_coordinates(bool vertical) {
  const char *value_name=vertical?"vertical-segment-value":"horizontal-segment-value";
  require_topology_theorem(topology_state,jordan_challenge(value_name));
  require_topology_theorem(topology_state,jordan_challenge("segment-parameter-range"));
  require_complex_theorem(topology_state,complex_challenge("cpx-pair-real"));
  require_complex_theorem(topology_state,complex_challenge("cpx-pair-imag"));
  path_context_prepare();
  FolFold folds[12],extra[8],images[2];topology_coordinate_segment_scopes(folds,extra);
  Symbol on=require_curve_image_on(topology_state),image=require_curve_image(topology_state);fol_fold_begin(images,on);fol_fold_begin(images+1,image);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),fixed=unary(boolean.P0,Y),w=unary(boolean.P1,Y),op=vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),curve=term(op,X,fixed),unit=require_real_unit_interval(topology_state),apply=require_graph_apply(topology_state),g=set_in(w,unary(image,curve));
  Theorem imageDef=topology_chain(topology_opened(image,curve,curve),proof_symm(topology_opened(on,curve,unit)));
  Theorem member=logic_rewrite(logic_assume(g),proof_congruence(sets.In,proof_refl(w),imageDef));
  Theorem ex=logic_rewrite(member,curve_image_member(w,curve,unit));Symbol t=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  parts=topology_matched(parts,term(boolean.And,set_in(t,unit),eq_value(w,term(apply,curve,t))));
  Theorem valid=logic_and_left(logic_rewrite(logic_and_left(parts),unit_interval_membership(t)));
  Theorem range=topology_implication("segment-parameter-range",X,t,logic_and_left(parts));
  Symbol value=term(apply,term(require_segment_parameter(topology_state),a,b),t),lo=term(require_real_min(topology_state),a,b),hi=term(require_real_max(topology_state),a,b);
  Theorem realValue=logic_and_left(logic_rewrite(range,topology_interval_member(value,lo,hi)));
  Theorem evaluated=topology_implication(value_name,term(boolean.Pair,X,fixed),t,valid),same=topology_equal_chain(logic_and_right(parts),evaluated);
  Symbol re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),first=vertical?fixed:value,second=vertical?value:fixed;
  FolFold projections[2];fol_fold_begin(projections,re);fol_fold_begin(projections+1,im);
  Theorem stationary=fol_object_congruence(same,unary(vertical?re:im,context.Bvar0));
  stationary=topology_equal_chain(stationary,topology_exact_under(g,complex_equation(topology_state,vertical?"cpx-pair-real":"cpx-pair-imag",first,second)));
  Theorem varying=fol_object_congruence(same,unary(vertical?im:re,context.Bvar0));
  varying=topology_equal_chain(varying,topology_exact_under(g,complex_equation(topology_state,vertical?"cpx-pair-imag":"cpx-pair-real",first,second)));
  varying=topology_equal_chain(varying,real_fixed(value,realValue));
  range=logic_eq_rewrite(range,topology_guarded_argument(sets.In,logic_eq_symmetry(varying),term(require_real_interval(topology_state),lo,hi),false));
  Theorem result=bool_implications_conjoin(stationary,range);
  fol_fold_end(projections+1);fol_fold_end(projections);
  fol_fold_end(images+1);fol_fold_end(images);topology_coordinate_segment_end(folds,extra);return result;
}
static Theorem vertical_segment_coordinates(void){return coordinate_segment_coordinates(true);}
static Theorem horizontal_segment_coordinates(void){return coordinate_segment_coordinates(false);}

static Theorem coordinate_segment_covers(bool vertical) {
  require_topology_theorem(topology_state,jordan_challenge("segment-parameter-covers"));
  const char *name=vertical?"vertical-segment-value":"horizontal-segment-value";
  require_topology_theorem(topology_state,jordan_challenge(name));
  path_context_prepare();
  FolFold folds[12],extra[8],images[2];topology_coordinate_segment_scopes(folds,extra);
  Symbol image=require_curve_image(topology_state),on=require_curve_image_on(topology_state);fol_fold_begin(images,image);fol_fold_begin(images+1,on);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),fixed=unary(boolean.P0,Y),z=unary(boolean.P1,Y),unit=require_real_unit_interval(topology_state),pair=require_complex_pair(topology_state);
  Symbol g=set_in(z,term(require_real_interval(topology_state),a,b)),curve=term(vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),X,fixed);
  Theorem exists=topology_implication("segment-parameter-covers",X,z,logic_assume(g));Symbol t=fol_witness(get_thm(exists)->y,true);Theorem parts=fol_exists_eliminate(exists),member=logic_and_left(parts);
  Theorem typed=logic_and_left(logic_rewrite(member,unit_interval_membership(t)));
  Theorem value=topology_implication(name,term(boolean.Pair,X,fixed),t,typed);
  value=topology_equal_chain(value,topology_guarded_argument(pair,logic_and_right(parts),fixed,vertical));
  Theorem range=curve_image_intro(curve,unit,t,member);
  range=logic_eq_rewrite(range,topology_guarded_argument(sets.In,value,term(on,curve,unit),false));
  Theorem imageDef=topology_chain(topology_opened(image,curve,curve),proof_symm(topology_opened(on,curve,unit)));
  Symbol point=term(pair,vertical?fixed:z,vertical?z:fixed);
  Theorem result=logic_rewrite_reverse(topology_matched(range,set_in(point,term(on,curve,unit))),proof_congruence(sets.In,proof_refl(point),imageDef));
  fol_fold_end(images+1);fol_fold_end(images);topology_coordinate_segment_end(folds,extra);return result;
}
static Theorem horizontal_segment_covers(void){return coordinate_segment_covers(false);}
static Theorem vertical_segment_covers(void){return coordinate_segment_covers(true);}

/* Converse coordinate interface; avoids reopening axis-curve choices later. */
static Theorem coordinate_segment_contains(bool vertical) {
  const char *cover=vertical?"vertical-segment-covers":"horizontal-segment-covers";require_topology_theorem(topology_state,jordan_challenge(cover));
  require_complex_theorem(topology_state,complex_challenge("cpx-pair-roundtrip"));
  FolFold folds[12],extra[8],more[4];topology_coordinate_segment_scopes(folds,extra);
  Symbol image=require_curve_image(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),to=require_to_real(topology_state),ops[]={image,re,im,to};for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),fixed=unary(boolean.P0,Y),z=unary(boolean.P1,Y),moving=unary(vertical?im:re,z),stationary=unary(vertical?re:im,z),pair=require_complex_pair(topology_state);
  Symbol g=term(boolean.And,set_in(z,require_complex_set(topology_state)),term(boolean.And,eq_value(stationary,unary(to,fixed)),set_in(moving,term(require_real_interval(topology_state),a,b))));
  Theorem given=logic_assume(g),typed=logic_and_left(given),rest=logic_and_right(given);
  Theorem member=topology_implication(cover,X,term(boolean.Pair,fixed,moving),logic_and_right(rest));
  Theorem same=topology_equal_chain(logic_eq_symmetry(complex_fixed(z,typed)),topology_exact_under(g,proof_symm(complex_equation(topology_state,"cpx-pair-roundtrip",z,z))));
  same=topology_equal_chain(same,topology_guarded_argument(pair,logic_and_left(rest),moving,!vertical));
  same=topology_equal_chain(same,topology_exact_under(g,complex_pair_input_normalized(topology_state,vertical?fixed:moving,vertical?moving:fixed,!vertical)));
  Symbol curve=term(vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),X,fixed),target=unary(image,curve);
  Theorem result=logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(same),target,false));
  for(int i=3;i>=0;--i)fol_fold_end(more+i);
  topology_coordinate_segment_end(folds,extra);return result;
}
static Theorem horizontal_segment_contains(void){return coordinate_segment_contains(false);}
static Theorem vertical_segment_contains(void){return coordinate_segment_contains(true);}

/* Each inclusion reuses the same affine reversal law and maps t to 1-t.
 * No ordered-endpoint premise and no pair-eta assumption are needed. */
static Theorem coordinate_segment_reversal(bool vertical) {
  const char *value=vertical?"vertical-segment-value":"horizontal-segment-value";
  require_topology_theorem(topology_state,jordan_challenge(value));
  require_topology_theorem(topology_state,jordan_challenge("segment-parameter-reversal"));
  require_topology_theorem(topology_state,jordan_challenge("reverse-range"));
  FolFold folds[12],extra[8];topology_coordinate_segment_scopes(folds,extra);
  Symbol op=vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),image=require_curve_image_on(topology_state),unit=require_real_unit_interval(topology_state),apply=require_graph_apply(topology_state),pair=require_complex_pair(topology_state);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),endpoints[]={X,term(boolean.Pair,b,a)};
  Symbol curves[]={term(op,endpoints[0],Y),term(op,endpoints[1],Y)},images[]={term(image,curves[0],unit),term(image,curves[1],unit)};
  Theorem directions[2];
  for(unsigned i=0;i<2;++i){
    Symbol from=images[i],to=images[1-i],source=curves[i],target=curves[1-i];
    Symbol w=set_subset_witness(from,to),g=term(boolean.And,boolean.True,set_in(w,from));
    Theorem ex=logic_rewrite(logic_extract(g,set_in(w,from)),curve_image_member(w,source,unit));
    Symbol t=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
    at=topology_matched(at,term(boolean.And,set_in(t,unit),eq_value(w,term(apply,source,t))));
    Theorem tm=logic_and_left(at),tr=logic_and_left(logic_rewrite(tm,unit_interval_membership(t)));
    Symbol r=unary(require_unit_reverse(topology_state),t);
    Theorem rm=topology_implication("reverse-range",t,t,tm),rr=logic_and_left(logic_rewrite(rm,unit_interval_membership(r)));
    Theorem left=topology_implication(value,term(boolean.Pair,endpoints[i],Y),t,tr);
    Theorem scalar=topology_implication("segment-parameter-reversal",term(boolean.Pair,i?b:a,i?a:b),t,tr);
    left=topology_equal_chain(left,topology_guarded_argument(pair,scalar,Y,vertical));
    Theorem right=topology_implication(value,term(boolean.Pair,endpoints[1-i],Y),r,rr);
    Theorem same=topology_equal_chain(logic_and_right(at),topology_equal_chain(left,logic_eq_symmetry(right)));
    Theorem member=curve_image_intro(target,unit,r,rm);
    member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(same),to,false));
    directions[i]=set_subset_intro(from,to,logic_curry(member));
  }
  Theorem result=logic_close(logic_rewrite(bool_implications_conjoin(directions[0],directions[1]),set_extensionality(images[0],images[1])));
  Symbol image1=require_curve_image(topology_state);Theorem defs[2];
  for(unsigned i=0;i<2;++i)defs[i]=topology_chain(topology_opened(image1,curves[i],curves[i]),proof_symm(topology_opened(image,curves[i],unit)));
  result=topology_chain(result,proof_congruence(equality_axioms.Eq,proof_symm(defs[0]),proof_symm(defs[1])));
  topology_coordinate_segment_end(folds,extra);return result;
}
static Theorem horizontal_segment_reversal(void){return coordinate_segment_reversal(false);}
static Theorem vertical_segment_reversal(void){return coordinate_segment_reversal(true);}
