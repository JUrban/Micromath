/* Interval estimates are shared by both coordinate directions. */
static void ball_segment_scopes(FolFold folds[12],FolFold extra[6]) {
  topology_uniform_scopes(folds);
  Symbol ops[]={require_real_min(topology_state),require_real_max(topology_state),require_real_interval(topology_state),require_complex_pair(topology_state),require_complex_real_part(topology_state),require_complex_imag_part(topology_state)};
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
}
static void ball_segment_end(FolFold folds[12],FolFold extra[6]) {
  for(int i=5;i>=0;--i)fol_fold_end(extra+i);
  topology_uniform_end(folds);
}
static Theorem maximum_strict_upper_challenge(void) {
  const char *deps[]={"real-le-linear","real-le-transitive","real-max-comm"};
  for(unsigned i=0;i<3;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[12],extra[6];ball_segment_scopes(folds,extra);
  Theorem result=eq_introduce(maximum_strict_upper(unary(boolean.P0,X),unary(boolean.P1,X),Y));
  ball_segment_end(folds,extra);return result;
}
static Theorem interval_strict_bounds(void) {
  require_topology_theorem(topology_state,jordan_challenge("maximum-strict-upper"));
  const char *deps[]={"real-le-min","real-min-comm","real-le-linear"};
  for(unsigned i=0;i<3;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[12],extra[6];ball_segment_scopes(folds,extra);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),p=unary(boolean.P0,Y),limits=unary(boolean.P1,Y),l=unary(boolean.P0,limits),u=unary(boolean.P1,limits),min=term(require_real_min(topology_state),a,b),max=term(require_real_max(topology_state),a,b);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("interval-strict-bounds")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem parts=logic_and_right(logic_assume(g)),bounds=logic_and_right(logic_rewrite(logic_and_left(logic_assume(g)),topology_interval_member(p,min,max)));
  Theorem lower=min_lower_strict(l,a,b,logic_and_left(logic_and_left(parts)),logic_and_right(logic_and_left(parts)));
  Theorem upper=logic_rewrite_reverse(logic_and_right(parts),maximum_strict_upper(a,b,u));
  lower=topology_strict_weak(l,min,p,lower,logic_and_left(bounds));upper=topology_weak_strict(p,max,u,logic_and_right(bounds),upper);
  Theorem result=bool_implications_conjoin(lower,upper);ball_segment_end(folds,extra);return result;
}
static Theorem interval_weak_bounds(void) {
  require_topology_theorem(topology_state,jordan_challenge("maximum-strict-upper"));
  const char *deps[]={"real-le-min","real-min-comm","real-le-linear"};
  for(unsigned i=0;i<3;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[12],extra[6];ball_segment_scopes(folds,extra);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),p=unary(boolean.P0,Y),limits=unary(boolean.P1,Y),l=unary(boolean.P0,limits),u=unary(boolean.P1,limits),min=term(require_real_min(topology_state),a,b),max=term(require_real_max(topology_state),a,b);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("interval-weak-bounds")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem parts=logic_and_right(logic_assume(g)),bounds=logic_and_right(logic_rewrite(logic_and_left(logic_assume(g)),topology_interval_member(p,min,max)));
  Theorem lower=min_lower(a,b,l,logic_and_left(logic_and_left(parts)),logic_and_right(logic_and_left(parts)));
  Theorem upper=max_upper(a,b,u,logic_and_left(logic_and_right(parts)),logic_and_right(logic_and_right(parts)));
  lower=topology_transitive(l,min,p,lower,logic_and_left(bounds));upper=topology_transitive(p,max,u,logic_and_right(bounds),upper);
  Theorem result=bool_implications_conjoin(lower,upper);ball_segment_end(folds,extra);return result;
}
/* |p-c|<r iff c-r<p<c+r. The bounds are totalized, with no sign assumptions. */
static Theorem real_ball_bounds_schema(Symbol p,Symbol c,Symbol r) {
  Symbol abs=require_real_abs(topology_state),sub=require_real_sub(topology_state),add=require_real_add(topology_state),neg=require_real_neg(topology_state),lt=require_real_less(topology_state),delta=term(sub,p,c);
  Theorem upper=subtract_compare(p,c,r);
  Theorem lower=proof_congruence(lt,subtract_swap(p,c),proof_refl(r));
  lower=topology_chain(lower,subtract_compare(c,p,r));
  lower=topology_chain(lower,proof_congruence(lt,proof_refl(c),real_eq("real-add-comm",p,r)));
  lower=topology_chain(lower,proof_symm(subtract_compare(c,r,p)));
  Theorem result=topology_exact_truth(topology_truth("absolute-strict-upper",delta,r));
  result=topology_chain(result,proof_congruence(boolean.And,upper,lower));
  (void)abs;(void)neg;
  return topology_chain(result,proof_equation(proof_instantiate(boolean.commutative,term(lt,p,term(add,c,r)),term(lt,term(sub,c,r),p))));
}
static Theorem real_ball_bounds(Symbol p,Symbol c,Symbol r) {
  const ProofRecipe recipe={.library=true,.name="topology real ball strict interval bounds.v1",.arity=3,.equation=true,.derive=real_ball_bounds_schema};
  return proof_recipe_apply(&recipe,p,c,r);
}
static Theorem interval_distance_bound(void) {
  require_topology_theorem(topology_state,jordan_challenge("interval-strict-bounds"));require_topology_theorem(topology_state,jordan_challenge("absolute-strict-upper"));
  const char *deps[]={"real-add-assoc","real-add-comm","real-add-inverse","real-add-zero","real-neg-add","real-neg-valid","real-le-transitive"};
  for(unsigned i=0;i<7;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[12],extra[6];ball_segment_scopes(folds,extra);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),p=unary(boolean.P0,Y),limits=unary(boolean.P1,Y),c=unary(boolean.P0,limits),r=unary(boolean.P1,limits),l=term(require_real_sub(topology_state),c,r),u=term(require_real_add(topology_state),c,r);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("interval-distance-bound")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem parts=logic_and_right(logic_assume(g)),first=logic_rewrite(logic_and_left(parts),real_ball_bounds(a,c,r)),second=logic_rewrite(logic_and_right(parts),real_ball_bounds(b,c,r));
  Theorem endpoints=bool_implications_conjoin(bool_implications_conjoin(logic_and_left(first),logic_and_left(second)),bool_implications_conjoin(logic_and_right(first),logic_and_right(second)));
  Theorem result=topology_implication("interval-strict-bounds",X,term(boolean.Pair,p,term(boolean.Pair,l,u)),bool_implications_conjoin(logic_and_left(logic_assume(g)),endpoints));
  result=logic_rewrite_reverse(result,real_ball_bounds(p,c,r));ball_segment_end(folds,extra);return result;
}
static Theorem ball_coordinates(void) {
  require_topology_theorem(topology_state,jordan_challenge("maximum-strict-upper"));
  const char *deps[]={"cpx-pair-valid","cpx-set-membership","cpx-pair-real","cpx-pair-imag","cpx-real-valid","cpx-imag-valid"};
  for(unsigned i=0;i<6;++i)require_complex_theorem(topology_state,complex_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-normalize"));
  FolFold folds[12],extra[6];ball_segment_scopes(folds,extra);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),center=unary(boolean.P0,Y),r=unary(boolean.P1,Y),pair=term(require_complex_pair(topology_state),a,b),d=require_plane_distance(topology_state),max=require_real_max(topology_state),lt=require_real_less(topology_state),sub=require_real_sub(topology_state),abs=require_real_abs(topology_state);
  Theorem result=ball_membership(pair,center,r);
  Theorem typed=topology_chain(complex_truth(topology_state,"cpx-pair-valid",a,b),proof_symm(complex_equation(topology_state,"cpx-set-membership",pair,pair)));
  result=topology_chain(result,proof_congruence(boolean.And,proof_symm(typed),proof_refl(term(lt,term(d,pair,center),r))));
  Symbol bound=term(lt,term(d,pair,center),r);
  result=topology_chain(result,proof_equation(proof_instantiate(boolean.commutative,boolean.True,bound)));
  result=topology_chain(result,proof_symm(proof_equation(proof_instantiate(boolean.identity,bound,Y))));
  Theorem coords[2];Symbol values[]={a,b};
  for(unsigned i=0;i<2;++i){
    Symbol coordinate=unary(i?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),center);
    Theorem valid=logic_from_truth(boolean.True,complex_truth(topology_state,i?"cpx-imag-valid":"cpx-real-valid",center,center));
    Theorem normal=topology_exact_truth(logic_close(real_fixed(coordinate,valid)));
    Theorem difference=proof_congruence(sub,complex_equation(topology_state,i?"cpx-pair-imag":"cpx-pair-real",a,b),proof_symm(normal));
    difference=topology_chain(difference,real_sub_inputs_normalized(topology_state,values[i],coordinate));
    coords[i]=proof_diagonal_congruence(abs,difference);
  }
  Theorem distance=topology_chain(distance_coordinates(pair,center),proof_congruence(max,coords[0],coords[1]));
  result=topology_chain(result,proof_congruence(lt,distance,proof_refl(r)));
  ThmBody parts=topology_application(get_thm(distance)->f,max);
  result=topology_chain(result,maximum_strict_upper(parts.x,parts.y,r));
  ball_segment_end(folds,extra);return eq_introduce(result);
}
static Theorem coordinate_segment_ball(bool vertical) {
  const char *value_name=vertical?"vertical-segment-value":"horizontal-segment-value";
  require_topology_theorem(topology_state,jordan_challenge(value_name));require_topology_theorem(topology_state,jordan_challenge("segment-parameter-range"));require_topology_theorem(topology_state,jordan_challenge("interval-distance-bound"));require_topology_theorem(topology_state,jordan_challenge("ball-coordinates"));
  path_context_prepare();
  FolFold folds[12],extra[8];topology_coordinate_segment_scopes(folds,extra);FolFold images[2];
  Symbol on=require_curve_image_on(topology_state),image=require_curve_image(topology_state);proof_recipes_add_constructor(on);proof_recipes_add_constructor(image);fol_fold_begin(images,on);fol_fold_begin(images+1,image);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),fixed=unary(boolean.P0,Y),limits=unary(boolean.P1,Y),center=unary(boolean.P0,limits),r=unary(boolean.P1,limits),op=vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),curve=term(op,X,fixed),unit=require_real_unit_interval(topology_state),from=term(on,curve,unit),ball=term(require_plane_ball(topology_state),center,r),pair=require_complex_pair(topology_state),apply=require_graph_apply(topology_state);
  Symbol first=term(pair,vertical?fixed:a,vertical?a:fixed),second=term(pair,vertical?fixed:b,vertical?b:fixed),g=term(boolean.And,set_in(first,ball),set_in(second,ball)),w=set_subset_witness(from,ball),h=term(boolean.And,g,set_in(w,from));
  Theorem ex=logic_rewrite(logic_extract(h,set_in(w,from)),curve_image_member(w,curve,unit));Symbol t=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  parts=topology_matched(parts,term(boolean.And,set_in(t,unit),eq_value(w,term(apply,curve,t))));
  Theorem valid=logic_and_left(logic_rewrite(logic_and_left(parts),unit_interval_membership(t)));
  Theorem range=topology_implication("segment-parameter-range",X,t,logic_and_left(parts));Symbol value=term(apply,term(require_segment_parameter(topology_state),a,b),t);
  Theorem ends[2];Symbol coords[]={a,b};
  for(unsigned i=0;i<2;++i){
    Theorem equation=topology_exact_truth(topology_truth("ball-coordinates",term(boolean.Pair,vertical?fixed:coords[i],vertical?coords[i]:fixed),limits));
    ends[i]=logic_rewrite(i?logic_and_right(logic_extract(h,g)):logic_and_left(logic_extract(h,g)),equation);
  }
  Theorem bounds=bool_implications_conjoin(vertical?logic_and_right(ends[0]):logic_and_left(ends[0]),vertical?logic_and_right(ends[1]):logic_and_left(ends[1]));
  Symbol coordinate=unary(vertical?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),center);
  Theorem varying=topology_implication("interval-distance-bound",X,term(boolean.Pair,value,term(boolean.Pair,coordinate,r)),bool_implications_conjoin(range,bounds));
  Theorem stationary=vertical?logic_and_left(ends[0]):logic_and_right(ends[0]);
  Theorem boxed=topology_exact_truth(topology_truth("ball-coordinates",term(boolean.Pair,vertical?fixed:value,vertical?value:fixed),limits));
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(vertical?stationary:varying,vertical?varying:stationary),boxed);
  Theorem evaluated=topology_implication(value_name,term(boolean.Pair,X,fixed),t,valid),same=topology_equal_chain(logic_and_right(parts),evaluated);
  member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(same),ball,false));
  Theorem result=set_subset_intro(from,ball,logic_curry(member));
  Theorem definition=topology_chain(topology_opened(image,curve,curve),proof_symm(topology_opened(on,curve,unit)));
  result=logic_rewrite(result,proof_congruence(sets.Subset,proof_symm(definition),proof_refl(ball)));
  fol_fold_end(images+1);fol_fold_end(images);topology_coordinate_segment_end(folds,extra);return result;
}
static Theorem horizontal_segment_ball(void){return coordinate_segment_ball(false);}
static Theorem vertical_segment_ball(void){return coordinate_segment_ball(true);}
static Theorem coordinate_path_ball(bool vertical) {
  const char *image=vertical?"vertical-segment-ball":"horizontal-segment-ball",*continuous=vertical?"vertical-segment-continuous":"horizontal-segment-continuous";
  require_topology_theorem(topology_state,jordan_challenge(image));require_topology_theorem(topology_state,jordan_challenge(continuous));
  FolFold folds[12],extra[8];topology_coordinate_segment_scopes(folds,extra);
  Symbol challenge=definition_require(topology_state,&jordan_challenge(vertical?"vertical-path-ball":"horizontal-path-ball")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x,fixed=unary(boolean.P0,Y),limits=unary(boolean.P1,Y),ball=term(require_plane_ball(topology_state),unary(boolean.P0,limits),unary(boolean.P1,limits)),curve=term(vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),X,fixed);
  Theorem subset=topology_implication(image,X,Y,logic_assume(g)),cont=logic_from_truth(g,topology_truth(continuous,X,fixed));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(cont,subset),topology_opened(require_path_in(topology_state),curve,ball));
  topology_coordinate_segment_end(folds,extra);return result;
}
static Theorem horizontal_path_ball(void){return coordinate_path_ball(false);}
static Theorem vertical_path_ball(void){return coordinate_path_ball(true);}

Theorem topology_real_ball_bounds(Symbol p,Symbol c,Symbol r){return real_ball_bounds(p,c,r);}

static Theorem interval_diameter(void) {
  const char *deps[]={"real-add-assoc","real-add-comm","real-add-inverse","real-add-zero","real-neg-add","real-neg-valid","real-le-transitive"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  bounded_order_prepare();
  /* Prepare order reversal before the client's arithmetic folds. */
  Symbol order=term(require_real_le(topology_state),X,Y);
  (void)real_order_negated(topology_state,X,Y,logic_assume(order));
  FolFold scopes[12],extra[2];topology_uniform_scopes(scopes);
  FolOperator ops[]={{require_real_interval(topology_state),0,2},{require_real_neg(topology_state),0,1}};fol_operators_begin(extra,2,ops);
  Symbol c=definition_require(topology_state,&jordan_challenge("interval-diameter")->recipe);
  Symbol g=topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl).x,a=boolean.P0,b=boolean.P1,p=unary(boolean.P0,Y),q=unary(boolean.P1,Y);
  Symbol add=require_real_add(topology_state),neg=require_real_neg(topology_state),sub=require_real_sub(topology_state),le=require_real_le(topology_state),d=term(sub,b,a);
  Theorem given=logic_assume(g),bound[2];Symbol point[]={p,q};
  for(unsigned i=0;i<2;++i)bound[i]=logic_and_right(fol_rewrite(i?logic_and_right(given):logic_and_left(given),topology_interval_member(point[i],a,b)));
  Theorem estimate[2];
  for(unsigned i=0;i<2;++i){
    Symbol u=point[i],v=point[1-i],nv=unary(neg,v),na=unary(neg,a);
    Theorem first=real_order_add(topology_state,u,b,nv,logic_and_right(bound[i]));
    Theorem second=real_order_add(topology_state,nv,na,b,real_order_negated(topology_state,a,v,logic_and_left(bound[1-i])));
    second=fol_rewrite(second,proof_congruence(le,real_equation(topology_state,"real-add-comm",nv,b),real_equation(topology_state,"real-add-comm",na,b)));
    estimate[i]=topology_transitive(term(add,u,nv),term(add,b,nv),term(add,b,na),first,second);
    estimate[i]=fol_rewrite(estimate[i],proof_congruence(le,proof_symm(topology_opened(sub,u,v)),proof_symm(topology_opened(sub,b,a))));
  }
  estimate[1]=fol_rewrite_reverse(estimate[1],proof_congruence(le,topology_subtract_swap(p,q),proof_refl(d)));
  Theorem result=topology_absolute_upper(term(sub,p,q),d,estimate[0],estimate[1]);
  fol_operators_end(extra,2);topology_uniform_end(scopes);return result;
}
/* Closed-interval companion to real_ball_bounds. Shared by square boundaries
 * and any later closed-ball containment argument. */
Theorem topology_real_weak_ball_bound(Symbol p,Symbol c,Symbol r,Theorem low,Theorem high) {
  Symbol sub=require_real_sub(topology_state),add=require_real_add(topology_state),le=require_real_le(topology_state);
  Theorem upper=difference_upper(p,c,r,high);
  Theorem lower=real_order_add(topology_state,term(sub,c,r),p,r,low);
  lower=fol_rewrite(lower,proof_congruence(le,subtract_add_cancel(c,r),proof_refl(term(add,p,r))));
  lower=fol_rewrite(lower,le_first_normalized(c,term(add,p,r)));
  lower=difference_upper(c,p,r,lower);
  lower=fol_rewrite_reverse(lower,proof_congruence(le,subtract_swap(p,c),proof_refl(r)));
  return topology_absolute_upper(term(sub,p,c),r,upper,lower);
}
/* Converse of the closed-interval estimate, without point/radius type guards:
 * real comparisons already normalize their inputs. */
Theorem topology_real_weak_ball_bounds(Symbol p,Symbol c,Symbol r,Theorem bound) {
  Symbol g=get_thm(bound)->x,sub=require_real_sub(topology_state),add=require_real_add(topology_state),neg=require_real_neg(topology_state),le=require_real_le(topology_state),abs=require_real_abs(topology_state),delta=term(sub,p,c),ad=unary(abs,delta);
  Theorem upper=topology_transitive(delta,ad,r,logic_from_truth(g,abs_bound(delta,false)),bound);
  upper=real_order_add(topology_state,delta,r,c,upper);
  upper=fol_rewrite(upper,proof_congruence(le,subtract_add_cancel(p,c),real_eq("real-add-comm",r,c)));
  upper=fol_rewrite(upper,le_first_normalized(p,term(add,c,r)));
  Theorem lower=topology_transitive(unary(neg,delta),ad,r,logic_from_truth(g,abs_bound(delta,true)),bound);
  lower=real_order_negated(topology_state,unary(neg,delta),r,lower);
  lower=fol_rewrite(lower,proof_congruence(le,proof_refl(unary(neg,r)),real_negation_twice(topology_state,delta)));
  lower=fol_rewrite(lower,comparison_second_normalized(le,unary(neg,r),delta));
  lower=real_order_add(topology_state,unary(neg,r),delta,c,lower);
  Theorem left=topology_chain(real_eq("real-add-comm",unary(neg,r),c),proof_symm(topology_opened(sub,c,r)));
  lower=fol_rewrite(lower,proof_congruence(le,left,subtract_add_cancel(p,c)));
  lower=fol_rewrite(lower,comparison_second_normalized(le,term(sub,c,r),p));
  return bool_implications_conjoin(lower,upper);
}
