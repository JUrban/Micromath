/* Injectivity uses inverse affine parameters, independently of continuity. */
static Theorem concat_parameter_recovery(void) {
  concat_scalar_prepare();
  FolFold folds[12],extra[7];concat_scopes(folds,extra);
  Symbol mul=require_real_mul(topology_state),add=require_real_add(topology_state),two=term(add,boolean.True,boolean.True),half=unary(require_real_inv(topology_state),two),v=term(mul,two,X),g=unary(require_real(topology_state),X);
  Theorem midpoint=logic_from_truth(g,topology_truth("unit-midpoint",X,Y)),unit=logic_and_right(logic_and_right(logic_and_right(midpoint))),left=twice_half_value(X,logic_assume(g),unit);
  left=topology_equal_chain(topology_exact_under(g,real_eq("real-mul-assoc",term(boolean.Pair,two,X),half)),left);
  Theorem cancel=topology_chain(subtract_add_cancel(v,boolean.True),real_operation_normalized(topology_state,mul,two,X));
  Theorem right=topology_equal_chain(topology_exact_under(g,proof_congruence(mul,cancel,proof_refl(half))),left),result=walk_finish("concat-parameter-recovery",bool_implications_conjoin(left,right));
  concat_end(folds,extra);return result;
}
static Theorem arc_unit_endpoints(Symbol guard) {
  Theorem bounds=topology_strict_to_weak(boolean.False,boolean.True,logic_from_truth(guard,real_one_positive(topology_state))),ends=topology_implication("interval-endpoints",boolean.False,boolean.True,bounds);
  Symbol unit=require_real_unit_interval(topology_state),interval=require_real_interval(topology_state);Theorem same=topology_chain(topology_opened(interval,boolean.False,boolean.True),proof_symm(topology_opened(unit,X,Y))),result[2];
  for(unsigned k=0;k<2;++k){Theorem change=proof_congruence(sets.In,k?real_one_normalized(topology_state):zero_normalized(),same);result[k]=logic_rewrite(topology_matched(k?logic_and_right(ends):logic_and_left(ends),get_thm(change)->out),change);}
  return bool_implications_conjoin(result[0],result[1]);
}
static Theorem arc_injective_values(Symbol f,Symbol a,Symbol b,Theorem injective,Theorem am,Theorem bm,Theorem equal) {
  Symbol op=require_graph_injective_on(topology_state),unit=require_real_unit_interval(topology_state);
  Theorem all=logic_rewrite(topology_matched(injective,term(op,f,unit)),topology_opened(op,f,unit)),law=fol_all_eliminate(all,term(boolean.Pair,a,b));
  law=logic_apply(law,topology_matched(bool_implications_conjoin(am,bm),topology_application(get_thm(law)->y,boolean.Impl).x));
  return logic_apply(law,topology_matched(equal,topology_application(get_thm(law)->y,boolean.Impl).x));
}
/* Shared cross-curve argument, independent of the affine parametrization. */
static Theorem curve_join_parameters(void) {
  require_topology_theorem(topology_state,jordan_challenge("interval-endpoints"));
  FolFold folds[12],extra[7],named[4];concat_scopes(folds,extra);
  Symbol injective=require_graph_injective_on(topology_state),image=require_curve_image(topology_state),on=require_curve_image_on(topology_state),apply=require_graph_apply(topology_state),ops[]={injective,image,on,apply};for(unsigned k=0;k<4;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol f=unary(boolean.P0,X),c=unary(boolean.P1,X),u=unary(boolean.P0,Y),v=unary(boolean.P1,Y),unit=require_real_unit_interval(topology_state),value=term(apply,f,u),joinValue=term(apply,f,boolean.True),images[]={unary(image,f),unary(image,c)},challenge=definition_require(topology_state,&jordan_challenge("curve-join-parameters")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),geometry=logic_and_left(given),injections=logic_and_left(geometry),rest=logic_and_right(geometry),join=logic_and_left(rest),only=logic_and_right(rest),facts=logic_and_right(given),members=logic_and_left(facts),cross=logic_and_right(facts),um=logic_and_left(members),vm=logic_and_right(members),endpoints=arc_unit_endpoints(g);
  Theorem inLeft=curve_image_intro(f,unit,u,topology_matched(um,set_in(u,unit))),inRight=curve_image_intro(c,unit,v,topology_matched(vm,set_in(v,unit)));
  Theorem imageDefs[]={topology_chain(topology_opened(image,f,f),proof_symm(topology_opened(on,f,unit))),topology_chain(topology_opened(image,c,c),proof_symm(topology_opened(on,c,unit)))};
  Theorem leftImage=proof_congruence(sets.In,proof_refl(value),imageDefs[0]),rightImage=proof_congruence(sets.In,proof_refl(term(apply,c,v)),imageDefs[1]);
  inLeft=logic_rewrite_reverse(topology_matched(inLeft,get_thm(leftImage)->f),leftImage);inRight=logic_rewrite_reverse(topology_matched(inRight,get_thm(rightImage)->f),rightImage);
  Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(cross),images[1],false);inRight=logic_eq_rewrite(topology_matched(inRight,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem intersection=set_intersection_membership(value,images[0],images[1]);
  Theorem both=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(inLeft,inRight),get_thm(intersection)->f),intersection),inSingle=topology_subset_member(value,set_intersect2(images[0],images[1]),set_singleton(joinValue),topology_matched(only,set_subset(set_intersect2(images[0],images[1]),set_singleton(joinValue))),both),atJoin=logic_rewrite(inSingle,set_singleton_membership(value,joinValue));
  Theorem left=arc_injective_values(f,u,boolean.True,logic_and_left(injections),um,logic_and_right(endpoints),atJoin),rightValue=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(cross),atJoin),join),right=arc_injective_values(c,v,boolean.False,logic_and_right(injections),vm,logic_and_left(endpoints),rightValue);
  Theorem result=walk_finish("curve-join-parameters",bool_implications_conjoin(left,right));for(int k=3;k>=0;--k)fol_fold_end(named+k);concat_end(folds,extra);return result;
}
static Theorem arc_concat(void) {
  require_topology_theorem(topology_state,jordan_challenge("concat-injective"));require_topology_theorem(topology_state,jordan_challenge("continuous-concat"));
  FolFold folds[12],extra[7],arcFold;concat_scopes(folds,extra);Symbol arc=require_plane_arc(topology_state);proof_recipes_add_constructor(arc);fol_fold_begin(&arcFold,arc);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("arc-concat")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;Theorem given=logic_assume(g),both=logic_and_left(given),rest=logic_and_right(given),parts[2];Symbol curves[]={X,Y};
  for(unsigned k=0;k<2;++k)parts[k]=logic_rewrite(topology_matched(k?logic_and_right(both):logic_and_left(both),unary(arc,curves[k])),topology_opened(arc,curves[k],curves[k]));
  Theorem continuous=topology_implication("continuous-concat",X,Y,bool_implications_conjoin(bool_implications_conjoin(logic_and_left(parts[0]),logic_and_left(parts[1])),logic_and_left(rest))),injective=topology_implication("concat-injective",X,Y,bool_implications_conjoin(bool_implications_conjoin(logic_and_right(parts[0]),logic_and_right(parts[1])),rest));
  Symbol curve=term(require_concat_curve(topology_state),X,Y);Theorem def=topology_opened(arc,curve,curve),result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(continuous,injective),get_thm(def)->f),def);result=walk_finish("arc-concat",result);fol_fold_end(&arcFold);concat_end(folds,extra);return result;
}

/* The inverse parameter is proved once, rather than cancelling twice inside
 * every injectivity proof. No interval bound on the parameter is needed. */
static Theorem segment_parameter_recovery(void) {
  require_topology_theorem(topology_state,jordan_challenge("segment-parameter-value"));
  real_ordered_product_prepare(topology_state);
  require_real_theorem(topology_state,real_challenge("real-add-inverse"));
  FolFold folds[12],extra[3],more[2];segment_scopes(folds,extra);
  Symbol inv=require_real_inv(topology_state),neg=require_real_neg(topology_state),ops[]={inv,neg};
  for(unsigned k=0;k<2;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(more+k,ops[k]);}
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),sub=require_real_sub(topology_state),mul=require_real_mul(topology_state),lt=require_real_less(topology_state),slope=term(sub,b,a),recip=unary(inv,slope),product=term(mul,slope,Y);
  Symbol g=term(boolean.And,term(lt,a,b),unary(require_real(topology_state),Y));Theorem given=logic_assume(g);
  Theorem positive=strict_add(a,b,unary(neg,a),logic_and_left(given));
  positive=logic_rewrite(positive,proof_congruence(lt,real_eq("real-add-inverse",a,a),proof_symm(topology_opened(sub,b,a))));
  Theorem value=topology_implication("segment-parameter-value",X,Y,logic_and_right(given));
  value=topology_guarded_argument(sub,value,a,false);
  Theorem cancel=topology_chain(topology_opened(sub,term(require_real_add(topology_state),product,a),a),sum_cancel(product,a));
  cancel=topology_chain(cancel,real_operation_normalized(topology_state,mul,slope,Y));
  value=topology_equal_chain(value,topology_exact_under(g,cancel));
  value=topology_guarded_argument(mul,value,recip,false);
  value=topology_equal_chain(value,topology_exact_under(g,proof_congruence(mul,real_eq("real-mul-comm",slope,Y),proof_refl(recip))));
  value=topology_equal_chain(value,real_positive_product_cancel(topology_state,Y,slope,positive));
  value=topology_equal_chain(value,real_fixed(Y,logic_and_right(given)));
  Theorem result=walk_finish("segment-parameter-recovery",value);
  for(int k=1;k>=0;--k)fol_fold_end(more+k);
  segment_end(folds,extra);return result;
}
static Theorem segment_parameter_injective(void) {
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  require_topology_theorem(topology_state,jordan_challenge("segment-parameter-recovery"));
  FolFold folds[12],extra[3],named[2];segment_scopes(folds,extra);
  Symbol injective=require_graph_injective_on(topology_state),apply=require_graph_apply(topology_state),ops[]={injective,apply};
  for(unsigned k=0;k<2;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol curve=term(require_segment_parameter(topology_state),X,Y),reals=require_real_set(topology_state),g=term(require_real_less(topology_state),X,Y),sub=require_real_sub(topology_state),mul=require_real_mul(topology_state),recip=unary(require_real_inv(topology_state),term(sub,Y,X));
  Theorem def=topology_opened(injective,curve,reals);Symbol every=get_thm(def)->f,w=fol_witness(every,false),a=unary(boolean.P0,w),b=unary(boolean.P1,w);
  ThmBody at=topology_application(get_thm(fol_evaluate(w,fol_body(every,false)))->f,boolean.Impl),arrow=topology_application(at.y,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x),local=term(boolean.And,h,arrow.x);Theorem given=logic_assume(local),facts=logic_and_left(given),bounds=logic_and_right(facts),order=logic_and_left(facts),recover[2];Symbol points[]={a,b};
  for(unsigned k=0;k<2;++k){Theorem member=k?logic_and_right(bounds):logic_and_left(bounds);Theorem real=logic_rewrite(topology_matched(member,set_in(points[k],reals)),real_eq("real-set-membership",points[k],points[k]));recover[k]=topology_implication("segment-parameter-recovery",term(boolean.Pair,X,Y),points[k],bool_implications_conjoin(order,real));}
  Theorem same=topology_guarded_argument(mul,topology_guarded_argument(sub,logic_and_right(given),X,false),recip,false);
  same=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(recover[0]),same),recover[1]);
  Theorem result=fol_all_intro(every,logic_curry(logic_curry(topology_matched(same,arrow.y))));
  result=logic_rewrite_reverse(result,def);result=walk_finish("segment-parameter-injective",result);
  for(int k=1;k>=0;--k)fol_fold_end(named+k);
  segment_end(folds,extra);return result;
}

static Theorem segment_parameter_injective_any_order(void) {
  const char *deps[]={"segment-parameter-injective","segment-parameter-reversal","reverse-valid","reverse-involution"};for(unsigned k=0;k<4;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  FolFold folds[12],extra[3],named[3];segment_scopes(folds,extra);
  Symbol injective=require_graph_injective_on(topology_state),apply=require_graph_apply(topology_state),reverse=require_unit_reverse(topology_state),ops[]={injective,apply,reverse};for(unsigned k=0;k<3;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol less=require_real_less(topology_state),forward=term(less,X,Y),backward=term(less,Y,X),g=term(boolean.Or,forward,backward),h=term(boolean.And,g,backward),curve=term(require_segment_parameter(topology_state),X,Y),other=term(require_segment_parameter(topology_state),Y,X),reals=require_real_set(topology_state);
  Theorem def=topology_opened(injective,curve,reals);Symbol every=get_thm(def)->f,w=fol_witness(every,false),a=unary(boolean.P0,w),b=unary(boolean.P1,w);ThmBody at=topology_application(get_thm(fol_evaluate(w,fol_body(every,false)))->f,boolean.Impl),arrow=topology_application(at.y,boolean.Impl);
  Symbol local=term(boolean.And,term(boolean.And,h,at.x),arrow.x),points[]={a,b};Theorem given=logic_assume(local),facts=logic_and_left(given),members=logic_and_right(facts),values[2],ranges[2],inverses[2];
  for(unsigned k=0;k<2;++k){Theorem member=topology_matched(k?logic_and_right(members):logic_and_left(members),set_in(points[k],reals)),real=logic_rewrite(member,real_eq("real-set-membership",points[k],points[k]));values[k]=topology_implication("segment-parameter-reversal",term(boolean.Pair,X,Y),points[k],real);ranges[k]=real_member(logic_from_truth(local,topology_truth("reverse-valid",points[k],points[k])),unary(reverse,points[k]));inverses[k]=topology_equal_chain(logic_from_truth(local,topology_truth("reverse-involution",points[k],points[k])),real_fixed(points[k],real));}
  Theorem same=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(values[0]),logic_and_right(given)),values[1]);
  Theorem inj=topology_implication("segment-parameter-injective",Y,X,logic_and_right(logic_and_left(facts))),all=logic_rewrite(inj,topology_opened(injective,other,reals)),law=fol_all_eliminate(all,term(boolean.Pair,unary(reverse,a),unary(reverse,b)));
  law=logic_apply(law,topology_matched(bool_implications_conjoin(ranges[0],ranges[1]),topology_application(get_thm(law)->y,boolean.Impl).x));same=logic_apply(law,topology_matched(same,topology_application(get_thm(law)->y,boolean.Impl).x));
  same=fol_object_congruence(same,unary(reverse,context.Bvar0));same=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(inverses[0]),same),inverses[1]);
  Theorem descending=fol_all_intro(every,logic_curry(logic_curry(topology_matched(same,arrow.y))));descending=logic_rewrite_reverse(descending,def);
  Symbol yes=term(boolean.And,g,forward);Theorem ascending=topology_implication("segment-parameter-injective",X,Y,logic_and_right(logic_assume(yes)));
  Theorem result=walk_finish("segment-parameter-injective-any-order",logic_or_cases(logic_assume(g),ascending,descending));
  for(int k=2;k>=0;--k)fol_fold_end(named+k);
  segment_end(folds,extra);return result;
}
static Theorem coordinate_segment_arc(bool vertical,bool anyOrder) {
  const char *valueName=vertical?"vertical-segment-value":"horizontal-segment-value",*continuousName=vertical?"vertical-segment-continuous":"horizontal-segment-continuous",*projectionName=vertical?"cpx-pair-imag":"cpx-pair-real",*name=anyOrder?(vertical?"vertical-segment-arc-any-order":"horizontal-segment-arc-any-order"):(vertical?"vertical-segment-arc":"horizontal-segment-arc"),*injectiveName=anyOrder?"segment-parameter-injective-any-order":"segment-parameter-injective";
  require_topology_theorem(topology_state,jordan_challenge(valueName));require_topology_theorem(topology_state,jordan_challenge(continuousName));require_topology_theorem(topology_state,jordan_challenge(injectiveName));require_topology_theorem(topology_state,jordan_challenge("real-continuous-value"));require_topology_theorem(topology_state,jordan_challenge("segment-parameter-continuous"));require_complex_theorem(topology_state,complex_challenge(projectionName));
  FolFold folds[12],extra[8],named[3];topology_coordinate_segment_scopes(folds,extra);
  Symbol injective=require_graph_injective_on(topology_state),apply=require_graph_apply(topology_state),arc=require_plane_arc(topology_state),ops[]={injective,apply,arc};for(unsigned k=0;k<3;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),scalar=term(require_segment_parameter(topology_state),a,b),op=vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),curve=term(op,X,Y),unit=require_real_unit_interval(topology_state),g=anyOrder?term(boolean.Or,term(require_real_less(topology_state),a,b),term(require_real_less(topology_state),b,a)):term(require_real_less(topology_state),a,b),projection=vertical?require_complex_imag_part(topology_state):require_complex_real_part(topology_state);
  Theorem def=topology_opened(injective,curve,unit);Symbol every=get_thm(def)->f,w=fol_witness(every,false),u=unary(boolean.P0,w),v=unary(boolean.P1,w);
  ThmBody at=topology_application(get_thm(fol_evaluate(w,fol_body(every,false)))->f,boolean.Impl),arrow=topology_application(at.y,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x),local=term(boolean.And,h,arrow.x);Theorem given=logic_assume(local),facts=logic_and_left(given),bounds=logic_and_right(facts),order=logic_and_left(facts),values[2],members[2];Symbol points[]={u,v};
  for(unsigned k=0;k<2;++k){Theorem member=topology_matched(k?logic_and_right(bounds):logic_and_left(bounds),set_in(points[k],unit)),real=logic_and_left(logic_rewrite(member,unit_interval_membership(points[k])));members[k]=real_member(real,points[k]);
    Symbol value=term(apply,scalar,points[k]);Theorem typed=topology_implication("real-continuous-value",scalar,points[k],bool_implications_conjoin(logic_from_truth(local,topology_truth("segment-parameter-continuous",a,b)),real));
    values[k]=topology_implication(valueName,term(boolean.Pair,X,Y),points[k],real);
    values[k]=topology_guarded_argument(projection,values[k],X,false);
    values[k]=topology_equal_chain(values[k],topology_exact_under(local,complex_equation(topology_state,projectionName,vertical?Y:value,vertical?value:Y)));
    values[k]=topology_equal_chain(values[k],real_fixed(value,typed));
  }
  Theorem equality=topology_guarded_argument(projection,logic_and_right(given),X,false);
  equality=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(values[0]),equality),values[1]);
  Theorem scalarInjective=topology_implication(injectiveName,a,b,order),all=logic_rewrite(scalarInjective,topology_opened(injective,scalar,require_real_set(topology_state))),law=fol_all_eliminate(all,term(boolean.Pair,u,v));
  law=logic_apply(law,topology_matched(bool_implications_conjoin(members[0],members[1]),topology_application(get_thm(law)->y,boolean.Impl).x));
  Theorem same=logic_apply(law,topology_matched(equality,topology_application(get_thm(law)->y,boolean.Impl).x));
  Theorem result=fol_all_intro(every,logic_curry(logic_curry(topology_matched(same,arrow.y))));result=logic_rewrite_reverse(result,def);
  result=bool_implications_conjoin(logic_from_truth(g,topology_truth(continuousName,X,Y)),result);
  Theorem arcDef=topology_opened(arc,curve,curve);result=logic_rewrite_reverse(topology_matched(result,get_thm(arcDef)->f),arcDef);result=walk_finish(name,result);
  for(int k=2;k>=0;--k)fol_fold_end(named+k);
  topology_coordinate_segment_end(folds,extra);return result;
}
static Theorem horizontal_segment_arc(void){return coordinate_segment_arc(false,false);}
static Theorem vertical_segment_arc(void){return coordinate_segment_arc(true,false);}

static Theorem horizontal_segment_arc_any_order(void){return coordinate_segment_arc(false,true);}
static Theorem vertical_segment_arc_any_order(void){return coordinate_segment_arc(true,true);}
static Theorem arc_reversed(void) {
  const char *deps[]={"continuous-reversed","reversed-value","reverse-range","reverse-involution"};for(unsigned k=0;k<4;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  FolFold folds[12],extra[7],named[4];concat_scopes(folds,extra);
  Symbol arc=require_plane_arc(topology_state),injective=require_graph_injective_on(topology_state),rev=require_reversed_curve(topology_state),reverse=require_unit_reverse(topology_state),ops[]={arc,injective,rev,reverse};for(unsigned k=0;k<4;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol g=unary(arc,X),curve=unary(rev,X),unit=require_real_unit_interval(topology_state);Theorem parts=logic_rewrite(logic_assume(g),topology_opened(arc,X,X)),def=topology_opened(injective,curve,unit);
  Symbol every=get_thm(def)->f,w=fol_witness(every,false),a=unary(boolean.P0,w),b=unary(boolean.P1,w);ThmBody at=topology_application(get_thm(fol_evaluate(w,fol_body(every,false)))->f,boolean.Impl),arrow=topology_application(at.y,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x),local=term(boolean.And,h,arrow.x),points[]={a,b};Theorem given=logic_assume(local),members=logic_and_right(logic_and_left(given)),values[2],ranges[2],inverses[2];
  for(unsigned k=0;k<2;++k){Theorem member=topology_matched(k?logic_and_right(members):logic_and_left(members),set_in(points[k],unit)),real=logic_and_left(logic_rewrite(member,unit_interval_membership(points[k])));values[k]=topology_implication("reversed-value",X,points[k],real);ranges[k]=topology_implication("reverse-range",points[k],points[k],member);inverses[k]=topology_equal_chain(logic_from_truth(local,topology_truth("reverse-involution",points[k],points[k])),real_fixed(points[k],real));}
  Theorem same=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(values[0]),logic_and_right(given)),values[1]);
  same=arc_injective_values(X,unary(reverse,a),unary(reverse,b),logic_weaken(local,logic_and_right(parts)),ranges[0],ranges[1],same);
  same=fol_object_congruence(same,unary(reverse,context.Bvar0));same=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(inverses[0]),same),inverses[1]);
  Theorem result=fol_all_intro(every,logic_curry(logic_curry(topology_matched(same,arrow.y))));result=logic_rewrite_reverse(result,def);
  result=bool_implications_conjoin(topology_implication("continuous-reversed",X,X,logic_and_left(parts)),result);
  Theorem arcDef=topology_opened(arc,curve,curve);result=logic_rewrite_reverse(topology_matched(result,get_thm(arcDef)->f),arcDef);result=walk_finish("arc-reversed",result);
  for(int k=3;k>=0;--k)fol_fold_end(named+k);
  concat_end(folds,extra);return result;
}

static Theorem grid_neighbor_separated(void) {
  FolFold opens[4],folds[3];grid_scopes(opens,folds);
  Symbol neighbor=require_grid_neighbor(topology_state),next=require_next_coordinate(topology_state),less=require_real_less(topology_state),a=unary(boolean.P0,X),b=unary(boolean.P1,X),g=term(neighbor,X,Y);
  Theorem alternatives=logic_rewrite(logic_assume(g),topology_opened(neighbor,X,Y));ThmBody disj=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol choices[]={disj.x,disj.y},pairs[]={X,term(boolean.Pair,b,a)};Theorem branches[2];
  for(unsigned k=0;k<2;++k){Symbol h=term(boolean.And,g,choices[k]);Theorem parts=logic_rewrite(topology_matched(logic_and_right(logic_assume(h)),term(next,pairs[k],Y)),topology_opened(next,pairs[k],Y)),strict=logic_and_left(logic_and_right(logic_and_right(parts)));branches[k]=logic_or_intro(topology_matched(strict,term(less,k?b:a,k?a:b)),term(less,k?a:b,k?b:a),k!=0);}
  Theorem result=walk_finish("grid-neighbor-separated",logic_or_cases(alternatives,branches[0],branches[1]));grid_end(opens,folds);return result;
}
static Theorem grid_edge_arc(void) {
  path_context_prepare();
  const char *deps[]={"horizontal-segment-arc-any-order","vertical-segment-arc-any-order","grid-neighbor-separated","grid-neighbor-distinct","grid-edge-aligned","axis-curve-endpoints"};for(unsigned k=0;k<6;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],arcFold;grid_geometry_scopes(folds,coordinates,axis,grid);Symbol arc=require_plane_arc(topology_state);proof_recipes_add_constructor(arc);fol_fold_begin(&arcFold,arc);
  Symbol edge=require_grid_edge(topology_state),curve=require_axis_curve(topology_state),trace=require_axis_trace(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),p=unary(boolean.P0,X),q=unary(boolean.P1,X),rp=unary(re,p),rq=unary(re,q),ip=unary(im,p),iq=unary(im,q),c=eq_value(rp,rq),v=term(require_vertical_segment(topology_state),term(boolean.Pair,ip,iq),rp),h=term(require_horizontal_segment(topology_state),term(boolean.Pair,rp,rq),ip),g=term(edge,X,Y);
  Theorem given=logic_assume(g),parts=logic_rewrite(given,topology_opened(edge,X,Y)),typed=logic_and_left(parts),alternatives=logic_and_right(parts);ThmBody disj=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol choices[]={disj.x,disj.y};Theorem branches[2];
  for(unsigned k=0;k<2;++k){Symbol local=term(boolean.And,g,choices[k]),pair=term(boolean.Pair,k?rp:ip,k?rq:iq),set=unary(k?boolean.P0:boolean.P1,Y);Theorem selected=logic_and_right(logic_assume(local)),adjacent=logic_and_right(logic_and_right(selected)),condition=k?topology_implication("grid-neighbor-distinct",pair,set,adjacent):logic_and_left(selected),ordered=topology_implication("grid-neighbor-separated",pair,set,adjacent);
    Theorem chosen=topology_equal_chain(topology_exact_under(local,topology_opened(curve,p,q)),bool_implication_transitive(topology_matched(condition,k?unary(boolean.Not,c):c),topology_paste_selection(c,v,h,!k)));
    Theorem isArc=topology_implication(k?"horizontal-segment-arc-any-order":"vertical-segment-arc-any-order",pair,k?ip:rp,ordered),transport=fol_predicate_congruence(logic_eq_symmetry(chosen),unary(arc,context.Bvar0));
    branches[k]=logic_eq_rewrite(topology_matched(isArc,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  }
  Theorem isArc=logic_or_cases(alternatives,branches[0],branches[1]),aligned=topology_implication("grid-edge-aligned",X,Y,given),ends=topology_implication("axis-curve-endpoints",p,q,aligned);
  Theorem first=topology_equal_chain(logic_and_left(ends),complex_fixed(p,topology_matched(logic_and_left(typed),set_in(p,require_complex_set(topology_state))))),last=topology_equal_chain(logic_and_right(ends),complex_fixed(q,topology_matched(logic_and_right(typed),set_in(q,require_complex_set(topology_state)))));
  Theorem exactImage=topology_exact_under(g,proof_symm(topology_opened(trace,p,q)));
  Theorem result=walk_finish("grid-edge-arc",bool_implications_conjoin(isArc,bool_implications_conjoin(bool_implications_conjoin(first,last),exactImage)));
  fol_fold_end(&arcFold);grid_geometry_end(folds,coordinates,axis,grid);return result;
}
