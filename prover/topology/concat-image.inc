/* Scalar interval transport is independent of curve/image witnesses. */
static void concat_scalar_prepare(void) {
  require_topology_theorem(topology_state,jordan_challenge("unit-midpoint"));
  real_ordered_product_prepare(topology_state);
  const char *deps[]={"real-normalize","real-add-valid","real-sub-valid","real-mul-valid","real-add-comm","real-add-assoc","real-add-zero","real-add-inverse","real-le-antisymmetric"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_real_theorem(topology_state,real_challenge(deps[i]));
}
Theorem topology_concat_two_positive(Symbol guard) {
  Symbol one=boolean.True,z=boolean.False,add=require_real_add(topology_state),two=term(add,one,one),lt=require_real_less(topology_state);
  Theorem above=strict_add(z,one,one,logic_from_truth(guard,real_one_positive(topology_state)));
  Theorem simpl=topology_chain(real_eq("real-add-comm",z,one),real_eq("real-add-zero",one,one));simpl=topology_chain(simpl,real_one_normalized(topology_state));
  above=logic_rewrite(above,proof_congruence(lt,simpl,proof_refl(two)));
  return topology_weak_strict(z,one,two,topology_strict_to_weak(z,one,logic_from_truth(guard,real_one_positive(topology_state))),above);
}
static Theorem one_times_half(Symbol half) {
  Theorem t=topology_chain(real_eq("real-mul-comm",boolean.True,half),real_eq("real-mul-one",half,half));
  ThmBody h=topology_application(half,require_real_inv(topology_state));return topology_chain(t,real_operation_normalized(topology_state,require_real_inv(topology_state),h.x,h.x));
}
static Theorem twice_half_value(Symbol a,Theorem valid,Theorem unit) {
  Symbol guard=get_thm(valid)->x,add=require_real_add(topology_state),mul=require_real_mul(topology_state),two=term(add,boolean.True,boolean.True),half=unary(require_real_inv(topology_state),two);
  Theorem start=proof_symm(real_eq("real-mul-assoc",term(boolean.Pair,two,a),half));
  start=topology_chain(start,proof_congruence(mul,real_eq("real-mul-comm",two,a),proof_refl(half)));
  start=topology_chain(start,real_eq("real-mul-assoc",term(boolean.Pair,a,two),half));
  Theorem result=topology_equal_chain(topology_exact_under(guard,start),topology_guarded_argument(mul,unit,a,true));
  result=topology_equal_chain(result,topology_exact_under(guard,real_eq("real-mul-one",a,a)));
  return topology_equal_chain(result,real_fixed(a,valid));
}
static Theorem scale_left(Symbol a,Symbol b,Symbol k,Theorem order,Theorem positive) {
  Theorem result=real_order_multiply(topology_state,a,b,k,order,positive);
  return logic_rewrite(result,proof_congruence(require_real_le(topology_state),real_eq("real-mul-comm",a,k),real_eq("real-mul-comm",b,k)));
}
static Theorem subtract_one_order(Symbol a,Symbol b,Theorem order) {
  Symbol neg=require_real_neg(topology_state),sub=require_real_sub(topology_state),le=require_real_le(topology_state),one=boolean.True;
  Theorem t=real_order_add(topology_state,a,b,unary(neg,one),order);
  return logic_rewrite(t,proof_congruence(le,proof_symm(topology_opened(sub,a,one)),proof_symm(topology_opened(sub,b,one))));
}
static Theorem two_minus_one(void) {
  Symbol one=boolean.True,two=term(require_real_add(topology_state),one,one);
  return topology_chain(topology_chain(topology_opened(require_real_sub(topology_state),two,one),sum_cancel(one,one)),real_one_normalized(topology_state));
}
static Theorem one_minus_one(void) {
  return topology_chain(topology_opened(require_real_sub(topology_state),boolean.True,boolean.True),real_eq("real-add-inverse",boolean.True,boolean.True));
}
static Theorem concat_parameters(void) {
  concat_scalar_prepare();FolFold folds[12],extra[7];concat_scopes(folds,extra);
  Symbol unit=require_real_unit_interval(topology_state),guard=set_in(X,unit),one=boolean.True,z=boolean.False,add=require_real_add(topology_state),mul=require_real_mul(topology_state),sub=require_real_sub(topology_state),le=require_real_le(topology_state);
  Symbol two=term(add,one,one),half=unary(require_real_inv(topology_state),two),v=term(mul,two,X),right=term(sub,v,one);
  Theorem given=logic_rewrite(logic_assume(guard),unit_interval_membership(X)),bounds=logic_and_right(given);
  Theorem midpoint=logic_from_truth(guard,topology_truth("unit-midpoint",X,Y)),cancel=logic_and_right(logic_and_right(logic_and_right(midpoint)));
  Theorem tp=topology_strict_to_weak(z,two,topology_concat_two_positive(guard)),branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol condition=i?term(le,half,X):term(le,X,half),h=term(boolean.And,guard,condition),value=i?right:v;
    Theorem lower,upper;
    if(!i){
      lower=scale_left(z,X,two,logic_weaken(h,logic_and_left(bounds)),logic_weaken(h,tp));
      lower=logic_rewrite(lower,proof_congruence(le,real_eq("real-mul-zero",two,two),proof_refl(v)));
      upper=scale_left(X,half,two,logic_extract(h,condition),logic_weaken(h,tp));
      upper=logic_eq_rewrite(upper,topology_guarded_argument(le,logic_weaken(h,cancel),v,true));
    }else{
      lower=scale_left(half,X,two,logic_extract(h,condition),logic_weaken(h,tp));
      lower=logic_eq_rewrite(lower,topology_guarded_argument(le,logic_weaken(h,cancel),v,false));
      lower=subtract_one_order(one,v,lower);
      lower=logic_rewrite(lower,proof_congruence(le,one_minus_one(),proof_refl(right)));
      upper=scale_left(X,one,two,logic_weaken(h,logic_and_right(bounds)),logic_weaken(h,tp));
      Theorem twoone=topology_chain(real_eq("real-mul-one",two,two),real_operation_normalized(topology_state,add,one,one));
      upper=logic_rewrite(upper,proof_congruence(le,proof_refl(v),twoone));
      upper=subtract_one_order(v,two,upper);upper=logic_rewrite(upper,proof_congruence(le,proof_refl(right),two_minus_one()));
    }
    Theorem typed=logic_from_truth(h,real_truth(topology_state,i?"real-sub-valid":"real-mul-valid",i?v:two,i?one:X));
    branches[i]=logic_curry(logic_rewrite_reverse(bool_implications_conjoin(typed,bool_implications_conjoin(lower,upper)),unit_interval_membership(value)));
  }
  Theorem result=bool_implications_conjoin(branches[0],branches[1]);concat_end(folds,extra);return result;
}
static Theorem concat_half_left(void) {
  concat_scalar_prepare();FolFold folds[12],extra[7];concat_scopes(folds,extra);
  Symbol unit=require_real_unit_interval(topology_state),g=set_in(X,unit),one=boolean.True,z=boolean.False,two=term(require_real_add(topology_state),one,one),half=unary(require_real_inv(topology_state),two),mul=require_real_mul(topology_state),le=require_real_le(topology_state),q=term(mul,X,half);
  Theorem given=logic_rewrite(logic_assume(g),unit_interval_membership(X)),bounds=logic_and_right(given),midpoint=logic_from_truth(g,topology_truth("unit-midpoint",X,Y)),mp=logic_and_right(midpoint);
  Theorem hp=topology_strict_to_weak(z,half,logic_and_left(mp)),hl=topology_strict_to_weak(half,one,logic_and_left(logic_and_right(mp)));
  Theorem lo=real_order_multiply(topology_state,z,X,half,logic_and_left(bounds),hp);
  Theorem zerotimes=topology_chain(real_eq("real-mul-comm",z,half),real_eq("real-mul-zero",half,half));
  lo=logic_rewrite(lo,proof_congruence(le,zerotimes,proof_refl(q)));
  Theorem atmost=real_order_multiply(topology_state,X,one,half,logic_and_right(bounds),hp);
  atmost=logic_rewrite(atmost,proof_congruence(le,proof_refl(q),one_times_half(half)));
  Theorem hi=topology_transitive(q,half,one,atmost,hl),typed=logic_from_truth(g,real_truth(topology_state,"real-mul-valid",X,half));
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(typed,bool_implications_conjoin(lo,hi)),unit_interval_membership(q));
  Theorem cancel=twice_half_value(X,logic_and_left(given),logic_and_right(logic_and_right(mp)));
  Theorem result=bool_implications_conjoin(member,bool_implications_conjoin(atmost,cancel));concat_end(folds,extra);return result;
}
static Theorem concat_half_right(void) {
  concat_scalar_prepare();FolFold folds[12],extra[7];concat_scopes(folds,extra);
  Symbol unit=require_real_unit_interval(topology_state),g=set_in(X,unit),one=boolean.True,z=boolean.False,add=require_real_add(topology_state),mul=require_real_mul(topology_state),sub=require_real_sub(topology_state),le=require_real_le(topology_state),lt=require_real_less(topology_state),two=term(add,one,one),half=unary(require_real_inv(topology_state),two),s=term(add,X,one),q=term(mul,s,half);
  Theorem given=logic_rewrite(logic_assume(g),unit_interval_membership(X)),bounds=logic_and_right(given),midpoint=logic_from_truth(g,topology_truth("unit-midpoint",X,Y)),mp=logic_and_right(midpoint);
  Theorem hp=topology_strict_to_weak(z,half,logic_and_left(mp));
  Theorem zeroone=topology_chain(real_eq("real-add-comm",z,one),real_eq("real-add-zero",one,one));zeroone=topology_chain(zeroone,real_one_normalized(topology_state));
  Theorem before=real_order_add(topology_state,z,X,one,logic_and_left(bounds));before=logic_rewrite(before,proof_congruence(le,zeroone,proof_refl(s)));
  Theorem after=real_order_add(topology_state,X,one,one,logic_and_right(bounds));
  Theorem lo=real_order_multiply(topology_state,one,s,half,before,hp);lo=logic_rewrite(lo,proof_congruence(le,one_times_half(half),proof_refl(q)));lo=topology_transitive(z,half,q,hp,lo);
  Theorem hi=real_order_multiply(topology_state,s,two,half,after,hp);
  Theorem cancel=logic_and_right(logic_and_right(mp));hi=logic_eq_rewrite(hi,topology_guarded_argument(le,cancel,q,true));
  Theorem typed=logic_from_truth(g,real_truth(topology_state,"real-mul-valid",s,half));
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(typed,bool_implications_conjoin(lo,hi)),unit_interval_membership(q));
  Theorem recover=twice_half_value(s,logic_from_truth(g,real_truth(topology_state,"real-add-valid",X,one)),cancel);
  recover=topology_guarded_argument(sub,recover,one,false);
  Theorem subone=topology_chain(topology_opened(sub,s,one),sum_cancel(X,one));recover=topology_equal_chain(recover,topology_exact_under(g,subone));recover=topology_equal_chain(recover,real_fixed(X,logic_and_left(given)));
  Symbol positive=term(lt,z,X),same=eq_value(X,z),strict=term(lt,half,q);
  Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(positive))),branches[2];Symbol yes=term(boolean.And,g,positive),no=term(boolean.And,g,unary(boolean.Not,positive));
  Theorem greater=strict_add(z,X,one,logic_extract(yes,positive));greater=logic_rewrite(greater,proof_congruence(lt,zeroone,proof_refl(s)));
  greater=real_strict_multiply(topology_state,one,s,half,greater,logic_weaken(yes,logic_and_left(mp)));greater=logic_rewrite(greater,proof_congruence(lt,one_times_half(half),proof_refl(q)));
  branches[0]=logic_or_intro(greater,same,true);
  Theorem xz=logic_rewrite(logic_extract(no,unary(boolean.Not,positive)),not_less(z,X));
  Theorem eq=logic_rewrite(bool_implications_conjoin(xz,logic_weaken(no,logic_and_left(bounds))),real_eq("real-le-antisymmetric",X,z));
  eq=logic_eq_rewrite(eq,topology_guarded_argument(equality_axioms.Eq,real_fixed(X,logic_weaken(no,logic_and_left(given))),unary(require_to_real(topology_state),z),false));
  eq=logic_rewrite(eq,proof_congruence(equality_axioms.Eq,proof_refl(X),zero_normalized()));
  branches[1]=logic_or_intro(eq,strict,false);
  Theorem alternatives=logic_or_cases(cases,branches[0],branches[1]);
  Theorem result=bool_implications_conjoin(member,bool_implications_conjoin(alternatives,recover));concat_end(folds,extra);return result;
}
Theorem topology_concat_selected(Symbol pair,Symbol t,Theorem valid,Theorem condition,bool right) {
  Symbol mul=require_real_mul(topology_state),sub=require_real_sub(topology_state),apply=require_graph_apply(topology_state),two=term(require_real_add(topology_state),boolean.True,boolean.True),half=unary(require_real_inv(topology_state),two),v=term(mul,two,t);
  Symbol a=term(apply,unary(boolean.P0,pair),v),b=term(apply,unary(boolean.P1,pair),term(sub,v,boolean.True)),test=term(require_real_le(topology_state),t,half);
  Theorem value=topology_implication("concat-value",pair,t,valid);
  return topology_equal_chain(value,bool_implication_transitive(condition,topology_paste_selection(test,a,b,!right)));
}
static Theorem concat_image_point(Symbol curve,Symbol q,Theorem qm,Theorem source,Theorem value) {
  Theorem same=topology_equal_chain(source,logic_eq_symmetry(value));
  Symbol image=term(require_curve_image_on(topology_state),curve,require_real_unit_interval(topology_state));
  Theorem member=curve_image_intro(curve,require_real_unit_interval(topology_state),q,qm);
  return logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(same),image,false));
}
static Theorem concat_image(void) {
  const char *deps[]={"concat-value","concat-parameters","concat-half-left","concat-half-right"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],extra[7],imagefold;concat_scopes(folds,extra);
  Symbol image=require_curve_image_on(topology_state);proof_recipes_add_constructor(image);fol_fold_begin(&imagefold,image);
  Symbol unit=require_real_unit_interval(topology_state),apply=require_graph_apply(topology_state),concat=require_concat_curve(topology_state),mul=require_real_mul(topology_state),add=require_real_add(topology_state),sub=require_real_sub(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state),one=boolean.True,z=boolean.False;
  Symbol two=term(add,one,one),half=unary(require_real_inv(topology_state),two),pair=term(boolean.Pair,X,Y),curve=term(concat,X,Y),images[]={term(image,X,unit),term(image,Y,unit)},joined=term(sets.Union2,images[0],images[1]),result_image=term(image,curve,unit);
  Symbol guard=eq_value(term(apply,X,one),term(apply,Y,z));Theorem inclusions[2];
  Symbol w=set_subset_witness(result_image,joined),h=term(boolean.And,guard,set_in(w,result_image));
  Theorem ex=logic_rewrite(logic_extract(h,set_in(w,result_image)),curve_image_member(w,curve,unit));Symbol t=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  parts=topology_matched(parts,term(boolean.And,set_in(t,unit),eq_value(w,term(apply,curve,t))));
  Theorem member=logic_and_left(parts),valid=logic_and_left(logic_rewrite(member,unit_interval_membership(t)));
  Symbol test=term(le,t,half),v=term(mul,two,t),fs[]={X,Y};
  Theorem ranges=topology_implication("concat-parameters",t,t,member),cases=logic_from_truth(h,proof_symm(bool_or_complement(test))),branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol condition=i?unary(boolean.Not,test):test,k=term(boolean.And,h,condition),q=i?term(sub,v,one):v;
    Theorem order=logic_extract(k,condition),range_condition=order;
    if(i)range_condition=topology_strict_to_weak(half,t,logic_rewrite_reverse(order,topology_opened(lt,half,t)));
    Theorem qm=logic_apply(logic_weaken(k,i?logic_and_right(ranges):logic_and_left(ranges)),range_condition);
    Theorem value=topology_concat_selected(pair,t,logic_weaken(k,valid),order,i!=0),same=topology_equal_chain(logic_weaken(k,logic_and_right(parts)),value);
    Theorem image_member=curve_image_intro(fs[i],unit,q,qm);
    image_member=logic_eq_rewrite(image_member,topology_guarded_argument(sets.In,logic_eq_symmetry(same),images[i],false));
    branches[i]=logic_rewrite_reverse(logic_or_intro(image_member,set_in(w,images[1-i]),i!=0),set_union2_membership(w,images[0],images[1]));
  }
  inclusions[0]=set_subset_intro(result_image,joined,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  w=set_subset_witness(joined,result_image);h=term(boolean.And,guard,set_in(w,joined));
  cases=logic_rewrite(logic_extract(h,set_in(w,joined)),set_union2_membership(w,images[0],images[1]));
  for(unsigned i=0;i<2;++i){
    Symbol k=term(boolean.And,h,set_in(w,images[i]));
    ex=logic_rewrite(logic_extract(k,set_in(w,images[i])),curve_image_member(w,fs[i],unit));t=fol_witness(get_thm(ex)->y,true);parts=fol_exists_eliminate(ex);
    parts=topology_matched(parts,term(boolean.And,set_in(t,unit),eq_value(w,term(apply,fs[i],t))));
    Theorem parameters=topology_implication(i?"concat-half-right":"concat-half-left",t,t,logic_and_left(parts));
    Symbol q=term(mul,i?term(add,t,one):t,half);Theorem qm=logic_and_left(parameters),rest=logic_and_right(parameters),recover=logic_and_right(rest);
    Theorem qr=logic_and_left(logic_rewrite(qm,unit_interval_membership(q)));
    if(!i){
      Theorem value=topology_concat_selected(pair,q,qr,logic_and_left(rest),false);
      value=topology_equal_chain(value,topology_guarded_argument(apply,recover,X,true));
      branches[i]=concat_image_point(curve,q,qm,logic_and_right(parts),value);
    }else{
      Symbol same=eq_value(t,z),strict=term(lt,half,q),zero_case=term(boolean.And,k,same),positive_case=term(boolean.And,k,strict);Theorem alternatives=logic_and_left(rest),answers[2];
      Theorem midpoint=logic_from_truth(zero_case,topology_truth("unit-midpoint",X,Y)),mp=logic_and_right(midpoint),hr=logic_and_left(midpoint);
      Theorem hm=logic_rewrite_reverse(bool_implications_conjoin(hr,bool_implications_conjoin(topology_strict_to_weak(z,half,logic_and_left(mp)),topology_strict_to_weak(half,one,logic_and_left(logic_and_right(mp))))),unit_interval_membership(half));
      Theorem value=topology_concat_selected(pair,half,hr,logic_from_truth(zero_case,le_reflexive(half)),false);
      value=topology_equal_chain(value,topology_guarded_argument(apply,logic_and_right(logic_and_right(mp)),X,true));
      value=topology_equal_chain(value,logic_extract(zero_case,guard));
      value=topology_equal_chain(value,topology_guarded_argument(apply,logic_eq_symmetry(logic_extract(zero_case,same)),Y,true));
      answers[0]=concat_image_point(curve,half,hm,logic_weaken(zero_case,logic_and_right(parts)),value);
      Theorem condition=logic_rewrite(logic_extract(positive_case,strict),topology_opened(lt,half,q));
      value=topology_concat_selected(pair,q,logic_weaken(positive_case,qr),condition,true);
      value=topology_equal_chain(value,topology_guarded_argument(apply,logic_weaken(positive_case,recover),Y,true));
      answers[1]=concat_image_point(curve,q,logic_weaken(positive_case,qm),logic_weaken(positive_case,logic_and_right(parts)),value);
      branches[i]=logic_or_cases(alternatives,answers[0],answers[1]);
    }
  }
  inclusions[1]=set_subset_intro(joined,result_image,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Theorem result=logic_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(result_image,joined));
  Symbol image1=require_curve_image(topology_state);Theorem unary[3];Symbol graphs[]={curve,X,Y};
  for(unsigned i=0;i<3;++i)unary[i]=topology_chain(topology_opened(image1,graphs[i],graphs[i]),proof_symm(topology_opened(image,graphs[i],unit)));
  result=logic_rewrite(result,proof_congruence(equality_axioms.Eq,proof_symm(unary[0]),proof_congruence(sets.Union2,proof_symm(unary[1]),proof_symm(unary[2]))));
  fol_fold_end(&imagefold);concat_end(folds,extra);return result;
}
