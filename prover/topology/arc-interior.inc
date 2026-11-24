/* Removing both endpoints of an injective arc leaves a connected set. For
 * each two image points, use the closed parameter interval between their
 * preimages; injectivity keeps its image away from the deleted endpoints. */
static Theorem arc_interior_parameter(Symbol f,Symbol point,Theorem member) {
  Symbol image=unary(require_curve_image(topology_state),f),apply=require_graph_apply(topology_state),unit=require_real_unit_interval(topology_state),on=require_curve_image_on(topology_state);
  Symbol ends=set_upair(term(apply,f,boolean.False),term(apply,f,boolean.True));
  Theorem parts=fol_rewrite(member,set_difference_membership(point,image,ends));
  Theorem change=topology_chain(topology_opened(require_curve_image(topology_state),f,f),proof_symm(topology_opened(on,f,unit)));
  Theorem inImage=fol_rewrite(logic_and_left(parts),proof_congruence(sets.In,proof_refl(point),change));
  Theorem ex=fol_rewrite(inImage,curve_image_member(point,f,unit));
  return fol_exists_eliminate(ex);
}
static Theorem arc_parameter_injective(Symbol f,Symbol a,Symbol b,Theorem injective,Theorem am,Theorem bm,Theorem values) {
  Theorem all=fol_rewrite(injective,topology_opened(require_graph_injective_on(topology_state),f,require_real_unit_interval(topology_state)));
  Theorem rule=fol_all_eliminate(all,term(boolean.Pair,a,b));
  rule=fol_apply_bounded(rule,bool_implications_conjoin(am,bm),NULL);
  return fol_apply_bounded(rule,values,NULL);
}
PROFILE_STATIC_PROOF(arc_interior_connected,(void),()) {
  const char *deps[]={"connected-by-subsets","interval-connected","interval-endpoints","continuous-image-connected"};
  for(unsigned j=0;j<4;++j)require_topology_theorem(topology_state,jordan_challenge(deps[j]));
  const char *rd[]={"real-le-linear","real-le-transitive","real-le-antisymmetric","real-normalize","real-set-membership"};
  for(unsigned j=0;j<5;++j)require_real_theorem(topology_state,real_challenge(rd[j]));
  FolFold uniform[12],extra[9];topology_uniform_scopes(uniform);
  Symbol arc=require_plane_arc(topology_state),on=require_curve_image_on(topology_state),imageOp=require_curve_image(topology_state),apply=require_graph_apply(topology_state),connected=require_plane_connected(topology_state),intervalOp=require_real_interval(topology_state),inj=require_graph_injective_on(topology_state),cont=require_real_complex_continuous(topology_state),unit=require_real_unit_interval(topology_state),plane=require_complex_set(topology_state);
  Symbol ops[]={arc,on,imageOp,apply,connected,intervalOp,inj,cont,require_select(topology_state)};
  for(unsigned j=0;j<9;++j){proof_recipes_add_constructor(ops[j]);fol_fold_begin(extra+j,ops[j]);}
  fol_prove_constant(unit);
  Symbol g=unary(arc,X),image=unary(imageOp,X),ends=set_upair(term(apply,X,boolean.False),term(apply,X,boolean.True)),interior=set_difference(image,ends),le=require_real_le(topology_state);
  Theorem properties=fol_rewrite(logic_assume(g),topology_opened(arc,X,X)),continuous=logic_and_left(properties),injective=logic_and_right(properties);
  Theorem imageDef=topology_chain(topology_opened(imageOp,X,X),proof_symm(topology_opened(on,X,unit)));
  Theorem unitEnds=topology_implication("interval-endpoints",boolean.False,boolean.True,topology_strict_to_weak(boolean.False,boolean.True,logic_from_truth(g,real_one_positive(topology_state))));
  Theorem unitDef=topology_chain(topology_opened(intervalOp,boolean.False,boolean.True),proof_symm(topology_opened(unit,X,Y))),em[2];
  for(unsigned j=0;j<2;++j)em[j]=fol_rewrite(j?logic_and_right(unitEnds):logic_and_left(unitEnds),proof_congruence(sets.In,j?real_one_normalized(topology_state):zero_normalized(),unitDef));
  Symbol z=set_subset_witness(interior,plane),h=term(boolean.And,g,set_in(z,interior));
  Theorem chosen=arc_interior_parameter(X,z,logic_and_right(logic_assume(h)));ThmBody shape=topology_application(get_thm(chosen)->y,boolean.And);Symbol p=topology_application(shape.x,sets.In).x;
  Theorem point=topology_curve_map_output(X,p,logic_weaken(h,continuous),real_member(logic_and_left(fol_rewrite(logic_and_left(chosen),unit_interval_membership(p))),p));
  point=fol_eq_rewrite_bounded(point,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(chosen)),plane,false),NULL);
  Theorem typed=set_subset_intro(interior,plane,logic_curry(point));
  Theorem criterion=topology_truth("connected-by-subsets",interior,interior);ThmBody law=topology_application(get_thm(criterion)->f,boolean.Impl);
  Symbol all=topology_application(law.x,boolean.And).y,w=fol_witness(all,false),x[2]={unary(boolean.P0,w),unary(boolean.P1,w)};
  ThmBody at=topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);h=term(boolean.And,g,at.x);
  Theorem members[2]={logic_and_left(logic_and_right(logic_assume(h))),logic_and_right(logic_and_right(logic_assume(h)))},parameters[2],units[2],pr[2],values[2],absent[2];Symbol param[2];
  for(unsigned j=0;j<2;++j){
    parameters[j]=arc_interior_parameter(X,x[j],members[j]);shape=topology_application(get_thm(parameters[j])->y,boolean.And);param[j]=topology_application(shape.x,sets.In).x;
    units[j]=logic_and_left(parameters[j]);pr[j]=fol_rewrite(units[j],unit_interval_membership(param[j]));values[j]=logic_and_right(parameters[j]);
    absent[j]=logic_and_right(fol_rewrite(members[j],set_difference_membership(x[j],image,ends)));
  }
  Theorem cases=logic_from_truth(h,real_truth(topology_state,"real-le-linear",param[0],param[1])),branches[2];
  for(unsigned branch=0;branch<2;++branch){
    unsigned lo=branch,hi=1-branch;Symbol a=param[lo],b=param[hi],k=term(boolean.And,h,term(le,a,b)),interval=term(intervalOp,a,b),region=term(on,X,interval);
    Theorem endpointMembers=topology_implication("interval-endpoints",a,b,logic_and_right(logic_assume(k))),inside[2];
    for(unsigned j=0;j<2;++j){unsigned source=j?hi:lo;Theorem tm=j?logic_and_right(endpointMembers):logic_and_left(endpointMembers);
      tm=fol_eq_rewrite_bounded(tm,topology_guarded_argument(sets.In,real_fixed(param[source],logic_weaken(k,logic_and_left(pr[source]))),interval,false),NULL);
      inside[source]=curve_image_intro(X,interval,param[source],tm);
      inside[source]=fol_eq_rewrite_bounded(inside[source],topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(k,values[source])),region,false),NULL);
    }
    Theorem connectedRegion=topology_implication("continuous-image-connected",X,interval,bool_implications_conjoin(logic_weaken(k,continuous),bool_implications_conjoin(logic_from_truth(k,interval_subset_reals(a,b)),logic_from_truth(k,topology_truth("interval-connected",a,b)))));
    Symbol q=set_subset_witness(region,interior),l=term(boolean.And,k,set_in(q,region));
    Theorem ex=fol_rewrite(logic_and_right(logic_assume(l)),curve_image_member(q,X,interval));Symbol t=fol_witness(get_thm(ex)->y,true);Theorem ti=fol_exists_eliminate(ex);ti=topology_matched(ti,term(boolean.And,set_in(t,interval),eq_value(q,term(apply,X,t))));
    Theorem tb=fol_rewrite(logic_and_left(ti),topology_interval_member(t,a,b)),bounds=logic_and_right(tb);
    Theorem lower=topology_transitive(boolean.False,a,t,logic_weaken(l,logic_and_left(logic_and_right(pr[lo]))),logic_and_left(bounds));
    Theorem upper=topology_transitive(t,b,boolean.True,logic_and_right(bounds),logic_weaken(l,logic_and_right(logic_and_right(pr[hi]))));
    Theorem inUnit=fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(tb),bool_implications_conjoin(lower,upper)),unit_interval_membership(t));
    Theorem inImage=curve_image_intro(X,unit,t,inUnit);inImage=fol_rewrite_reverse(inImage,proof_congruence(sets.In,proof_refl(term(apply,X,t)),imageDef));
    inImage=fol_eq_rewrite_bounded(inImage,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(ti)),image,false),NULL);
    Symbol bad=term(boolean.And,l,set_in(q,ends));Theorem endCases=fol_rewrite(logic_and_right(logic_assume(bad)),set_upair_membership(q,term(apply,X,boolean.False),term(apply,X,boolean.True))),contradictions[2];
    for(unsigned j=0;j<2;++j){
      Symbol e=j?boolean.True:boolean.False,eq=eq_value(q,term(apply,X,e)),m=term(boolean.And,bad,eq);unsigned source=j?hi:lo;
      Theorem same=topology_equal_chain(logic_eq_symmetry(logic_weaken(m,logic_and_right(ti))),logic_and_right(logic_assume(m)));
      same=arc_parameter_injective(X,t,e,logic_weaken(m,injective),logic_weaken(m,inUnit),logic_weaken(m,em[j]),same);
      Theorem toward=fol_eq_rewrite_bounded(logic_weaken(m,j?logic_and_right(bounds):logic_and_left(bounds)),topology_guarded_argument(le,same,param[source],!j),NULL);
      Theorem back=logic_weaken(m,j?logic_and_right(logic_and_right(pr[source])):logic_and_left(logic_and_right(pr[source])));
      Theorem eqp=fol_rewrite(bool_implications_conjoin(j?back:toward,j?toward:back),real_eq("real-le-antisymmetric",param[source],e));
      eqp=fol_eq_rewrite_bounded(eqp,topology_guarded_argument(equality_axioms.Eq,real_fixed(param[source],logic_weaken(m,logic_and_left(pr[source]))),unary(require_to_real(topology_state),e),false),NULL);
      eqp=fol_rewrite(eqp,proof_congruence(equality_axioms.Eq,proof_refl(param[source]),j?real_one_normalized(topology_state):zero_normalized()));
      Theorem value=topology_equal_chain(logic_weaken(m,values[source]),topology_guarded_argument(apply,eqp,X,true));
      Theorem endMember=logic_or_intro(value,eq_value(x[source],term(apply,X,j?boolean.False:boolean.True)),j);
      endMember=fol_rewrite_reverse(endMember,set_upair_membership(x[source],term(apply,X,boolean.False),term(apply,X,boolean.True)));
      contradictions[j]=logic_contradiction(endMember,logic_weaken(m,absent[source]),boolean.False);
    }
    Theorem absentEnds=topology_negate_after_contradiction(logic_or_cases(endCases,contradictions[0],contradictions[1]));
    Theorem inInterior=fol_rewrite_reverse(bool_implications_conjoin(inImage,absentEnds),set_difference_membership(q,image,ends));
    Theorem contained=set_subset_intro(region,interior,logic_curry(inInterior));
    branches[branch]=fol_exists_intro(at.y,region,bool_implications_conjoin(connectedRegion,bool_implications_conjoin(contained,bool_implications_conjoin(inside[0],inside[1]))));
  }
  Theorem every=fol_all_intro(all,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Theorem result=fol_apply_bounded(logic_from_truth(g,criterion),bool_implications_conjoin(typed,every),NULL);
  for(int j=8;j>=0;--j)fol_fold_end(extra+j);
  topology_uniform_end(uniform);return result;
}
PROFILE_STATIC_PROOF(arc_interior_nonempty,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("unit-midpoint"));
  require_topology_theorem(topology_state,jordan_challenge("interval-endpoints"));
  FolFold uniform[12],folds[4];topology_uniform_scopes(uniform);
  Symbol arc=require_plane_arc(topology_state),apply=require_graph_apply(topology_state),imageOp=require_curve_image(topology_state),on=require_curve_image_on(topology_state),unit=require_real_unit_interval(topology_state),ops[]={arc,apply,imageOp,on};
  for(unsigned j=0;j<4;++j){proof_recipes_add_constructor(ops[j]);fol_fold_begin(folds+j,ops[j]);}
  fol_prove_constant(unit);
  Symbol g=unary(arc,X),image=unary(imageOp,X),ends=set_upair(term(apply,X,boolean.False),term(apply,X,boolean.True)),interior=set_difference(image,ends);
  Theorem arcParts=fol_rewrite(logic_assume(g),topology_opened(arc,X,X));
  Theorem middle=logic_from_truth(g,topology_truth("unit-midpoint",X,Y));ThmBody shape=topology_application(get_thm(middle)->y,boolean.And);Symbol half=topology_application(shape.x,require_real(topology_state)).x;
  Theorem low=logic_and_left(logic_and_right(middle)),high=logic_and_left(logic_and_right(logic_and_right(middle)));
  Theorem member=fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(middle),bool_implications_conjoin(topology_strict_to_weak(boolean.False,half,low),topology_strict_to_weak(half,boolean.True,high))),unit_interval_membership(half));
  Symbol v=term(apply,X,half),h=term(boolean.And,g,set_in(v,ends));
  Theorem endCases=fol_rewrite(logic_and_right(logic_assume(h)),set_upair_membership(v,term(apply,X,boolean.False),term(apply,X,boolean.True))),branches[2];
  Theorem unitEnds=topology_implication("interval-endpoints",boolean.False,boolean.True,topology_strict_to_weak(boolean.False,boolean.True,logic_from_truth(g,real_one_positive(topology_state))));
  Theorem ud=topology_chain(topology_opened(require_real_interval(topology_state),boolean.False,boolean.True),proof_symm(topology_opened(unit,X,Y)));
  for(unsigned j=0;j<2;++j){
    Symbol e=j?boolean.True:boolean.False,k=term(boolean.And,h,eq_value(v,term(apply,X,e)));
    Theorem endpoint=fol_rewrite(j?logic_and_right(unitEnds):logic_and_left(unitEnds),proof_congruence(sets.In,j?real_one_normalized(topology_state):zero_normalized(),ud));
    Theorem equal=arc_parameter_injective(X,half,e,logic_weaken(k,logic_and_right(arcParts)),logic_weaken(k,member),logic_weaken(k,endpoint),logic_and_right(logic_assume(k)));
    Theorem different=topology_strict_unequal(j?half:boolean.False,j?boolean.True:half,logic_weaken(k,j?high:low));
    if(!j)equal=logic_eq_symmetry(equal);
    branches[j]=logic_contradiction(equal,different,boolean.False);
  }
  Theorem absent=topology_negate_after_contradiction(logic_or_cases(endCases,branches[0],branches[1]));
  Theorem inImage=curve_image_intro(X,unit,half,member),id=topology_chain(topology_opened(imageOp,X,X),proof_symm(topology_opened(on,X,unit)));
  inImage=fol_rewrite_reverse(inImage,proof_congruence(sets.In,proof_refl(v),id));
  Theorem inside=fol_rewrite_reverse(bool_implications_conjoin(inImage,absent),set_difference_membership(v,image,ends));
  Theorem result=set_member_nonempty(interior,v,inside);
  for(int j=3;j>=0;--j)fol_fold_end(folds+j);
  topology_uniform_end(uniform);return result;
}

/* This is a continuity argument, independent of grids and polygon incidence.
 * Approximate a parameter by an interior one, then use injectivity to exclude
 * the two endpoint values. The same law handles both endpoint limits. */
PROFILE_STATIC_PROOF(arc_interior_closure,(void),()) {
  const char *deps[]={"interval-interior-approximation","interval-endpoints"};
  for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold uniform[12],folds[12];topology_uniform_scopes(uniform);
  Symbol arc=require_plane_arc(topology_state),imageOp=require_curve_image(topology_state),on=require_curve_image_on(topology_state),apply=require_graph_apply(topology_state),continuous=require_real_complex_continuous(topology_state),atop=require_real_complex_continuous_at(topology_state),closure=require_plane_closure(topology_state),inj=require_graph_injective_on(topology_state),real=require_real(topology_state),lt=require_real_less(topology_state),distance=require_plane_distance(topology_state),select=require_select(topology_state),unit=require_real_unit_interval(topology_state),plane=require_complex_set(topology_state);
  FolOperator ops[]={{arc,0,1},{imageOp,0,1},{on,0,-1},{apply,0,-1},{continuous,0,1},{atop,0,-1},{closure,0,1},{inj,0,-1},{real,0,1},{lt,0,-1},{distance,0,-1},{select,2,-1}};fol_operators_begin(folds,12,ops);fol_prove_constant(unit);
  Symbol g=unary(arc,X),im=unary(imageOp,X),ends=set_upair(term(apply,X,boolean.False),term(apply,X,boolean.True)),interior=set_difference(im,ends),closed=unary(closure,interior),p=set_subset_witness(im,closed),h=term(boolean.And,g,set_in(p,im));
  Theorem properties=fol_rewrite(logic_assume(g),topology_opened(arc,X,X)),cont=logic_and_left(properties),injective=logic_and_right(properties);
  Theorem imageDef=topology_chain(topology_opened(imageOp,X,X),proof_symm(topology_opened(on,X,unit)));
  Theorem inImage=fol_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(p),imageDef));
  Theorem preimage=fol_rewrite(inImage,curve_image_member(p,X,unit));Symbol t=fol_witness(get_thm(preimage)->y,true);Theorem source=fol_exists_eliminate(preimage),tm=logic_and_left(source),value=logic_and_right(source),tb=fol_rewrite(tm,unit_interval_membership(t));
  Theorem pt=topology_curve_map_output(X,t,logic_weaken(h,cont),real_member(logic_and_left(tb),t));
  pt=fol_eq_rewrite_bounded(pt,topology_guarded_argument(sets.In,logic_eq_symmetry(value),plane,false),NULL);
  Theorem definition=closure_member(p,interior);Symbol all=topology_application(get_thm(definition)->f,boolean.And).y,e=fol_witness(all,false);
  ThmBody eps=topology_application(get_thm(fol_evaluate(e,fol_body(all,false)))->f,boolean.Impl);Symbol k=term(boolean.And,h,eps.x);
  Theorem continuousParts=fol_rewrite(logic_weaken(k,cont),topology_opened(continuous,X,X));
  Theorem local=fol_apply_bounded(fol_all_eliminate(logic_and_right(continuousParts),t),logic_weaken(k,logic_and_left(tb)),NULL);
  local=fol_rewrite(local,topology_opened(atop,X,t));
  Theorem ex=fol_apply_bounded(fol_all_eliminate(local,e),logic_and_right(logic_assume(k)),NULL);Symbol delta=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex),radius=logic_and_left(chosen),bound=logic_and_right(chosen);
  Theorem one=logic_from_truth(k,real_one_positive(topology_state));
  Theorem approx=topology_implication("interval-interior-approximation",term(boolean.Pair,boolean.False,boolean.True),term(boolean.Pair,t,delta),bool_implications_conjoin(one,bool_implications_conjoin(logic_weaken(k,logic_and_right(tb)),logic_and_right(radius))));
  Symbol u=fol_witness(get_thm(approx)->y,true);Theorem near=fol_exists_eliminate(approx),ur=logic_and_left(near),tail=logic_and_right(near),strict=logic_and_left(tail),close=logic_and_right(tail);
  Theorem um=fol_rewrite_reverse(bool_implications_conjoin(ur,bool_implications_conjoin(topology_strict_to_weak(boolean.False,u,logic_and_left(strict)),topology_strict_to_weak(u,boolean.True,logic_and_right(strict)))),unit_interval_membership(u));
  Symbol q=term(apply,X,u);
  Theorem metric=fol_apply_bounded(fol_all_eliminate(bound,u),bool_implications_conjoin(ur,close),NULL);
  metric=fol_eq_rewrite_bounded(metric,topology_guarded_argument(lt,topology_guarded_argument(distance,logic_eq_symmetry(logic_weaken(k,value)),q,true),e,false),NULL);
  Theorem qt=topology_curve_map_output(X,u,logic_weaken(k,cont),real_member(ur,u));
  Theorem inBall=fol_rewrite_reverse(bool_implications_conjoin(qt,metric),ball_membership(q,p,e));
  Theorem unitEnds=topology_implication("interval-endpoints",boolean.False,boolean.True,topology_strict_to_weak(boolean.False,boolean.True,one));
  Theorem unitDef=topology_chain(topology_opened(require_real_interval(topology_state),boolean.False,boolean.True),proof_symm(topology_opened(unit,X,Y)));
  Symbol bad=term(boolean.And,k,set_in(q,ends));Theorem cases=fol_rewrite(logic_and_right(logic_assume(bad)),set_upair_membership(q,term(apply,X,boolean.False),term(apply,X,boolean.True))),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol endpoint=i?boolean.True:boolean.False,l=term(boolean.And,bad,eq_value(q,term(apply,X,endpoint)));
    Theorem endpointMember=fol_rewrite(i?logic_and_right(unitEnds):logic_and_left(unitEnds),proof_congruence(sets.In,i?real_one_normalized(topology_state):zero_normalized(),unitDef));
    Theorem same=arc_parameter_injective(X,u,endpoint,logic_weaken(l,injective),logic_weaken(l,um),logic_weaken(l,endpointMember),logic_and_right(logic_assume(l)));
    Theorem different=topology_strict_unequal(i?u:boolean.False,i?boolean.True:u,logic_weaken(l,i?logic_and_right(strict):logic_and_left(strict)));
    branches[i]=logic_contradiction(i?same:logic_eq_symmetry(same),different,boolean.False);
  }
  Theorem absent=topology_negate_after_contradiction(logic_or_cases(cases,branches[0],branches[1]));
  Theorem inWhole=curve_image_intro(X,unit,u,um);inWhole=fol_rewrite_reverse(inWhole,proof_congruence(sets.In,proof_refl(q),imageDef));
  Theorem inInterior=fol_rewrite_reverse(bool_implications_conjoin(inWhole,absent),set_difference_membership(q,im,ends));
  Theorem exists=fol_exists_intro(eps.y,q,bool_implications_conjoin(inBall,inInterior));
  Theorem every=fol_all_intro(all,logic_curry(exists));
  Theorem member=fol_rewrite_reverse(bool_implications_conjoin(pt,every),definition);
  Theorem result=set_subset_intro(im,closed,logic_curry(member));
  fol_operators_end(folds,12);topology_uniform_end(uniform);return result;
}
