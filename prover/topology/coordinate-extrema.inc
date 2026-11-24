/* Compact coordinate extrema: metric observation, then attained minimum.
 * No Jordan separation theorem enters this independent lower-bound branch. */
static Theorem continuous_dominated(void) {
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol cont=require_real_complex_continuous(topology_state),atop=require_real_complex_continuous_at(topology_state),real=require_real(topology_state),apply=require_graph_apply(topology_state),d=require_plane_distance(topology_state);
  Symbol ch=definition_require(topology_state,&jordan_challenge("continuous-dominated")->recipe);
  ThmBody law=topology_application(get_thm(topology_opened(ch,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem given=logic_assume(g),source=logic_and_left(given),rest=logic_and_right(given),map=logic_and_left(rest),bound=logic_and_right(rest);
  Theorem sourceAll=logic_and_right(fol_rewrite(source,topology_opened(cont,X,X)));
  Theorem outer=topology_opened(cont,Y,Y);Symbol every=topology_application(get_thm(outer)->f,boolean.And).y,t=fol_witness(every,false),h=term(boolean.And,g,unary(real,t));
  Theorem local=fol_rewrite(logic_apply(fol_all_eliminate(logic_weaken(h,sourceAll),t),logic_and_right(logic_assume(h))),topology_opened(atop,X,t));
  Theorem target=topology_opened(atop,Y,t);Symbol epsall=get_thm(target)->f,e=fol_witness(epsall,false);
  ThmBody eps=topology_application(get_thm(fol_evaluate(e,fol_body(epsall,false)))->f,boolean.Impl);Symbol k=term(boolean.And,h,eps.x);
  Theorem exists=logic_apply(fol_all_eliminate(logic_weaken(k,local),e),logic_and_right(logic_assume(k)));
  Symbol delta=fol_witness(get_thm(exists)->y,true);Theorem radius=fol_exists_eliminate(exists);
  ThmBody parts=topology_application(get_thm(fol_evaluate(delta,fol_body(eps.y,true)))->f,boolean.And);Symbol allu=parts.y,u=fol_witness(allu,false);
  ThmBody ua=topology_application(get_thm(fol_evaluate(u,fol_body(allu,false)))->f,boolean.Impl);Symbol m=term(boolean.And,k,ua.x);
  Theorem near=logic_apply(fol_all_eliminate(logic_weaken(m,logic_and_right(radius)),u),logic_and_right(logic_assume(m)));
  Theorem b=fol_apply_bounded(fol_all_eliminate(logic_weaken(m,bound),term(boolean.Pair,u,t)),bool_implications_conjoin(logic_extract(m,unary(real,u)),logic_extract(m,unary(real,t))),NULL);
  Symbol dy=term(d,term(apply,Y,u),term(apply,Y,t)),dx=term(d,term(apply,X,u),term(apply,X,t));
  Theorem close=topology_weak_strict(dy,dx,e,b,near);
  Theorem all=fol_all_intro(allu,logic_curry(close));
  Theorem selected=fol_exists_intro(eps.y,delta,bool_implications_conjoin(logic_and_left(radius),all));
  Theorem at=fol_rewrite_reverse(fol_all_intro(epsall,logic_curry(selected)),target);
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(map,fol_all_intro(every,logic_curry(at))),outer);
  topology_uniform_end(folds);return result;
}
static Symbol coordinate_curve_op(unsigned i) {
  Symbol (*getters[])(DefinitionState *)={require_real_coordinate_curve,require_negative_real_coordinate_curve,require_imag_coordinate_curve,require_negative_imag_coordinate_curve};
  return getters[i](topology_state);
}
static const char *coordinate_continuity_name(unsigned i) {
  const char *names[]={"continuous-real-coordinate","continuous-negative-real-coordinate","continuous-imag-coordinate","continuous-negative-imag-coordinate"};return names[i];
}
static Symbol coordinate_observation(unsigned i,Symbol z) {
  Symbol v=unary(i/2?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),z);
  return i%2?unary(require_real_neg(topology_state),v):v;
}
static Theorem coordinate_valid(unsigned i,Symbol z) {
  if(i%2)return real_truth(topology_state,"real-neg-valid",coordinate_observation(i-1,z),coordinate_observation(i-1,z));
  return complex_truth(topology_state,i/2?"cpx-imag-valid":"cpx-real-valid",z,z);
}
static void coordinate_scopes(FolFold base[12],FolFold more[12]) {
  topology_uniform_scopes(base);
  FolOperator ops[]={{require_complex_real_part(topology_state),0,1},{require_complex_imag_part(topology_state),0,1},{require_real_neg(topology_state),0,1},
    {require_real_continuous(topology_state),0,1},{require_real_least(topology_state),0,-1},{require_real_set_minimum(topology_state),0,1},
    {require_curve_image(topology_state),0,1},{require_plane_compact(topology_state),0,1},
    {coordinate_curve_op(0),0,1},{coordinate_curve_op(1),0,1},{coordinate_curve_op(2),0,1},{coordinate_curve_op(3),0,1}};
  fol_operators_begin(more,12,ops);
}
static void coordinate_end(FolFold base[12],FolFold more[12]) {fol_operators_end(more,12);topology_uniform_end(base);}
static Symbol coordinate_body(unsigned i,Symbol f) {
  return coordinate_observation(i,term(require_graph_apply(topology_state),ctx_lift(f),context.Bvar0));
}
static Theorem signed_coordinate_value(unsigned i,Symbol f,Symbol t,Theorem real) {
  Symbol op=coordinate_curve_op(i),apply=require_graph_apply(topology_state);
  Theorem start=topology_exact_under(get_thm(real)->x,proof_congruence(apply,topology_opened(op,f,f),proof_refl(t)));
  return topology_equal_chain(start,real_graph_value(coordinate_body(i,f),t,real));
}
static Theorem signed_coordinate_distance(unsigned i,Symbol a,Symbol b) {
  Symbol le=require_real_le(topology_state),abs=require_real_abs(topology_state),sub=require_real_sub(topology_state);
  Symbol ca=coordinate_observation(i,a),cb=coordinate_observation(i,b);
  Theorem distance=actual_real_distance(ca,cb,logic_from_truth(boolean.True,coordinate_valid(i,a)),logic_from_truth(boolean.True,coordinate_valid(i,b)));
  Theorem form=topology_exact_truth(logic_close(distance));
  if(i%2) {
    Symbol x=coordinate_observation(i-1,a),y=coordinate_observation(i-1,b),atoms[]={x,y};
    Theorem norms[]={complex_coordinate_normalized(topology_state,i/2,a),complex_coordinate_normalized(topology_state,i/2,b)};
    Theorem swap=real_polynomial_equal(topology_state,term(sub,ca,cb),term(sub,y,x),2,atoms,norms);
    form=topology_chain(form,proof_diagonal_congruence(abs,swap));
    form=topology_chain(form,absolute_difference_symmetric(y,x));
  }
  Theorem full=distance_coordinates(a,b);ThmBody pair=topology_application(get_thm(full)->f,require_real_max(topology_state));
  Theorem bound=max_bound(pair.x,pair.y,i/2);
  return topology_chain(bound,proof_congruence(le,proof_symm(form),proof_symm(full)));
}
static Theorem coordinate_continuous_proof(unsigned i) {
  const char *deps[]={"continuous-dominated","real-graph-map","real-graph-value","distance-real-axis"};
  for(unsigned j=0;j<4;++j)require_topology_theorem(topology_state,jordan_challenge(deps[j]));
  (void)coordinate_valid(i,X);(void)signed_coordinate_distance(i,X,Y);
  FolFold folds[12],more[12];coordinate_scopes(folds,more);
  Symbol curve=unary(coordinate_curve_op(i),X),real=require_real(topology_state),rr=require_real_continuous(topology_state),apply=require_graph_apply(topology_state),g=unary(require_real_complex_continuous(topology_state),X),body=coordinate_body(i,X);
  Theorem rrdef=topology_opened(rr,curve,curve);Symbol all=topology_application(get_thm(rrdef)->f,boolean.And).y,t=fol_witness(all,false),h=term(boolean.And,g,unary(real,t));
  Theorem value=signed_coordinate_value(i,X,t,logic_and_right(logic_assume(h)));
  Theorem valid=fol_eq_rewrite_bounded(logic_from_truth(h,coordinate_valid(i,term(apply,X,t))),fol_predicate_congruence(logic_eq_symmetry(value),unary(real,context.Bvar0)),NULL);
  Theorem types=fol_all_intro(all,logic_curry(valid));
  /* The graph-map lemma wants the body before graph evaluation. */
  Theorem maplaw=topology_truth("real-graph-map",body,body);ThmBody mapform=topology_application(get_thm(maplaw)->f,boolean.Impl);
  t=fol_witness(mapform.x,false);h=term(boolean.And,g,unary(real,t));
  valid=logic_from_truth(h,coordinate_valid(i,term(apply,X,t)));
  Theorem alltypes=fol_all_intro(mapform.x,logic_curry(valid));
  Theorem map=logic_apply(logic_from_truth(g,maplaw),alltypes);
  map=fol_rewrite(map,proof_diagonal_congruence(require_real_complex_map(topology_state),proof_symm(topology_opened(coordinate_curve_op(i),X,X))));
  Theorem law=topology_truth("continuous-dominated",X,curve);ThmBody impl=topology_application(get_thm(law)->f,boolean.Impl),prem=topology_application(impl.x,boolean.And);
  Symbol bound=topology_application(prem.y,boolean.And).y,w=fol_witness(bound,false),a=unary(boolean.P0,w),b=unary(boolean.P1,w);
  h=term(boolean.And,g,term(boolean.And,unary(real,a),unary(real,b)));
  Theorem values[2]={signed_coordinate_value(i,X,a,logic_extract(h,unary(real,a))),signed_coordinate_value(i,X,b,logic_extract(h,unary(real,b)))};
  Symbol d=require_plane_distance(topology_state),le=require_real_le(topology_state),va=term(apply,X,a),vb=term(apply,X,b);
  Theorem change=topology_guarded_argument(d,values[0],term(apply,curve,b),false);
  change=topology_equal_chain(change,topology_guarded_argument(d,values[1],coordinate_observation(i,va),true));
  Theorem at=fol_eq_rewrite_bounded(logic_from_truth(h,signed_coordinate_distance(i,va,vb)),topology_guarded_argument(le,logic_eq_symmetry(change),term(d,va,vb),false),NULL);
  Theorem bounds=fol_all_intro(bound,logic_curry(at));
  Theorem cont=logic_apply(logic_from_truth(g,law),bool_implications_conjoin(logic_assume(g),bool_implications_conjoin(map,bounds)));
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(cont,types),rrdef);
  coordinate_end(folds,more);return result;
}
static Theorem continuous_real_coordinate(void){return coordinate_continuous_proof(0);}
static Theorem continuous_negative_real_coordinate(void){return coordinate_continuous_proof(1);}
static Theorem continuous_imag_coordinate(void){return coordinate_continuous_proof(2);}
static Theorem continuous_negative_imag_coordinate(void){return coordinate_continuous_proof(3);}
static Theorem compact_real_minimum(void) {
  const char *deps[]={"compact-bounded","compact-closed","closed-real-minimum","distance-real-axis"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],more[12],bf;coordinate_scopes(folds,more);fol_fold_begin(&bf,require_plane_bounded(topology_state));
  Symbol ch=definition_require(topology_state,&jordan_challenge("compact-real-minimum")->recipe);
  ThmBody law=topology_application(get_thm(topology_opened(ch,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem given=logic_assume(g),compact=logic_and_left(given),tail=logic_and_right(given),typed=logic_and_left(tail),ne=logic_and_right(tail);
  Theorem closed=topology_implication("compact-closed",X,X,compact),bounded=topology_implication("compact-bounded",X,X,compact);
  Theorem ex=fol_rewrite(bounded,topology_opened(require_plane_bounded(topology_state),X,X));Symbol r=fol_witness(get_thm(ex)->y,true);Theorem radius=fol_exists_eliminate(ex);
  Symbol neg=require_real_neg(topology_state),abs=require_real_abs(topology_state),le=require_real_le(topology_state),dist=require_plane_distance(topology_state),nr=unary(neg,r),all=least_lower(nr,X),w=fol_witness(all,false),h=term(boolean.And,g,set_in(w,X));
  Theorem wr=fol_rewrite(topology_subset_member(w,X,require_real_set(topology_state),logic_weaken(h,typed),logic_and_right(logic_assume(h))),real_eq("real-set-membership",w,w));
  Symbol ball=term(require_plane_ball(topology_state),boolean.False,r);
  Theorem inside=topology_subset_member(w,X,ball,logic_weaken(h,logic_and_right(radius)),logic_and_right(logic_assume(h)));
  Theorem near=logic_and_right(fol_rewrite(inside,ball_membership(w,boolean.False,r)));
  Theorem upper=topology_strict_to_weak(term(dist,w,boolean.False),r,near);
  Theorem distance=actual_real_distance(w,boolean.False,wr,logic_from_truth(h,topology_chain(real_truth(topology_state,"real-normalize-valid",boolean.False,boolean.False),proof_diagonal_congruence(require_real(topology_state),zero_normalized()))));
  Theorem zero=topology_chain(proof_diagonal_congruence(abs,real_subtract_zero(topology_state,w)),abs_input_normalized(w));
  distance=topology_equal_chain(distance,topology_exact_under(h,zero));
  upper=fol_eq_rewrite_bounded(upper,topology_guarded_argument(le,distance,r,false),NULL);
  Theorem negative=topology_transitive(unary(neg,w),unary(abs,w),r,logic_from_truth(h,abs_bound(w,true)),upper);
  Theorem lower=real_order_negated(topology_state,unary(neg,w),r,negative);
  lower=fol_rewrite(lower,proof_congruence(le,proof_refl(nr),real_negation_twice(topology_state,w)));
  lower=fol_rewrite(lower,comparison_second_normalized(le,nr,w));
  Theorem allLower=fol_all_intro(all,logic_curry(lower));
  Theorem nrReal=logic_from_truth(g,real_truth(topology_state,"real-neg-valid",r,r));
  Theorem result=topology_implication("closed-real-minimum",X,nr,bool_implications_conjoin(closed,bool_implications_conjoin(typed,bool_implications_conjoin(ne,bool_implications_conjoin(nrReal,allLower)))));
  fol_fold_end(&bf);coordinate_end(folds,more);return result;
}
/* Membership of curveImage in the standard image-on interface. */
static Theorem coordinate_image_member(Symbol p,Symbol f) {
  Theorem def=topology_opened(require_curve_image(topology_state),f,f);
  return topology_chain(proof_congruence(sets.In,proof_refl(p),def),curve_image_member(p,f,require_real_unit_interval(topology_state)));
}
static Theorem coordinate_image_intro(Symbol f,Symbol t,Theorem member) {
  Theorem at=curve_image_intro(f,require_real_unit_interval(topology_state),t,member);
  return fol_rewrite(at,proof_congruence(sets.In,proof_refl(term(require_graph_apply(topology_state),f,t)),proof_symm(topology_opened(require_curve_image(topology_state),f,f))));
}
static Theorem real_curve_minimum(void) {
  const char *deps[]={"compact-real-minimum","continuous-curve-compact","curve-endpoints"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],more[12];coordinate_scopes(folds,more);
  Symbol rr=require_real_continuous(topology_state),g=unary(rr,X),image=unary(require_curve_image(topology_state),X),reals=require_real_set(topology_state);
  Theorem parts=fol_rewrite(logic_assume(g),topology_opened(rr,X,X));
  Theorem compact=topology_implication("continuous-curve-compact",X,X,logic_and_left(parts));
  Symbol w=set_subset_witness(image,reals),h=term(boolean.And,g,set_in(w,image));
  Theorem ex=fol_rewrite(logic_and_right(logic_assume(h)),coordinate_image_member(w,X));Symbol t=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex);
  Theorem tr=logic_and_left(fol_rewrite(logic_and_left(witness),unit_interval_membership(t)));
  Theorem vr=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,logic_and_right(parts)),t),tr,NULL);
  Theorem wm=fol_eq_rewrite_bounded(real_member(vr,term(require_graph_apply(topology_state),X,t)),topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(witness)),reals,false),NULL);
  Theorem typed=set_subset_intro(image,reals,logic_curry(wm));
  Theorem end=logic_and_left(logic_from_truth(g,topology_truth("curve-endpoints",X,X)));
  Theorem nonempty=set_member_nonempty(image,term(require_graph_apply(topology_state),X,boolean.False),end);
  Theorem result=topology_implication("compact-real-minimum",image,image,bool_implications_conjoin(compact,bool_implications_conjoin(typed,nonempty)));
  coordinate_end(folds,more);return result;
}
/* Each signed observation has an attained minimum. Return its parameter and
 * least-member law; these are temporary applications, not retained recipes. */
static Theorem coordinate_minimum(unsigned i,Symbol f,Theorem continuous,Symbol *parameter,Theorem *atParameter) {
  Symbol curve=unary(coordinate_curve_op(i),f),image=unary(require_curve_image(topology_state),curve);
  Theorem rr=topology_implication(coordinate_continuity_name(i),f,f,continuous);
  Theorem minimum=topology_implication("real-curve-minimum",curve,curve,rr);
  Symbol m=unary(require_real_set_minimum(topology_state),image);
  Theorem least=fol_rewrite(minimum,topology_opened(require_real_least(topology_state),m,image));
  Theorem ex=fol_rewrite(logic_and_left(logic_and_right(least)),coordinate_image_member(m,curve));
  *parameter=fol_witness(get_thm(ex)->y,true);*atParameter=fol_exists_eliminate(ex);
  return least;
}
static Theorem curve_coordinate_extrema(void) {
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(coordinate_continuity_name(i)));
  require_topology_theorem(topology_state,jordan_challenge("real-curve-minimum"));
  FolFold folds[12],more[12],ef;coordinate_scopes(folds,more);fol_fold_begin(&ef,require_coordinate_extrema(topology_state));
  Symbol cont=require_real_complex_continuous(topology_state),imageop=require_curve_image(topology_state),apply=require_graph_apply(topology_state),le=require_real_le(topology_state),g=unary(cont,X),image=unary(imageop,X),points[4],params[4];Theorem minima[4],witnesses[4],members[4],values[4];
  Theorem continuous=logic_assume(g);
  for(unsigned i=0;i<4;++i) {
    minima[i]=coordinate_minimum(i,X,continuous,&params[i],&witnesses[i]);points[i]=term(apply,X,params[i]);
    members[i]=coordinate_image_intro(X,params[i],logic_and_left(witnesses[i]));
    Theorem tr=logic_and_left(fol_rewrite(logic_and_left(witnesses[i]),unit_interval_membership(params[i])));
    values[i]=topology_equal_chain(logic_and_right(witnesses[i]),signed_coordinate_value(i,X,params[i],tr));
  }
  Symbol tuple=term(boolean.Pair,term(boolean.Pair,points[0],points[1]),term(boolean.Pair,points[2],points[3]));
  Theorem def=topology_opened(require_coordinate_extrema(topology_state),image,tuple);ThmBody body=topology_application(get_thm(def)->f,boolean.And),tail=topology_application(body.y,boolean.And);
  Symbol all=tail.y,p=fol_witness(all,false),h=term(boolean.And,g,set_in(p,image));
  Theorem ex=fol_rewrite(logic_and_right(logic_assume(h)),coordinate_image_member(p,X));Symbol t=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  Theorem tr=logic_and_left(fol_rewrite(logic_and_left(at),unit_interval_membership(t)));Theorem bounds[4];
  for(unsigned i=0;i<4;++i) {
    Symbol curve=unary(coordinate_curve_op(i),X),v=term(apply,curve,t);
    Theorem vm=coordinate_image_intro(curve,t,logic_and_left(at));
    Theorem lower=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,logic_and_right(logic_and_right(minima[i]))),v),vm,NULL);
    Theorem val=signed_coordinate_value(i,X,t,tr);
    Symbol observation=coordinate_observation(i,context.Bvar0);
    val=topology_equal_chain(val,fol_object_congruence(logic_eq_symmetry(logic_and_right(at)),observation));
    Theorem change=topology_guarded_argument(le,logic_weaken(h,values[i]),v,false);
    change=topology_equal_chain(change,topology_guarded_argument(le,val,coordinate_observation(i,points[i]),true));
    lower=fol_eq_rewrite_bounded(lower,change,NULL);
    if(i%2) {
      Symbol a=coordinate_observation(i-1,points[i]),b=coordinate_observation(i-1,p),neg=require_real_neg(topology_state);
      lower=real_order_negated(topology_state,unary(neg,a),unary(neg,b),lower);
      Theorem aa=topology_chain(real_negation_twice(topology_state,a),complex_coordinate_normalized(topology_state,i/2,points[i]));
      Theorem bb=topology_chain(real_negation_twice(topology_state,b),complex_coordinate_normalized(topology_state,i/2,p));
      lower=fol_rewrite(lower,proof_congruence(le,bb,aa));
    }
    bounds[i]=lower;
  }
  Theorem every=fol_all_intro(all,logic_curry(bool_implications_conjoin(bool_implications_conjoin(bounds[0],bounds[1]),bool_implications_conjoin(bounds[2],bounds[3]))));
  Theorem compact=topology_implication("continuous-curve-compact",X,X,continuous);
  Theorem typed=logic_and_left(fol_rewrite(compact,topology_opened(require_plane_compact(topology_state),image,image)));
  Theorem props=bool_implications_conjoin(typed,bool_implications_conjoin(bool_implications_conjoin(bool_implications_conjoin(members[0],members[1]),bool_implications_conjoin(members[2],members[3])),every));
  Theorem extrema=fol_rewrite_reverse(topology_matched(props,get_thm(def)->f),def);
  Symbol ch=definition_require(topology_state,&jordan_challenge("curve-coordinate-extrema")->recipe);ThmBody law=topology_application(get_thm(topology_opened(ch,X,Y))->f,boolean.Impl);
  Theorem result=fol_exists_intro(law.y,tuple,extrema);
  fol_fold_end(&ef);coordinate_end(folds,more);return result;
}
static Theorem closed_curve_coordinate_extrema(void) {
  require_topology_theorem(topology_state,jordan_challenge("curve-coordinate-extrema"));
  Symbol simple=require_simple_closed_curve(topology_state),g=unary(simple,X);
  Theorem cont=logic_and_left(fol_rewrite(logic_assume(g),topology_opened(simple,X,X)));
  return topology_implication("curve-coordinate-extrema",X,X,cont);
}
