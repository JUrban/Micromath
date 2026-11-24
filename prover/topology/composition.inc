static Theorem compose_value(void) {
  require_topology_theorem(topology_state,jordan_challenge("reparam-value"));
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol f=unary(boolean.P0,X),inner=unary(boolean.P1,X),apply=require_graph_apply(topology_state),compose=require_compose_curve(topology_state),g=unary(require_real(topology_state),Y);
  Symbol body=term(apply,ctx_lift(inner),context.Bvar0);
  Theorem result=topology_implication("reparam-value",term(boolean.Pair,f,Y),body,logic_assume(g));
  result=topology_matched(result,eq_value(term(apply,term(compose,f,inner),Y),term(apply,f,term(apply,inner,Y))));
  topology_uniform_end(folds);return result;
}
static Theorem continuous_compose(void) {
  require_topology_theorem(topology_state,jordan_challenge("reparam-map"));require_topology_theorem(topology_state,jordan_challenge("compose-value"));
  require_topology_theorem(topology_state,jordan_challenge("distance-real-axis"));require_real_theorem(topology_state,real_challenge("real-normalize"));
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol continuous=require_real_complex_continuous(topology_state),rr=require_real_continuous(topology_state),compose=require_compose_curve(topology_state),real=require_real(topology_state),apply=require_graph_apply(topology_state),atop=require_real_complex_continuous_at(topology_state),lt=require_real_less(topology_state),d=require_plane_distance(topology_state);
  Symbol g=term(boolean.And,unary(continuous,X),unary(rr,Y)),curve=term(compose,X,Y),body=term(apply,ctx_lift(Y),context.Bvar0);
  Theorem inner=logic_rewrite(logic_extract(g,unary(rr,Y)),topology_opened(rr,Y,Y)),types=logic_and_right(inner);
  Theorem outermap=logic_and_left(logic_rewrite(logic_extract(g,unary(continuous,X)),topology_opened(continuous,X,X)));
  Theorem premise=bool_implications_conjoin(outermap,types);
  Theorem typed=topology_implication("reparam-map",X,body,premise);
  typed=topology_matched(typed,unary(require_real_complex_map(topology_state),curve));
  Theorem outer=topology_opened(continuous,curve,curve);Symbol every=topology_application(get_thm(outer)->f,boolean.And).y,t=fol_witness(every,false),h=term(boolean.And,g,unary(real,t)),gt=term(apply,Y,t);
  Theorem tr=logic_apply(fol_all_eliminate(logic_weaken(h,types),t),logic_extract(h,unary(real,t)));
  Theorem outer_cont=logic_and_right(logic_rewrite(logic_extract(h,unary(continuous,X)),topology_opened(continuous,X,X)));
  outer_cont=logic_rewrite(logic_apply(fol_all_eliminate(outer_cont,gt),tr),topology_opened(atop,X,gt));
  Theorem inner_cont=logic_and_right(logic_rewrite(logic_weaken(h,logic_and_left(inner)),topology_opened(continuous,Y,Y)));
  inner_cont=logic_rewrite(logic_apply(fol_all_eliminate(inner_cont,t),logic_extract(h,unary(real,t))),topology_opened(atop,Y,t));
  Theorem localdef=topology_opened(atop,curve,t);Symbol epsall=get_thm(localdef)->f,e=fol_witness(epsall,false);
  ThmBody eps=topology_application(get_thm(fol_evaluate(e,fol_body(epsall,false)))->f,boolean.Impl);Symbol k=term(boolean.And,h,eps.x);
  Theorem middle=logic_apply(fol_all_eliminate(logic_weaken(k,outer_cont),e),logic_extract(k,eps.x));
  Symbol eta=fol_witness(get_thm(middle)->y,true);Theorem middle_parts=fol_exists_eliminate(middle);
  Theorem radius=logic_apply(fol_all_eliminate(logic_weaken(k,inner_cont),eta),logic_and_left(middle_parts));
  Symbol delta=fol_witness(get_thm(radius)->y,true);Theorem radius_parts=fol_exists_eliminate(radius);
  ThmBody target=topology_application(get_thm(fol_evaluate(delta,fol_body(eps.y,true)))->f,boolean.And);Symbol allu=target.y,u=fol_witness(allu,false);
  ThmBody ua=topology_application(get_thm(fol_evaluate(u,fol_body(allu,false)))->f,boolean.Impl);Symbol m=term(boolean.And,k,ua.x),gu=term(apply,Y,u);
  Theorem ur=logic_apply(fol_all_eliminate(logic_weaken(m,types),u),logic_extract(m,unary(real,u)));
  Theorem near=fol_all_eliminate(logic_weaken(m,logic_and_right(radius_parts)),u);
  near=logic_apply(near,topology_matched(logic_extract(m,ua.x),topology_application(get_thm(near)->y,boolean.Impl).x));
  Theorem distance=actual_real_distance(gu,gt,ur,logic_weaken(m,tr));
  near=logic_eq_rewrite(near,topology_guarded_argument(lt,distance,eta,false));
  Theorem close=fol_all_eliminate(logic_weaken(m,logic_and_right(middle_parts)),gu);
  close=logic_apply(close,topology_matched(bool_implications_conjoin(ur,near),topology_application(get_thm(close)->y,boolean.Impl).x));
  Theorem values[2];Symbol points[]={u,t};
  for(unsigned i=0;i<2;++i)values[i]=topology_implication("compose-value",term(boolean.Pair,X,Y),points[i],logic_extract(m,unary(real,points[i])));
  Theorem change=topology_guarded_argument(d,values[0],term(apply,curve,t),false);
  change=topology_equal_chain(change,topology_guarded_argument(d,values[1],term(apply,X,gu),true));
  close=logic_eq_rewrite(close,topology_guarded_argument(lt,logic_eq_symmetry(change),e,false));
  Theorem all=fol_all_intro(allu,logic_curry(close));
  Theorem exists=fol_exists_intro(eps.y,delta,bool_implications_conjoin(logic_and_left(radius_parts),all));
  Theorem at=logic_rewrite_reverse(fol_all_intro(epsall,logic_curry(exists)),localdef);
  Theorem everywhere=fol_all_intro(every,logic_curry(at));
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,everywhere),get_thm(outer)->f),outer);
  topology_uniform_end(folds);return result;
}
static Theorem affine_real_continuous(void) {
  require_topology_theorem(topology_state,jordan_challenge("affine-continuous"));require_topology_theorem(topology_state,jordan_challenge("affine-value"));
  require_real_theorem(topology_state,real_challenge("real-add-valid"));
  FolFold folds[12],mulfold;topology_uniform_scopes(folds);Symbol mul=require_real_mul(topology_state);proof_recipes_add_constructor(mul);fol_fold_begin(&mulfold,mul);
  Symbol curve=term(require_affine_parameter(topology_state),X,Y),rr=require_real_continuous(topology_state),real=require_real(topology_state);
  Theorem def=topology_opened(rr,curve,curve);Symbol all=topology_application(get_thm(def)->f,boolean.And).y,p=fol_witness(all,false),g=term(boolean.And,boolean.True,unary(real,p));
  Theorem value=topology_implication("affine-value",term(boolean.Pair,X,Y),p,logic_extract(g,unary(real,p)));
  Theorem valid=logic_from_truth(g,real_truth(topology_state,"real-add-valid",term(mul,X,p),Y));
  valid=logic_eq_rewrite(valid,fol_predicate_congruence(logic_eq_symmetry(value),unary(real,context.Bvar0)));
  Theorem every=fol_all_intro(all,logic_curry(valid));
  Theorem result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,topology_truth("affine-continuous",X,Y)),every));
  result=topology_chain(result,proof_symm(def));fol_fold_end(&mulfold);topology_uniform_end(folds);return result;
}
static Theorem continuous_affine_reparam(void) {
  require_topology_theorem(topology_state,jordan_challenge("affine-real-continuous"));require_topology_theorem(topology_state,jordan_challenge("continuous-compose"));
  Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),curve=term(require_affine_parameter(topology_state),a,b),g=unary(require_real_complex_continuous(topology_state),X);
  Theorem premise=bool_implications_conjoin(logic_assume(g),logic_from_truth(g,topology_truth("affine-real-continuous",a,b)));
  return topology_implication("continuous-compose",X,curve,premise);
}
