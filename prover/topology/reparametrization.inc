/* Shared typing of a composition; continuity of the parameter is irrelevant. */
static Theorem reparam_map(void) {
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold folds[12],imagefold;topology_uniform_scopes(folds);fol_fold_binder_begin(&imagefold,sets.Image,2);
  Symbol map=require_real_complex_map(topology_state),real=require_real(topology_state),apply=require_graph_apply(topology_state),reals=require_real_set(topology_state),complexes=require_complex_set(topology_state),reparam=require_reparam_curve(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("reparam-map")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Symbol body=term(apply,ctx_lift(X),Y),graph=fun_graph(topology_state,reals,body),range=set_image(reals,body);
  Symbol w=set_subset_witness(range,complexes),h=term(boolean.And,g,set_in(w,range));
  Theorem ex=logic_rewrite(logic_extract(h,set_in(w,range)),set_image_membership(w,reals,body));
  Symbol q=fol_witness(get_thm(ex)->y,true),value=ctx_let(q,Y);Theorem parts=fol_exists_eliminate(ex);
  Theorem qr=logic_rewrite(logic_and_left(parts),real_eq("real-set-membership",q,q));
  Theorem valid=logic_apply(fol_all_eliminate(logic_extract(h,topology_application(g,boolean.And).y),q),qr);
  valid=topology_matched(valid,unary(real,value));
  Theorem vc=map_curve_output(X,value,logic_extract(h,unary(map,X)),real_member(valid,value));
  Theorem equality=topology_matched(logic_and_right(parts),eq_value(w,term(apply,X,value)));
  vc=logic_eq_rewrite(vc,topology_guarded_argument(sets.In,logic_eq_symmetry(equality),complexes,false));
  Theorem subset=set_subset_intro(range,complexes,logic_curry(vc));
  subset=logic_rewrite(subset,proof_congruence(sets.Subset,proof_symm(topology_exact_truth(fun_graph_range(topology_state,reals,body))),proof_refl(complexes)));
  Theorem properties=bool_implications_conjoin(logic_from_truth(g,fun_graph_function(topology_state,reals,body)),bool_implications_conjoin(logic_from_truth(g,fun_graph_domain(topology_state,reals,body)),subset));
  Theorem mapdef=topology_opened(require_real_complex_map(topology_state),graph,graph);
  Theorem typed=logic_rewrite_reverse(topology_matched(properties,get_thm(mapdef)->f),mapdef);
  Theorem def=topology_opened(reparam,X,Y);def=topology_chain(def,fol_equal(get_thm(def)->f,graph));
  typed=logic_rewrite(typed,proof_diagonal_congruence(require_real_complex_map(topology_state),proof_symm(def)));
  fol_fold_end(&imagefold);topology_uniform_end(folds);return typed;
}
/* One epsilon--delta proof for all real-valued nonexpansive parameter bodies.
 * Neither the body nor the outer curve is expanded to its construction. */
static Theorem continuous_reparam_nonexpansive(void) {
  require_topology_theorem(topology_state,jordan_challenge("reparam-value"));
  require_topology_theorem(topology_state,jordan_challenge("reparam-map"));
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  FolFold folds[12],imagefold;topology_uniform_scopes(folds);fol_fold_binder_begin(&imagefold,sets.Image,2);
  Symbol continuous=require_real_complex_continuous(topology_state),atop=require_real_complex_continuous_at(topology_state),real=require_real(topology_state);
  Symbol apply=require_graph_apply(topology_state),lt=require_real_less(topology_state),abs=require_real_abs(topology_state),sub=require_real_sub(topology_state),distance=require_plane_distance(topology_state);
  Symbol reals=require_real_set(topology_state),reparam=require_reparam_curve(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("continuous-reparam-nonexpansive")->recipe);
  ThmBody statement=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol g=statement.x;ThmBody premise=topology_application(topology_application(g,boolean.And).y,boolean.And);
  Symbol body=term(apply,ctx_lift(X),Y),graph=fun_graph(topology_state,reals,body);
  Theorem continuousGiven=logic_and_left(logic_assume(g));
  Theorem outermap=logic_and_left(fol_rewrite(continuousGiven,topology_opened(continuous,X,X)));
  Theorem map_premise=bool_implications_conjoin(outermap,logic_extract(g,premise.x));
  Theorem typed=topology_implication("reparam-map",X,Y,map_premise);
  typed=topology_matched(typed,unary(require_real_complex_map(topology_state),graph));
  Symbol h;
  Theorem outer=topology_opened(continuous,graph,graph);Symbol every=topology_application(get_thm(outer)->f,boolean.And).y;
  Symbol t=fol_witness(every,false);h=term(boolean.And,g,unary(real,t));
  Symbol ft=ctx_let(t,Y);
  Theorem tr=topology_matched(logic_apply(fol_all_eliminate(logic_extract(h,premise.x),t),logic_extract(h,unary(real,t))),unary(real,ft));
  Theorem original=logic_and_right(fol_rewrite(logic_weaken(h,continuousGiven),topology_opened(continuous,X,X)));
  original=logic_rewrite(logic_apply(fol_all_eliminate(original,ft),tr),topology_opened(atop,X,ft));
  Theorem localdef=topology_opened(atop,graph,t);Symbol epsall=get_thm(localdef)->f,e=fol_witness(epsall,false);
  ThmBody eps=topology_application(get_thm(fol_evaluate(e,fol_body(epsall,false)))->f,boolean.Impl);
  Symbol k=term(boolean.And,h,eps.x);
  Theorem ex=logic_apply(fol_all_eliminate(logic_weaken(k,original),e),logic_extract(k,eps.x));
  Symbol delta=fol_witness(get_thm(ex)->y,true);Theorem delta_parts=fol_exists_eliminate(ex);
  ThmBody target=topology_application(get_thm(fol_evaluate(delta,fol_body(eps.y,true)))->f,boolean.And);
  Symbol allu=target.y,u=fol_witness(allu,false);
  ThmBody ua=topology_application(get_thm(fol_evaluate(u,fol_body(allu,false)))->f,boolean.Impl);
  Symbol m=term(boolean.And,k,ua.x),fu=ctx_let(u,Y),input=unary(abs,term(sub,u,t)),mapped=unary(abs,term(sub,fu,ft));
  Theorem ur=topology_matched(logic_apply(fol_all_eliminate(logic_extract(m,premise.x),u),logic_extract(m,unary(real,u))),unary(real,fu));
  Theorem bound=fol_all_eliminate(logic_extract(m,premise.y),term(boolean.Pair,u,t));
  Theorem both=bool_implications_conjoin(logic_extract(m,unary(real,u)),logic_extract(m,unary(real,t)));
  bound=logic_apply(bound,topology_matched(both,topology_application(get_thm(bound)->y,boolean.Impl).x));
  bound=topology_matched(bound,term(require_real_le(topology_state),mapped,input));
  Theorem close=topology_weak_strict(mapped,input,delta,bound,logic_extract(m,term(lt,input,delta)));
  Theorem local=fol_all_eliminate(logic_weaken(m,logic_and_right(delta_parts)),fu);
  close=logic_apply(local,topology_matched(bool_implications_conjoin(ur,close),topology_application(get_thm(local)->y,boolean.Impl).x));
  Theorem graphdef=topology_opened(reparam,X,Y);
  graphdef=topology_chain(graphdef,fol_equal(get_thm(graphdef)->f,graph));
  Theorem vu=topology_implication("reparam-value",term(boolean.Pair,X,u),Y,logic_extract(m,unary(real,u)));
  Theorem vt=topology_implication("reparam-value",term(boolean.Pair,X,t),Y,logic_extract(m,unary(real,t)));
  vu=topology_equal_chain(topology_exact_under(m,proof_congruence(apply,proof_symm(graphdef),proof_refl(u))),vu);
  vt=topology_equal_chain(topology_exact_under(m,proof_congruence(apply,proof_symm(graphdef),proof_refl(t))),vt);
  Theorem change=topology_guarded_argument(distance,vu,term(apply,graph,t),false);
  change=topology_equal_chain(change,topology_guarded_argument(distance,vt,term(apply,X,fu),true));
  close=logic_eq_rewrite(close,topology_guarded_argument(lt,logic_eq_symmetry(change),e,false));
  Theorem all=fol_all_intro(allu,logic_curry(close));
  Theorem exists=fol_exists_intro(eps.y,delta,bool_implications_conjoin(logic_and_left(delta_parts),all));
  Theorem at=logic_rewrite_reverse(fol_all_intro(epsall,logic_curry(exists)),localdef);
  Theorem everywhere=fol_all_intro(every,logic_curry(at));
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,everywhere),get_thm(outer)->f),outer);
  result=logic_rewrite(result,proof_diagonal_congruence(continuous,proof_symm(graphdef)));
  fol_fold_end(&imagefold);topology_uniform_end(folds);return result;
}
static Theorem continuous_parameter(Symbol op,Symbol curve,const char *valid,const char *estimate,bool isometry) {
  require_topology_theorem(topology_state,jordan_challenge("continuous-reparam-nonexpansive"));
  require_topology_theorem(topology_state,jordan_challenge(valid));require_topology_theorem(topology_state,jordan_challenge(estimate));
  FolFold folds[12],opfold;topology_uniform_scopes(folds);proof_recipes_add_constructor(op);fol_fold_begin(&opfold,op);
  Symbol body=unary(op,context.Bvar0),continuous=require_real_complex_continuous(topology_state),g=unary(continuous,X);
  Theorem hypotheses=parameter_hypotheses(op,valid,estimate,isometry);
  Theorem law=topology_truth("continuous-reparam-nonexpansive",X,body);
  Theorem premise=bool_implications_conjoin(logic_assume(g),logic_from_truth(g,hypotheses));
  Theorem result=logic_apply(logic_from_truth(g,law),topology_matched(premise,topology_application(get_thm(law)->f,boolean.Impl).x));
  result=topology_matched(result,unary(continuous,unary(curve,X)));
  fol_fold_end(&opfold);topology_uniform_end(folds);return result;
}
static Theorem continuous_clamped(void) {return continuous_parameter(require_unit_clamp(topology_state),require_clamped_curve(topology_state),"clamp-valid","clamp-nonexpansive",false);}
static Theorem continuous_reversed(void) {return continuous_parameter(require_unit_reverse(topology_state),require_reversed_curve(topology_state),"reverse-valid","reverse-distance",true);}
