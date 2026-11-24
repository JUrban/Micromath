/* Ordered-field work is prepared once, independently of a curve. */
static Theorem positive_radius_scale(void) {
  real_ordered_product_prepare(topology_state);
  FolFold folds[12],extra[2];topology_uniform_scopes(folds);
  Symbol mul=require_real_mul(topology_state),inv=require_real_inv(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state);
  proof_recipes_add_constructor(mul);proof_recipes_add_constructor(inv);
  fol_fold_begin(extra,mul);fol_fold_begin(extra+1,inv);
  Symbol z=boolean.False,ix=unary(inv,X),delta=term(mul,Y,ix),g=term(boolean.And,term(lt,z,X),term(lt,z,Y));
  Theorem inverse=real_use("real-inverse-positive",X,X,logic_and_left(logic_assume(g)));
  Theorem positive=real_strict_multiply(topology_state,z,Y,ix,logic_and_right(logic_assume(g)),inverse);
  Theorem zero=topology_chain(real_eq("real-mul-comm",z,ix),real_eq("real-mul-zero",ix,ix));
  positive=logic_rewrite(positive,proof_congruence(lt,zero,proof_refl(delta)));
  Theorem cancel=real_positive_product_cancel(topology_state,Y,X,logic_and_left(logic_assume(g)));
  Theorem regroup=topology_chain(real_eq("real-mul-comm",X,delta),real_eq("real-mul-assoc",term(boolean.Pair,Y,ix),X));
  regroup=topology_chain(regroup,proof_congruence(mul,proof_refl(Y),real_eq("real-mul-comm",ix,X)));
  regroup=topology_chain(regroup,proof_symm(real_eq("real-mul-assoc",term(boolean.Pair,Y,X),ix)));
  cancel=topology_equal_chain(topology_exact_under(g,regroup),cancel);
  Theorem upper=logic_eq_rewrite(logic_from_truth(g,topology_chain(le_reflexive(Y),proof_symm(le_first_normalized(Y,Y)))),topology_guarded_argument(le,logic_eq_symmetry(cancel),Y,false));
  Theorem typed=logic_from_truth(g,real_truth(topology_state,"real-mul-valid",Y,ix));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("positive-radius-scale")->recipe),exists=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Theorem result=fol_exists_intro(exists,delta,bool_implications_conjoin(bool_implications_conjoin(typed,positive),upper));
  fol_fold_end(extra+1);fol_fold_end(extra);topology_uniform_end(folds);return result;
}
static Theorem continuous_lipschitz(void) {
  require_topology_theorem(topology_state,jordan_challenge("positive-radius-scale"));
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold folds[12],mulfold;topology_uniform_scopes(folds);Symbol mul=require_real_mul(topology_state);proof_recipes_add_constructor(mul);fol_fold_begin(&mulfold,mul);
  Symbol lip=require_real_complex_lipschitz(topology_state),continuous=require_real_complex_continuous(topology_state),atop=require_real_complex_continuous_at(topology_state),real=require_real(topology_state),lt=require_real_less(topology_state),d=require_plane_distance(topology_state),apply=require_graph_apply(topology_state),abs=require_real_abs(topology_state),sub=require_real_sub(topology_state);
  Symbol g=term(lip,X,Y);
  Theorem given=logic_rewrite(logic_assume(g),topology_opened(lip,X,Y)),typed=logic_and_left(given),bound=logic_and_right(logic_and_right(given)),constant=logic_and_left(logic_and_right(given));
  Theorem outer=topology_opened(continuous,X,X);Symbol every=topology_application(get_thm(outer)->f,boolean.And).y,t=fol_witness(every,false),h=term(boolean.And,g,unary(real,t));
  Theorem localdef=topology_opened(atop,X,t);Symbol epsall=get_thm(localdef)->f,e=fol_witness(epsall,false);
  ThmBody eps=topology_application(get_thm(fol_evaluate(e,fol_body(epsall,false)))->f,boolean.Impl);
  Symbol k=term(boolean.And,h,eps.x);
  Theorem kp=logic_weaken(k,logic_and_right(constant));
  Theorem radius=topology_implication("positive-radius-scale",Y,e,bool_implications_conjoin(kp,logic_extract(k,term(lt,boolean.False,e))));
  Symbol delta=fol_witness(get_thm(radius)->y,true);Theorem chosen=fol_exists_eliminate(radius);
  ThmBody radius_at=topology_application(get_thm(fol_evaluate(delta,fol_body(eps.y,true)))->f,boolean.And);
  Symbol allu=radius_at.y,u=fol_witness(allu,false);
  ThmBody ua=topology_application(get_thm(fol_evaluate(u,fol_body(allu,false)))->f,boolean.Impl);
  Symbol m=term(boolean.And,k,ua.x),input=unary(abs,term(sub,u,t)),output=term(d,term(apply,X,u),term(apply,X,t)),scaled=term(mul,Y,input),limit=term(mul,Y,delta);
  Theorem law=fol_all_eliminate(logic_weaken(m,bound),term(boolean.Pair,u,t));
  Theorem realparts=bool_implications_conjoin(logic_extract(m,unary(real,u)),logic_extract(m,unary(real,t)));
  Theorem estimate=logic_apply(law,topology_matched(realparts,topology_application(get_thm(law)->y,boolean.Impl).x));
  Theorem strict=real_strict_multiply(topology_state,input,delta,Y,logic_extract(m,term(lt,input,delta)),logic_weaken(m,kp));
  strict=topology_matched(strict,term(lt,term(mul,input,Y),term(mul,delta,Y)));
  Theorem swap=proof_congruence(lt,real_eq("real-mul-comm",input,Y),real_eq("real-mul-comm",delta,Y));
  strict=logic_rewrite(topology_matched(strict,get_thm(swap)->out),swap);
  Theorem close=topology_weak_strict(output,scaled,limit,estimate,strict);
  close=topology_strict_weak(output,limit,e,close,logic_weaken(m,logic_and_right(chosen)));
  Theorem all=fol_all_intro(allu,logic_curry(close));
  Theorem exists=fol_exists_intro(eps.y,delta,bool_implications_conjoin(logic_and_left(chosen),all));
  Theorem at=logic_rewrite_reverse(fol_all_intro(epsall,logic_curry(exists)),localdef);
  Theorem everywhere=fol_all_intro(every,logic_curry(at));
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,everywhere),get_thm(outer)->f),outer);
  fol_fold_end(&mulfold);topology_uniform_end(folds);return result;
}
