/* The metric estimate is shared by local oscillation and the finite-cover
 * argument: a<=b, c<d implies a+c<b+d. */
static Theorem weak_strict_sum(Symbol a,Symbol b,Symbol c,Symbol d,Theorem ab,Theorem cd) {
  Symbol add=require_real_add(topology_state);
  Theorem first=real_order_add(topology_state,a,b,c,ab),second=strict_add(c,d,b,cd);
  second=logic_rewrite(second,proof_congruence(require_real_less(topology_state),real_eq("real-add-comm",c,b),real_eq("real-add-comm",d,b)));
  return topology_weak_strict(term(add,a,c),term(add,b,c),term(add,b,d),first,second);
}
void topology_uniform_scopes(FolFold *folds) {
  fol_prove_constant(require_real_set(topology_state));fol_prove_constant(require_complex_set(topology_state));
  Symbol ops[]={require_real(topology_state),require_real_less(topology_state),require_real_le(topology_state),require_real_add(topology_state),require_real_sub(topology_state),require_real_abs(topology_state),require_to_real(topology_state),require_plane_distance(topology_state),require_plane_ball(topology_state),require_real_complex_continuous_at(topology_state),require_graph_apply(topology_state),require_real_complex_continuous(topology_state)};
  for(unsigned i=0;i<12;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
}
void topology_uniform_end(FolFold *folds){for(int i=11;i>=0;--i)fol_fold_end(folds+i);}
static Symbol local_oscillation(Symbol f,Symbol p,Symbol e,Symbol r) {
  Symbol b=context.Bvar0,u=unary(boolean.P0,b),v=unary(boolean.P1,b),real=require_real(topology_state),d=require_plane_distance(topology_state),lt=require_real_less(topology_state),add=require_real_add(topology_state),apply=require_graph_apply(topology_state);
  Symbol twice=ctx_lift(term(add,r,r)),center=ctx_lift(p),graph=ctx_lift(f);
  Symbol inside=term(boolean.And,term(boolean.And,unary(real,u),unary(real,v)),term(boolean.And,term(lt,term(d,u,center),twice),term(lt,term(d,v,center),twice)));
  return quant_all_implies(inside,term(lt,term(d,term(apply,graph,u),term(apply,graph,v)),ctx_lift(e)));
}
static Theorem continuous_local_oscillation(void) {
  const char *deps[]={"positive-radius-split","distance-real-axis","distance-triangle","distance-symmetric"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-normalize"));
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol continuous=require_real_complex_continuous(topology_state),atop=require_real_complex_continuous_at(topology_state),real=require_real(topology_state),d=require_plane_distance(topology_state),lt=require_real_less(topology_state),add=require_real_add(topology_state),apply=require_graph_apply(topology_state);
  Symbol p=unary(boolean.P0,Y),e=unary(boolean.P1,Y),cont=unary(continuous,X),g=term(boolean.And,cont,term(boolean.And,unary(real,p),radius_positive(e)));
  Theorem divided=topology_implication("positive-radius-split",e,e,logic_extract(g,term(lt,boolean.False,e)));
  Symbol small=fol_witness(get_thm(divided)->y,true);Theorem ep=fol_exists_eliminate(divided);
  Theorem all=logic_and_right(logic_rewrite(logic_extract(g,cont),topology_opened(continuous,X,X)));
  Theorem at=logic_apply(fol_all_eliminate(all,p),logic_extract(g,unary(real,p)));
  at=logic_rewrite(at,topology_opened(atop,X,p));
  Theorem ex=logic_apply(fol_all_eliminate(at,small),logic_and_left(ep));
  Symbol delta=fol_witness(get_thm(ex)->y,true);Theorem dp=fol_exists_eliminate(ex);
  divided=topology_implication("positive-radius-split",delta,delta,logic_and_right(logic_and_left(dp)));
  Symbol r=fol_witness(get_thm(divided)->y,true);Theorem rp=fol_exists_eliminate(divided);
  Symbol every=local_oscillation(X,p,e,r),pair=fol_witness(every,false),u=unary(boolean.P0,pair),v=unary(boolean.P1,pair);
  ThmBody inst=topology_application(get_thm(fol_evaluate(pair,fol_body(every,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,inst.x),twice=term(add,r,r),fp=term(apply,X,p),fu=term(apply,X,u),fv=term(apply,X,v);
  Theorem estimates[2];Symbol points[]={u,v};
  for(unsigned i=0;i<2;++i) {
    Symbol x=points[i];Theorem valid=logic_extract(h,unary(real,x));
    Theorem near=topology_strict_weak(term(d,x,p),twice,delta,logic_extract(h,term(lt,term(d,x,p),twice)),logic_weaken(h,logic_and_right(rp)));
    near=logic_eq_rewrite(near,topology_guarded_argument(lt,actual_real_distance(x,p,valid,logic_extract(h,unary(real,p))),delta,false));
    Theorem law=fol_all_eliminate(logic_weaken(h,logic_and_right(dp)),x);
    estimates[i]=logic_apply(law,topology_matched(bool_implications_conjoin(valid,near),topology_application(get_thm(law)->y,boolean.Impl).x));
  }
  estimates[1]=logic_rewrite(estimates[1],proof_congruence(lt,topology_exact_truth(topology_truth("distance-symmetric",fv,fp)),proof_refl(small)));
  Theorem sum=weak_strict_sum(term(d,fu,fp),small,term(d,fp,fv),small,topology_strict_to_weak(term(d,fu,fp),small,estimates[0]),estimates[1]);
  Theorem triangle=logic_from_truth(h,topology_truth("distance-triangle",term(boolean.Pair,fu,fp),fv));
  Theorem close=topology_weak_strict(term(d,fu,fv),term(add,term(d,fu,fp),term(d,fp,fv)),term(add,small,small),triangle,sum);
  close=topology_strict_weak(term(d,fu,fv),term(add,small,small),e,close,logic_weaken(h,logic_and_right(ep)));
  Theorem oscillation=fol_all_intro(every,logic_curry(close));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("continuous-local-oscillation")->recipe);
  Symbol exists=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Theorem result=fol_exists_intro(exists,r,bool_implications_conjoin(logic_and_left(rp),oscillation));
  topology_uniform_end(folds);return result;
}

static Theorem image_value_member(Symbol a,Symbol body,Symbol x,Symbol value,Theorem member) {
  Symbol g=get_thm(member)->x;Theorem law=set_image_membership(value,a,body);
  Theorem refl=logic_from_truth(g,proof_equation(eq_introduce(proof_refl(value))));
  return logic_rewrite_reverse(fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(member,refl)),law);
}
