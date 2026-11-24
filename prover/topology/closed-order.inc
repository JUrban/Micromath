/* Attainment uses only order completeness and closedness. In particular the
 * contact set of a continuous curve is not assumed to be finite. */
static Symbol real_lower_set(Symbol s) {
  return set_select(require_real_set(topology_state),least_lower(context.Bvar0,ctx_lift(s)));
}
static Theorem real_lower_member(Symbol s,Symbol x) {
  Symbol real=require_real(topology_state),body=least_lower(context.Bvar0,ctx_lift(s));
  Theorem t=set_select_membership(x,require_real_set(topology_state),body);
  t=topology_chain(t,proof_congruence(boolean.And,real_eq("real-set-membership",x,x),fol_evaluate(x,body)));
  return topology_chain(t,fol_equal(get_thm(t)->f,term(boolean.And,unary(real,x),least_lower(x,s))));
}
/* Each member of S is an upper bound of its lower-bound set. */
static Theorem lower_set_upper(Symbol s,Symbol x,Theorem member) {
  Symbol g=get_thm(member)->x,ls=real_lower_set(s),upper=require_real_upper_bound(topology_state);
  Theorem def=topology_opened(upper,ls,x);ThmBody parts=topology_application(get_thm(def)->f,boolean.And);
  Symbol v=fol_witness(parts.y,false),h=term(boolean.And,g,set_in(v,ls));
  Theorem properties=fol_rewrite(logic_and_right(logic_assume(h)),real_lower_member(s,v));
  Theorem below=fol_apply_bounded(fol_all_eliminate(logic_and_right(properties),x),logic_weaken(h,member),NULL);
  Theorem all=fol_all_intro(parts.y,logic_curry(below));
  Theorem typed=logic_from_truth(g,set_select_subset(require_real_set(topology_state),least_lower(context.Bvar0,ctx_lift(s))));
  return fol_rewrite_reverse(bool_implications_conjoin(typed,all),def);
}
static Theorem positive_translate(Symbol a,Symbol r,Theorem positive) {
  Symbol add=require_real_add(topology_state),lt=require_real_less(topology_state);
  Theorem t=strict_add(boolean.False,r,a,positive);
  Theorem first=topology_chain(real_eq("real-add-comm",boolean.False,a),real_eq("real-add-zero",a,a));
  t=fol_rewrite(t,proof_congruence(lt,first,real_eq("real-add-comm",r,a)));
  return fol_rewrite(t,lt_first_normalized(a,term(add,a,r)));
}
static Theorem closed_real_minimum_exists(void) {
  const char *deps[]={"closed-point-ball","real-right-ball"};
  for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *rd[]={"real-sup-valid","real-sup-upper","real-sup-least","real-add-valid","real-set-membership"};
  for(unsigned i=0;i<5;++i)require_real_theorem(topology_state,real_challenge(rd[i]));
  require_complex_theorem(topology_state,complex_challenge("cpx-real"));
  require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  FolFold opens[4],base[4],extra[9];finite_order_scopes(opens,base);
  FolOperator ops[]={{require_real_sup(topology_state),0,1},{require_real_sup_defined(topology_state),0,1},{require_real_upper_bound(topology_state),0,-1},{require_plane_closed(topology_state),0,1},{require_select(topology_state),2,-1},{require_plane_ball(topology_state),0,-1},{require_plane_complement(topology_state),0,1},{require_real_add(topology_state),0,-1},{require_real_less(topology_state),0,-1}};
  fol_operators_begin(extra,9,ops);
  Symbol ch=definition_require(topology_state,&jordan_challenge("closed-real-minimum-exists")->recipe);ThmBody law=topology_application(get_thm(topology_opened(ch,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem given=logic_assume(g),closed=logic_and_left(given),rest=logic_and_right(given),typed=logic_and_left(rest);rest=logic_and_right(rest);
  Theorem nonempty=logic_and_left(rest),bounds=logic_and_right(rest),yr=logic_and_left(bounds),yl=logic_and_right(bounds);
  Symbol ls=real_lower_set(X),sup=require_real_sup(topology_state),s=unary(sup,ls),reals=require_real_set(topology_state),le=require_real_le(topology_state),lt=require_real_less(topology_state),add=require_real_add(topology_state);
  Theorem ym=fol_rewrite_reverse(bool_implications_conjoin(yr,yl),real_lower_member(X,Y)),ne=set_member_nonempty(ls,Y,ym);
  Symbol x=set_nonempty_witness(X);Theorem xm=bool_implication_transitive(nonempty,set_nonempty_member(X));
  Theorem defined=sup_defined(ls,x,ne,lower_set_upper(X,x,xm));
  Theorem sr=logic_from_truth(g,real_truth(topology_state,"real-sup-valid",ls,ls)),upper=real_use("real-sup-upper",ls,ls,defined);
  Symbol all=least_lower(s,X),w=fol_witness(all,false),h=term(boolean.And,g,set_in(w,X));
  Theorem lowerAt=real_use("real-sup-least",ls,w,bool_implications_conjoin(logic_weaken(h,defined),lower_set_upper(X,w,logic_and_right(logic_assume(h)))));
  Theorem lower=fol_all_intro(all,logic_curry(lowerAt));
  /* If the bound were outside, closedness gives a doubled-radius ball avoiding
   * S. Every member of S is above s; hence s+r would be a larger lower bound. */
  Symbol outside=unary(boolean.Not,set_in(s,X)),bad=term(boolean.And,g,outside),complexes=require_complex_set(topology_state),comp=unary(require_plane_complement(topology_state),X);
  Theorem sc=topology_subset_member(s,reals,complexes,logic_from_truth(bad,reals_subset_complexes()),real_member(logic_weaken(bad,sr),s));
  Theorem cm=fol_rewrite_reverse(bool_implications_conjoin(sc,logic_and_right(logic_assume(bad))),plane_complement_member(s,X));
  Theorem ex=topology_implication("closed-point-ball",s,X,bool_implications_conjoin(logic_weaken(bad,closed),cm));
  Symbol r=fol_witness(get_thm(ex)->y,true);Theorem radius=fol_exists_eliminate(ex),rp=logic_and_left(radius),positive=logic_and_right(rp),ballInside=logic_and_right(radius);
  Symbol twice=term(add,r,r),u=term(add,s,r),ball=term(require_plane_ball(topology_state),s,twice);
  Theorem rTwice=positive_translate(r,r,positive),twicePositive=topology_strict_weak(boolean.False,r,twice,positive,topology_strict_to_weak(r,twice,rTwice));
  Theorem su=positive_translate(s,r,positive),uBound=strict_add(r,twice,s,rTwice);
  uBound=fol_rewrite(uBound,proof_congruence(lt,real_eq("real-add-comm",r,s),real_eq("real-add-comm",twice,s)));
  Symbol uall=least_lower(u,X),v=fol_witness(uall,false),at=term(boolean.And,bad,set_in(v,X)),small=term(lt,v,u),clash=term(boolean.And,at,small);
  Theorem vm=logic_extract(clash,set_in(v,X)),vr=fol_rewrite(topology_subset_member(v,X,reals,logic_weaken(clash,typed),vm),real_eq("real-set-membership",v,v));
  Theorem sv=fol_apply_bounded(fol_all_eliminate(logic_weaken(clash,lower),v),vm,NULL);
  Theorem high=topology_strict_weak(v,u,term(add,s,twice),logic_and_right(logic_assume(clash)),topology_strict_to_weak(u,term(add,s,twice),logic_weaken(clash,uBound)));
  Theorem inBall=topology_implication("real-right-ball",term(boolean.Pair,v,s),twice,bool_implications_conjoin(logic_weaken(clash,twicePositive),bool_implications_conjoin(sv,high)));
  inBall=ball_actual_points(v,s,twice,inBall,vr,logic_weaken(clash,sr));
  Theorem absent=logic_and_right(fol_rewrite(topology_subset_member(v,ball,comp,logic_weaken(clash,ballInside),inBall),plane_complement_member(v,X)));
  Theorem denied=topology_negate_after_contradiction(logic_contradiction(vm,absent,boolean.False));
  Theorem notLe=proof_diagonal_congruence(boolean.Not,topology_opened(lt,v,u));Symbol uv=term(le,u,v);
  notLe=topology_chain(notLe,boolean_equation(unary(boolean.Not,unary(boolean.Not,uv)),uv,1,&uv));
  Theorem ulower=fol_all_intro(uall,logic_curry(fol_rewrite(denied,notLe)));
  Theorem ur=logic_from_truth(bad,real_truth(topology_state,"real-add-valid",s,r));
  Theorem um=fol_rewrite_reverse(bool_implications_conjoin(ur,ulower),real_lower_member(X,u));
  Theorem uparts=fol_rewrite(logic_weaken(bad,upper),topology_opened(require_real_upper_bound(topology_state),ls,s));
  Theorem us=fol_apply_bounded(fol_all_eliminate(logic_and_right(uparts),u),um,NULL);
  Theorem notus=fol_rewrite(su,topology_opened(lt,s,u));
  Theorem membership=topology_negate_after_contradiction(logic_contradiction(us,notus,boolean.False));
  Symbol member=set_in(s,X);membership=fol_rewrite(membership,boolean_equation(unary(boolean.Not,unary(boolean.Not,member)),member,1,&member));
  Theorem result=fol_exists_intro(law.y,s,least_finish(s,X,sr,membership,lower));
  fol_operators_end(extra,9);finite_order_end(opens,base);return result;
}
static Theorem closed_real_minimum(void) {
  require_topology_theorem(topology_state,jordan_challenge("closed-real-minimum-exists"));
  require_topology_theorem(topology_state,jordan_challenge("real-minimum-choice"));
  Symbol c=definition_require(topology_state,&jordan_challenge("closed-real-minimum")->recipe);
  ThmBody law=topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
  Theorem exists=topology_implication("closed-real-minimum-exists",X,Y,logic_assume(law.x));
  return topology_implication("real-minimum-choice",X,Y,exists);
}

static Theorem compact_interval_minimum(void) {
  require_topology_theorem(topology_state,jordan_challenge("closed-real-minimum"));
  require_topology_theorem(topology_state,jordan_challenge("compact-closed"));
  require_real_theorem(topology_state,real_challenge("real-normalize-valid"));
  FolFold opens[4],folds[4],extra[2];finite_order_scopes(opens,folds);
  FolOperator ops[]={{require_plane_compact(topology_state),0,1},{require_real_interval(topology_state),0,-1}};fol_operators_begin(extra,2,ops);
  Symbol ch=definition_require(topology_state,&jordan_challenge("compact-interval-minimum")->recipe);ThmBody law=topology_application(get_thm(topology_opened(ch,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),interval=term(require_real_interval(topology_state),a,b),normalized=unary(require_to_real(topology_state),a);
  Theorem given=logic_assume(g),tail=logic_and_right(given),sub=logic_and_left(tail),ne=logic_and_right(tail);
  Theorem closed=topology_implication("compact-closed",X,X,logic_and_left(given));
  Theorem typed=topology_subset_chain(X,interval,require_real_set(topology_state),sub,logic_from_truth(g,interval_subset_reals(a,b)));
  Symbol all=least_lower(normalized,X),w=fol_witness(all,false),h=term(boolean.And,g,set_in(w,X));
  Theorem member=topology_subset_member(w,X,interval,logic_weaken(h,sub),logic_and_right(logic_assume(h)));
  Theorem lower=logic_and_left(logic_and_right(fol_rewrite(member,topology_interval_member(w,a,b))));
  Theorem normalizedOrder=topology_chain(proof_symm(comparison_second_normalized(require_real_le(topology_state),normalized,w)),real_comparison_inputs_normalized(topology_state,require_real_le(topology_state),a,w));
  lower=fol_rewrite_reverse(lower,normalizedOrder);
  Theorem bounds=fol_all_intro(all,logic_curry(lower)),real=logic_from_truth(g,real_truth(topology_state,"real-normalize-valid",a,a));
  Theorem result=topology_implication("closed-real-minimum",X,normalized,bool_implications_conjoin(closed,bool_implications_conjoin(typed,bool_implications_conjoin(ne,bool_implications_conjoin(real,bounds)))));
  fol_operators_end(extra,2);finite_order_end(opens,folds);return result;
}
