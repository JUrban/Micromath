/* The supremum argument uses only named interval, neighborhood and order
 * interfaces. No cut representation or graph encoding occurs here. */
Theorem topology_negate_after_contradiction(Theorem contradiction) {
  Symbol assumption=topology_application(get_thm(contradiction)->x,boolean.And).y;
  Theorem reduction=topology_chain(proof_expand(boolean.Impl,assumption,boolean.False),bool_or_false(unary(boolean.Not,assumption)));
  return logic_rewrite(logic_curry(contradiction),reduction);
}
static Theorem not_less(Symbol a,Symbol b) {
  Symbol lt=require_real_less(topology_state),le=require_real_le(topology_state);
  Theorem t=proof_diagonal_congruence(boolean.Not,topology_opened(lt,a,b));
  return topology_chain(t,proof_equation_symm(proof_instantiate(boolean.involution,term(le,b,a),Y)));
}
static Theorem real_fixed(Symbol x,Theorem valid) {return real_use("real-normalize",x,x,valid);}
Theorem topology_subset_member(Symbol p,Symbol a,Symbol b,Theorem subset,Theorem member) {
  /* Older saved statements can retain f(X,X) where a newly learned unary law
   * now produces f. Align only the two exposed predicates, without unfolding
   * their sets. Identical endpoints take the zero-step path. */
  subset=fol_align_conclusion_bounded(subset,set_subset(a,b),NULL);
  member=fol_align_conclusion_bounded(member,set_in(p,a),NULL);
  return logic_apply(bool_implication_transitive(subset,set_subset_eliminate(p,a,b)),member);
}
static Theorem upper_member(Symbol a,Symbol bound,Symbol p,Theorem upper,Theorem member) {
  Theorem all=logic_and_right(logic_rewrite(upper,topology_opened(require_real_upper_bound(topology_state),a,bound)));
  return logic_apply(fol_all_eliminate(all,p),member);
}
static Theorem radius_member(Symbol a,Symbol ambient,Symbol center,Symbol r,Symbol p,Theorem subset,Theorem ball,Theorem inside) {
  Symbol neighborhood=term(require_plane_ball(topology_state),center,r),small=set_intersect2(neighborhood,ambient);
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(ball,inside),set_intersection_membership(p,neighborhood,ambient));
  return topology_subset_member(p,small,a,subset,member);
}
static Theorem ball_actual_center(Symbol p,Symbol center,Symbol r,Theorem member,Theorem real_center) {
  Theorem eq=topology_guarded_argument(require_plane_ball(topology_state),real_fixed(center,real_center),r,false);
  return logic_eq_rewrite(member,topology_guarded_argument(sets.In,eq,p,true));
}
static Theorem ball_actual_points(Symbol p,Symbol center,Symbol r,Theorem member,Theorem real_p,Theorem real_center) {
  Symbol raw=term(require_plane_ball(topology_state),unary(require_to_real(topology_state),center),r);
  member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,real_fixed(p,real_p),raw,false));
  return ball_actual_center(p,center,r,member,real_center);
}
static Theorem sup_defined(Symbol a,Symbol bound,Theorem nonempty,Theorem upper) {
  Theorem def=topology_opened(require_real_sup_defined(topology_state),a,a);Symbol ex=topology_application(get_thm(def)->f,boolean.And).y;
  Theorem exists=fol_exists_intro(ex,bound,upper);
  return logic_rewrite_reverse(topology_matched(bool_implications_conjoin(nonempty,exists),get_thm(def)->f),def);
}
static Theorem endpoints_impossible_schema(const Symbol *v) {
  Symbol a=v[0],b=v[1],p=v[2],q=v[3],interval=term(require_real_interval(topology_state),p,q);
  Symbol sep=topology_separation(a,b,interval),pa=set_in(p,a),qb=set_in(q,b),g=term(boolean.And,sep,term(boolean.And,pa,qb));
  Symbol sup=require_real_sup(topology_state),s=unary(sup,a),le=require_real_le(topology_state),lt=require_real_less(topology_state),relative=require_plane_open_in(topology_state);
  Theorem subset=relatively_contained(g,a,interval),other=relatively_contained(g,b,interval);
  Theorem pm=logic_extract(g,pa),qm=logic_extract(g,qb);
  Theorem qi=topology_subset_member(q,b,interval,other,qm);
  Theorem qreal=logic_and_left(logic_rewrite(qi,topology_interval_member(q,p,q)));
  Theorem nonempty=set_member_nonempty(a,p,pm),bound=interval_subset_upper(a,p,q,subset);
  Theorem defined=sup_defined(a,q,nonempty,bound);
  Theorem upper=real_use("real-sup-upper",a,a,defined);
  Theorem si=topology_implication("interval-supremum",term(boolean.Pair,a,p),q,bool_implications_conjoin(nonempty,subset));
  Theorem parts=logic_rewrite(si,topology_interval_member(s,p,q)),sreal=logic_and_left(parts);
  Theorem ps=logic_and_left(logic_and_right(parts)),sq=logic_and_right(logic_and_right(parts));
  Theorem cover=logic_extract(g,term(equality_axioms.Eq,set_union2(a,b),interval));
  Theorem located=logic_eq_rewrite(si,topology_guarded_argument(sets.In,logic_eq_symmetry(cover),s,true));
  located=logic_rewrite(located,set_union2_membership(s,a,b));
  Theorem cases[2];
  /* s in A: a nearby larger member contradicts its upper-bound property. */
  {
    Symbol sa=set_in(s,a),h=term(boolean.And,g,sa),reverse=term(le,q,s),k=term(boolean.And,h,reverse);
    Theorem eq=logic_rewrite(bool_implications_conjoin(logic_weaken(k,sq),logic_extract(k,reverse)),real_eq("real-le-antisymmetric",s,q));
    eq=topology_equal_chain(topology_exact_under(k,proof_refl(s)),topology_equal_chain(logic_eq_symmetry(real_fixed(s,logic_weaken(k,sreal))),eq));
    eq=topology_equal_chain(eq,real_fixed(q,logic_weaken(k,qreal)));
    Theorem qa=logic_eq_rewrite(logic_extract(k,sa),topology_guarded_argument(sets.In,eq,a,false));
    Theorem absent=set_disjoint_member(a,b,q,logic_extract(k,set_disjoint(a,b)),qa);
    Theorem contradiction=logic_contradiction(logic_extract(k,qb),absent,boolean.False);
    Theorem strict=logic_rewrite_reverse(topology_negate_after_contradiction(contradiction),topology_opened(lt,s,q));
    Theorem ex=topology_implication("relative-open-radius",term(boolean.Pair,a,interval),s,
      bool_implications_conjoin(logic_extract(h,term(relative,a,interval)),logic_extract(h,sa)));
    Symbol r=fol_witness(get_thm(ex)->y,true);Theorem radius=fol_exists_eliminate(ex);
    Theorem positive=logic_and_right(logic_and_left(radius));
    Theorem near=topology_implication("real-right-neighbor",term(boolean.Pair,s,q),r,bool_implications_conjoin(strict,positive));
    Symbol t=fol_witness(get_thm(near)->y,true);Theorem witness=fol_exists_eliminate(near);
    Theorem treal=logic_and_left(witness),bounds=logic_and_right(witness),st=logic_and_left(bounds);
    Theorem tq=logic_and_left(logic_and_right(bounds)),ball=logic_and_right(logic_and_right(bounds));
    ball=ball_actual_center(t,s,r,ball,logic_weaken(h,sreal));
    Theorem lower=topology_weak_strict(p,s,t,logic_weaken(h,ps),st);
    Theorem ti=logic_rewrite_reverse(bool_implications_conjoin(treal,bool_implications_conjoin(topology_strict_to_weak(p,t,lower),topology_strict_to_weak(t,q,tq))),topology_interval_member(t,p,q));
    Theorem ta=radius_member(a,interval,s,r,t,logic_and_right(radius),ball,ti);
    Theorem ts=upper_member(a,s,t,logic_weaken(h,upper),ta);
    cases[0]=logic_contradiction(ts,logic_rewrite(st,topology_opened(lt,s,t)),boolean.False);
  }
  /* s in B: its neighborhood makes s-r a smaller upper bound of A. */
  {
    Symbol sb=set_in(s,b),h=term(boolean.And,g,sb);
    Theorem ex=topology_implication("relative-open-radius",term(boolean.Pair,b,interval),s,
      bool_implications_conjoin(logic_extract(h,term(relative,b,interval)),logic_extract(h,sb)));
    Symbol r=fol_witness(get_thm(ex)->y,true);Theorem radius=fol_exists_eliminate(ex),positive=logic_and_right(logic_and_left(radius));
    Symbol sub=require_real_sub(topology_state),value=term(sub,s,r);
    Theorem def=topology_opened(require_real_upper_bound(topology_state),a,value);Symbol all=topology_application(get_thm(def)->f,boolean.And).y,w=fol_witness(all,false);
    Symbol j=term(boolean.And,h,set_in(w,a)),bad=term(lt,value,w),k=term(boolean.And,j,bad);
    Theorem wm=logic_extract(k,set_in(w,a)),wi=topology_subset_member(w,a,interval,logic_weaken(k,subset),wm);
    Theorem wreal=logic_and_left(logic_rewrite(wi,topology_interval_member(w,p,q)));
    Theorem ws=upper_member(a,s,w,logic_weaken(k,upper),wm);
    Theorem premise=bool_implications_conjoin(logic_weaken(k,positive),bool_implications_conjoin(logic_extract(k,bad),ws));
    Theorem ball=topology_implication("real-left-ball",term(boolean.Pair,w,s),r,premise);
    ball=ball_actual_points(w,s,r,ball,wreal,logic_weaken(k,sreal));
    Theorem wb=radius_member(b,interval,s,r,w,logic_weaken(k,logic_and_right(radius)),ball,wi);
    Theorem absent=set_disjoint_member(a,b,w,logic_extract(k,set_disjoint(a,b)),wm);
    Theorem contradiction=logic_contradiction(wb,absent,boolean.False);
    Theorem order=logic_rewrite(topology_negate_after_contradiction(contradiction),not_less(value,w));
    Theorem universal=fol_all_intro(all,logic_curry(order));
    Theorem typed=logic_and_left(logic_rewrite(logic_weaken(h,bound),topology_opened(require_real_upper_bound(topology_state),a,q)));
    Theorem smaller=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,universal),get_thm(def)->f),def);
    Theorem least=real_use("real-sup-least",a,value,bool_implications_conjoin(logic_weaken(h,defined),smaller));
    Theorem strict=strict_add(boolean.False,r,value,positive);
    Theorem left=topology_chain(real_eq("real-add-comm",boolean.False,value),real_eq("real-add-zero",value,value));
    Theorem right=topology_chain(real_eq("real-add-comm",r,value),subtract_add_cancel(s,r));
    strict=logic_rewrite(strict,proof_congruence(lt,left,right));
    strict=logic_rewrite(strict,real_comparison_inputs_normalized(topology_state,lt,value,s));
    cases[1]=logic_contradiction(least,logic_rewrite(strict,topology_opened(lt,value,s)),boolean.False);
  }
  return logic_or_cases(located,cases[0],cases[1]);
}
static Theorem endpoints_impossible(Symbol a,Symbol b,Symbol p,Symbol q,Theorem sep,Theorem first,Theorem second) {
  const ProofRecipe r={.library=true,.name="topology separated interval endpoints impossible.v1",.arity=4,.derive_many=endpoints_impossible_schema};
  Symbol args[]={a,b,p,q};Theorem law=proof_recipe_apply_many(&r,args);
  return bool_implication_transitive(topology_matched(bool_implications_conjoin(sep,bool_implications_conjoin(first,second)),get_thm(law)->x),law);
}
static Theorem separation_reverse(Symbol a,Symbol b,Theorem sep) {
  Theorem open=logic_and_left(sep),rest=logic_and_right(sep);
  Theorem disjoint=logic_rewrite(logic_and_left(rest),set_disjoint_symmetric(a,b));
  Theorem cover=topology_equal_chain(topology_exact_under(get_thm(sep)->x,set_lattice_commutative(true,b,a)),logic_and_right(rest));
  return bool_implications_conjoin(bool_implications_conjoin(logic_and_right(open),logic_and_left(open)),bool_implications_conjoin(disjoint,cover));
}
static Theorem interval_subset_between(Symbol p,Symbol q,Symbol a,Symbol b,Theorem p_member,Theorem q_member) {
  Symbol small=term(require_real_interval(topology_state),p,q),large=term(require_real_interval(topology_state),a,b),g=get_thm(p_member)->x;
  Theorem left=logic_and_left(logic_and_right(logic_rewrite(p_member,topology_interval_member(p,a,b))));
  Theorem right=logic_and_right(logic_and_right(logic_rewrite(q_member,topology_interval_member(q,a,b))));
  Symbol w=set_subset_witness(small,large),h=term(boolean.And,g,set_in(w,small));
  Theorem parts=logic_rewrite(logic_extract(h,set_in(w,small)),topology_interval_member(w,p,q));
  Theorem lower=topology_transitive(a,p,w,logic_weaken(h,left),logic_and_left(logic_and_right(parts)));
  Theorem upper=topology_transitive(w,q,b,logic_and_right(logic_and_right(parts)),logic_weaken(h,right));
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(lower,upper)),topology_interval_member(w,a,b));
  return set_subset_intro(small,large,logic_curry(member));
}
static Theorem reals_subset_complexes(void) {
  Symbol reals=require_real_set(topology_state),complexes=require_complex_set(topology_state),to=require_to_real(topology_state),w=set_subset_witness(reals,complexes),g=set_in(w,reals);
  Theorem valid=logic_rewrite(logic_assume(g),real_eq("real-set-membership",w,w));
  Theorem cm=topology_chain(complex_truth(topology_state,"cpx-real",w,w),proof_symm(complex_equation(topology_state,"cpx-set-membership",unary(to,w),unary(to,w))));
  Theorem member=logic_eq_rewrite(logic_from_truth(g,cm),topology_guarded_argument(sets.In,real_fixed(w,valid),complexes,false));
  return logic_close(set_subset_intro(reals,complexes,logic_from_truth(boolean.True,proof_equation(member))));
}
static Theorem interval_connected(void) {
  const char *deps[]={"interval-supremum","interval-endpoints","relative-open-radius","relative-open-restrict","real-left-ball","real-right-neighbor"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-normalize"));require_real_theorem(topology_state,real_challenge("real-le-antisymmetric"));
  require_complex_theorem(topology_state,complex_challenge("cpx-real"));require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  FolFold basic[4];interval_scopes(basic);FolFold proximity[6];proximity_scopes(proximity);
  Symbol ops[]={require_plane_open_in(topology_state),require_plane_ball(topology_state),require_plane_open(topology_state),require_intersection(topology_state),require_select(topology_state),sets.Disjoint,require_real_sup(topology_state),require_real_upper_bound(topology_state),require_real_sup_defined(topology_state)};
  FolFold folds[9];for(unsigned i=0;i<9;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  fol_prove_constant(require_complex_set(topology_state));
  Symbol interval=term(require_real_interval(topology_state),X,Y),le=require_real_le(topology_state),z=boolean.False;
  Theorem typed=logic_close(topology_subset_chain(interval,require_real_set(topology_state),require_complex_set(topology_state),
    logic_from_truth(boolean.True,interval_subset_reals(X,Y)),logic_from_truth(boolean.True,reals_subset_complexes())));
  ConnectedGoal goal=connected_goal(interval);Symbol a=goal.left,b=goal.right,k=goal.guard;
  Symbol az=term(equality_axioms.Eq,a,z),bz=term(equality_axioms.Eq,b,z),na=unary(boolean.Not,az),nb=unary(boolean.Not,bz);
  Symbol h=term(boolean.And,k,na),g=term(boolean.And,h,nb),p=set_nonempty_witness(a),q=set_nonempty_witness(b);
  Theorem pm=bool_implication_transitive(logic_extract(g,na),set_nonempty_member(a)),qm=bool_implication_transitive(logic_extract(g,nb),set_nonempty_member(b));
  Theorem pi=topology_subset_member(p,a,interval,relatively_contained(g,a,interval),pm),qi=topology_subset_member(q,b,interval,relatively_contained(g,b,interval),qm);
  Theorem sep=topology_matched(logic_extract(g,topology_application(k,boolean.And).y),topology_separation(a,b,interval));
  Theorem order=logic_from_truth(g,real_truth(topology_state,"real-le-linear",p,q)),branches[2];
  for(unsigned i=0;i<2;++i){Symbol x=i?q:p,y=i?p:q,first=i?b:a,second=i?a:b,xy=term(le,x,y),j=term(boolean.And,g,xy);
    Theorem xm=logic_weaken(j,i?qm:pm),ym=logic_weaken(j,i?pm:qm),xi=logic_weaken(j,i?qi:pi),yi=logic_weaken(j,i?pi:qi);
    Symbol small=term(require_real_interval(topology_state),x,y),aa=set_intersect2(first,small),bb=set_intersect2(second,small);
    Theorem contain=interval_subset_between(x,y,X,Y,xi,yi);
    Theorem topology_separation=logic_weaken(j,sep);if(i)topology_separation=separation_reverse(a,b,topology_separation);
    topology_separation=separation_restrict(first,second,interval,small,topology_separation,contain);
    Theorem endpoints=topology_implication("interval-endpoints",x,y,logic_extract(j,xy));
    Theorem xr=logic_and_left(logic_rewrite(xi,topology_interval_member(x,X,Y))),yr=logic_and_left(logic_rewrite(yi,topology_interval_member(y,X,Y)));
    Theorem xe=topology_matched(logic_and_left(endpoints),set_in(unary(require_to_real(topology_state),x),small));
    Theorem ye=topology_matched(logic_and_right(endpoints),set_in(unary(require_to_real(topology_state),y),small));
    xe=logic_eq_rewrite(xe,topology_guarded_argument(sets.In,real_fixed(x,xr),small,false));
    ye=logic_eq_rewrite(ye,topology_guarded_argument(sets.In,real_fixed(y,yr),small,false));
    Theorem left=logic_rewrite_reverse(bool_implications_conjoin(xm,xe),set_intersection_membership(x,first,small));
    Theorem right=logic_rewrite_reverse(bool_implications_conjoin(ym,ye),set_intersection_membership(y,second,small));
    branches[i]=endpoints_impossible(aa,bb,x,y,topology_separation,left,right);
  }
  Theorem impossible=logic_or_cases(order,branches[0],branches[1]);
  impossible=logic_contradiction(impossible,logic_from_truth(g,proof_symm(bool_evaluate(unary(boolean.Not,z)))),goal.target);
  Theorem be=logic_or_intro(logic_extract(term(boolean.And,h,bz),bz),az,true);
  Theorem bcases=logic_from_truth(h,proof_symm(bool_or_complement(bz)));
  Theorem second=logic_or_cases(bcases,be,impossible);
  Theorem ae=logic_or_intro(logic_extract(term(boolean.And,k,az),az),bz,false);
  Theorem acases=logic_from_truth(k,proof_symm(bool_or_complement(az)));
  Theorem result=connected_finish(goal,typed,logic_or_cases(acases,ae,second));
  for(int i=8;i>=0;--i)fol_fold_end(folds+i);
  proximity_end(proximity);
  for(int i=3;i>=0;--i)fol_fold_end(basic+i);
  return result;
}
