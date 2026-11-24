/* Interval-cover infrastructure. All real operations remain behind their
 * public order and normalization interfaces. */
static Theorem interval_singleton(void) {
  require_topology_theorem(topology_state,jordan_challenge("interval-endpoints"));
  require_real_theorem(topology_state,real_challenge("real-le-antisymmetric"));
  require_real_theorem(topology_state,real_challenge("real-normalize"));
  FolFold folds[4];interval_scopes(folds);
  Symbol interval=term(require_real_interval(topology_state),X,X),x=unary(require_to_real(topology_state),X),singleton=set_singleton(x),w=set_subset_witness(interval,singleton),g=set_in(w,interval);
  Theorem parts=logic_rewrite(logic_assume(g),topology_interval_member(w,X,X)),bounds=logic_and_right(parts);
  Theorem equal=logic_rewrite(bool_implications_conjoin(logic_and_right(bounds),logic_and_left(bounds)),real_eq("real-le-antisymmetric",w,X));
  equal=topology_equal_chain(logic_eq_symmetry(real_fixed(w,logic_and_left(parts))),equal);
  Theorem member=logic_rewrite_reverse(equal,set_singleton_membership(w,x));
  Theorem forward=logic_close(set_subset_intro(interval,singleton,logic_from_truth(boolean.True,proof_equation(member))));
  Theorem endpoints=topology_implication("interval-endpoints",X,X,logic_from_truth(boolean.True,le_reflexive(X)));
  member=topology_matched(logic_and_left(endpoints),set_in(x,interval));
  Theorem reverse=logic_close(singleton_subset_from_member(x,interval,member));
  Theorem equation=topology_chain(proof_congruence(boolean.And,proof_symm(forward),proof_symm(reverse)),proof_symm(proof_equation(proof_instantiate(boolean.identity,boolean.True,Y))));
  equation=topology_chain(proof_symm(equation),set_extensionality(interval,singleton));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return equation;
}
static Theorem interval_right_normalized_member(Symbol w,void *data) {
  Symbol *v=data,a=v[0],b=v[1],to=require_to_real(topology_state),le=require_real_le(topology_state),real=require_real(topology_state);
  Theorem left=topology_interval_member(w,a,unary(to,b));
  Theorem change=proof_congruence(boolean.And,proof_refl(unary(real,w)),proof_congruence(boolean.And,proof_refl(term(le,a,w)),comparison_second_normalized(le,w,b)));
  return topology_chain(topology_chain(left,change),proof_symm(topology_interval_member(w,a,b)));
}
static Theorem interval_right_normalized_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol v[]={a,b};
  return set_equal_membership(term(require_real_interval(topology_state),a,unary(require_to_real(topology_state),b)),term(require_real_interval(topology_state),a,b),interval_right_normalized_member,v);
}
static Theorem interval_right_normalized(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="topology interval ignores normalized right endpoint.v1",.arity=3,.equation=true,.derive=interval_right_normalized_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
/* Two one-sided proximity lemmas provide the complete order window of a ball. */
static Theorem ball_order_window(Symbol w,Symbol center,Symbol r,Theorem positive,Theorem lower,Theorem upper,Theorem realw,Theorem realcenter) {
  Symbol g=get_thm(positive)->x,le=require_real_le(topology_state);Theorem branches[2];
  Theorem cases=logic_from_truth(g,real_truth(topology_state,"real-le-linear",w,center));
  for(unsigned i=0;i<2;++i) {
    Symbol order=term(le,i?center:w,i?w:center),h=term(boolean.And,g,order);
    Theorem bounds=i?bool_implications_conjoin(logic_extract(h,order),logic_weaken(h,upper)):bool_implications_conjoin(logic_weaken(h,lower),logic_extract(h,order));
    Theorem ball=topology_implication(i?"real-right-ball":"real-left-ball",term(boolean.Pair,w,center),r,bool_implications_conjoin(logic_weaken(h,positive),bounds));
    branches[i]=ball_actual_points(w,center,r,ball,logic_weaken(h,realw),logic_weaken(h,realcenter));
  }
  return logic_or_cases(cases,branches[0],branches[1]);
}
/* Extend [a,old] to [a,next] using a covering ball centered at c. The
 * overlapping order window works on either side of c; no second proof is
 * needed when advancing past the supremum. */
static Theorem interval_cover_extension_schema(const Symbol *v) {
  Symbol a=v[0],old=v[1],next=v[2],c=v[3],r=v[4],family=v[5],u=v[6];
  Symbol interval=require_real_interval(topology_state),cover=require_plane_finite_subcover(topology_state),ball=require_plane_ball(topology_state),real=require_real(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state),sub=require_real_sub(topology_state);
  Symbol add=require_real_add(topology_state);
  Symbol prior=term(cover,term(interval,a,old),family),member=set_in(u,family),inside=set_subset(term(ball,c,r),u),positive=term(lt,boolean.False,r),lower=term(lt,term(sub,c,r),old),upper=term(lt,next,term(add,c,r));
  Symbol g=term(boolean.And,prior,term(boolean.And,member,term(boolean.And,inside,term(boolean.And,unary(real,c),term(boolean.And,positive,term(boolean.And,lower,upper))))));
  Symbol first=term(interval,a,old),target=term(interval,a,next),joined=set_union2(first,u),w=set_subset_witness(target,joined),h=term(boolean.And,g,set_in(w,target)),before=term(le,w,old);
  Theorem parts=logic_rewrite(logic_extract(h,set_in(w,target)),topology_interval_member(w,a,next));
  Symbol yes=term(boolean.And,h,before),no=term(boolean.And,h,unary(boolean.Not,before));
  Theorem small=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(yes,logic_and_left(parts)),bool_implications_conjoin(logic_weaken(yes,logic_and_left(logic_and_right(parts))),logic_extract(yes,before))),topology_interval_member(w,a,old));
  Theorem left=logic_rewrite_reverse(logic_or_intro(small,set_in(w,u),false),set_union2_membership(w,first,u));
  Theorem after=logic_rewrite_reverse(logic_extract(no,unary(boolean.Not,before)),topology_opened(lt,old,w));
  Theorem lo=topology_weak_strict(term(sub,c,r),old,w,topology_strict_to_weak(term(sub,c,r),old,logic_extract(no,lower)),after);
  Theorem hi=topology_weak_strict(w,next,term(add,c,r),logic_weaken(no,logic_and_right(logic_and_right(parts))),logic_extract(no,upper));
  Theorem wm=ball_order_window(w,c,r,logic_extract(no,positive),lo,hi,logic_weaken(no,logic_and_left(parts)),logic_extract(no,unary(real,c)));
  wm=topology_subset_member(w,term(ball,c,r),u,logic_extract(no,inside),wm);
  Theorem right=logic_rewrite_reverse(logic_or_intro(wm,set_in(w,first),true),set_union2_membership(w,first,u));
  Theorem cases=logic_from_truth(h,proof_symm(bool_or_complement(before)));
  Theorem subset=set_subset_intro(target,joined,logic_curry(logic_or_cases(cases,left,right)));
  Theorem extended=topology_implication("finite-subcover-adjoin",term(boolean.Pair,first,u),family,bool_implications_conjoin(logic_extract(g,prior),logic_extract(g,member)));
  return topology_implication("finite-subcover-restrict",term(boolean.Pair,joined,target),family,bool_implications_conjoin(extended,subset));
}
static Theorem interval_cover_extension(Symbol a,Symbol old,Symbol next,Symbol c,Symbol r,Symbol family,Symbol u,Theorem prior,Theorem member,Theorem inside,Theorem realc,Theorem positive,Theorem lower,Theorem upper) {
  const ProofRecipe recipe={.library=true,.name="topology interval finite cover extension.v1",.arity=7,.derive_many=interval_cover_extension_schema};
  Symbol v[]={a,old,next,c,r,family,u};Theorem law=proof_recipe_apply_many(&recipe,v);
  Theorem args=bool_implications_conjoin(prior,bool_implications_conjoin(member,bool_implications_conjoin(inside,bool_implications_conjoin(realc,bool_implications_conjoin(positive,bool_implications_conjoin(lower,upper))))));
  return bool_implication_transitive(topology_matched(args,get_thm(law)->x),law);
}
static Theorem subtract_positive_below(Symbol c,Symbol r,Theorem positive) {
  Symbol value=term(require_real_sub(topology_state),c,r),lt=require_real_less(topology_state);
  Theorem t=strict_add(boolean.False,r,value,positive);
  Theorem left=topology_chain(real_eq("real-add-comm",boolean.False,value),real_eq("real-add-zero",value,value));
  Theorem right=topology_chain(real_eq("real-add-comm",r,value),subtract_add_cancel(c,r));
  return logic_rewrite(logic_rewrite(t,proof_congruence(lt,left,right)),real_comparison_inputs_normalized(topology_state,lt,value,c));
}
static Theorem add_positive_above(Symbol c,Symbol r,Theorem positive) {
  Symbol lt=require_real_less(topology_state),add=require_real_add(topology_state),right=term(add,c,r);
  Theorem t=strict_add(boolean.False,r,c,positive);
  Theorem left=topology_chain(real_eq("real-add-comm",boolean.False,c),real_eq("real-add-zero",c,c));
  t=logic_rewrite(t,proof_congruence(lt,left,real_eq("real-add-comm",r,c)));
  return logic_rewrite(t,lt_first_normalized(c,right));
}
static Theorem covered_endpoints_member(Symbol p,Symbol interval,Symbol predicate) {
  Theorem t=set_select_membership(p,interval,predicate);
  return topology_chain(t,proof_congruence(boolean.And,proof_refl(set_in(p,interval)),fol_evaluate(p,predicate)));
}
static Theorem interval_compact(void) {
  const char *deps[]={"compact-empty","interval-singleton","interval-endpoints","interval-nonempty","interval-supremum","finite-subcover-member","finite-subcover-adjoin","finite-subcover-restrict","real-left-ball","real-right-ball","real-right-neighbor"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-sup-approximation"));
  FolFold ci[4],in[4],pr[6],op[4];compact_scopes(ci);interval_scopes(in);proximity_scopes(pr);open_scopes(op);
  Symbol ops[]={require_real_sup(topology_state),require_real_upper_bound(topology_state),require_real_sup_defined(topology_state),require_select(topology_state),require_real_abs(topology_state),require_plane_distance(topology_state)};FolFold folds[6];
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol intervalop=require_real_interval(topology_state),cover=require_plane_finite_subcover(topology_state),compact=require_plane_compact(topology_state),to=require_to_real(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state),sub=require_real_sub(topology_state);
  Symbol a=X,b=Y,interval=term(intervalop,a,b),z=boolean.False,empty=term(equality_axioms.Eq,interval,z);
  Theorem empty_case=logic_eq_rewrite(logic_from_truth(term(boolean.And,boolean.True,empty),topology_truth("compact-empty",X,Y)),fol_object_congruence(logic_eq_symmetry(logic_extract(term(boolean.And,boolean.True,empty),empty)),unary(compact,context.Bvar0)));
  Symbol ne=unary(boolean.Not,empty),g=term(boolean.And,boolean.True,ne);
  Theorem def=topology_opened(compact,interval,interval);Symbol all=topology_application(get_thm(def)->f,boolean.And).y,family=fol_witness(all,false),coverclaim=term(require_plane_open_cover(topology_state),interval,family),h=term(boolean.And,g,coverclaim);
  Theorem full=logic_rewrite(logic_extract(h,coverclaim),topology_opened(require_plane_open_cover(topology_state),interval,family));
  Symbol predicate=term(cover,term(intervalop,ctx_lift(a),context.Bvar0),ctx_lift(family)),good=set_select(interval,predicate),s=unary(require_real_sup(topology_state),good),a0=unary(to,a);
  Theorem order=logic_rewrite(logic_extract(h,ne),topology_exact_truth(topology_truth("interval-nonempty",a,b)));
  Theorem first=topology_matched(logic_and_left(topology_implication("interval-endpoints",a,b,order)),set_in(a0,interval));
  Theorem degenerate=topology_chain(interval_right_normalized(a,a),topology_exact_truth(topology_truth("interval-singleton",a,a)));
  /* A single member of the cover handles the degenerate initial interval. */
  Theorem in_union=topology_subset_member(a0,interval,set_bigunion(family),logic_and_left(full),first);
  Theorem ex=logic_rewrite(in_union,bigunion_membership(a0,family));Symbol initial_u=fol_witness(get_thm(ex)->y,true);Theorem initial_witness=fol_exists_eliminate(ex);
  Theorem covers_u=topology_implication("finite-subcover-member",initial_u,family,logic_and_left(initial_witness));
  Theorem single_subset=singleton_subset_from_member(a0,initial_u,logic_and_right(initial_witness));
  Theorem single_cover=topology_implication("finite-subcover-restrict",term(boolean.Pair,initial_u,set_singleton(a0)),family,bool_implications_conjoin(covers_u,single_subset));
  Theorem initial_cover=logic_rewrite_reverse(single_cover,proof_congruence(cover,degenerate,proof_refl(family)));
  Theorem initial_member=logic_rewrite_reverse(bool_implications_conjoin(first,initial_cover),covered_endpoints_member(a0,interval,predicate));
  Theorem nonempty=set_member_nonempty(good,a0,initial_member);
  Theorem subset=logic_from_truth(h,proof_equation(set_select_subset(interval,predicate)));
  Theorem defined=sup_defined(good,b,nonempty,interval_subset_upper(good,a,b,subset));
  Theorem si=topology_implication("interval-supremum",term(boolean.Pair,good,a),b,bool_implications_conjoin(nonempty,subset));
  Theorem sbounds=logic_rewrite(si,topology_interval_member(s,a,b)),real_s=logic_and_left(sbounds);
  in_union=topology_subset_member(s,interval,set_bigunion(family),logic_and_left(full),si);
  ex=logic_rewrite(in_union,bigunion_membership(s,family));Symbol u=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex),u_member=logic_and_left(at);
  Theorem open=logic_apply(fol_all_eliminate(logic_and_right(full),u),u_member);
  ex=open_radius(u,s,open,logic_and_right(at));Symbol r=fol_witness(get_thm(ex)->y,true);Theorem neighborhood=fol_exists_eliminate(ex),positive=logic_and_right(logic_and_left(neighborhood)),inside=logic_and_right(neighborhood);
  Symbol left=term(sub,s,r);Theorem lower=subtract_positive_below(s,r,positive),upper=add_positive_above(s,r,positive);
  ex=real_use("real-sup-approximation",good,left,bool_implications_conjoin(defined,lower));
  Symbol old=fol_witness(get_thm(ex)->y,true);Theorem approx=fol_exists_eliminate(ex);
  Theorem old_parts=logic_rewrite(logic_and_left(approx),covered_endpoints_member(old,interval,predicate));
  Theorem at_sup=interval_cover_extension(a,old,s,s,r,family,u,logic_and_right(old_parts),u_member,inside,real_s,positive,logic_and_right(approx),upper);
  /* If the supremum were short of b, the same neighborhood extends beyond it. */
  Symbol reached=term(le,b,s),bad=unary(boolean.Not,reached),k=term(boolean.And,h,bad);
  Theorem before=logic_rewrite_reverse(logic_extract(k,bad),topology_opened(lt,s,b));
  ex=topology_implication("real-right-neighbor",term(boolean.Pair,s,b),r,bool_implications_conjoin(before,logic_weaken(k,positive)));
  Symbol t=fol_witness(get_thm(ex)->y,true);Theorem near=fol_exists_eliminate(ex),real_t=logic_and_left(near),bounds=logic_and_right(near),st=logic_and_left(bounds),tb=logic_and_left(logic_and_right(bounds));
  Theorem ball_member=ball_actual_center(t,s,r,logic_and_right(logic_and_right(bounds)),logic_weaken(k,real_s));
  Theorem distance=logic_and_right(logic_rewrite(ball_member,ball_membership(t,s,r)));
  distance=logic_eq_rewrite(distance,topology_guarded_argument(lt,actual_real_distance(t,s,real_t,logic_weaken(k,real_s)),r,false));
  Symbol delta=term(sub,t,s),abs=unary(require_real_abs(topology_state),delta);
  Theorem delta_bound=topology_weak_strict(delta,abs,r,logic_from_truth(k,abs_bound(delta,false)),distance);
  Theorem next_upper=logic_rewrite(delta_bound,subtract_compare(t,s,r));
  Theorem at_next=interval_cover_extension(a,s,t,s,r,family,u,logic_weaken(k,at_sup),logic_weaken(k,u_member),logic_weaken(k,inside),logic_weaken(k,real_s),logic_weaken(k,positive),logic_weaken(k,lower),next_upper);
  Theorem lower_t=topology_weak_strict(a,s,t,logic_weaken(k,logic_and_left(logic_and_right(sbounds))),st);
  Theorem ti=logic_rewrite_reverse(bool_implications_conjoin(real_t,bool_implications_conjoin(topology_strict_to_weak(a,t,lower_t),topology_strict_to_weak(t,b,tb))),topology_interval_member(t,a,b));
  Theorem tg=logic_rewrite_reverse(bool_implications_conjoin(ti,at_next),covered_endpoints_member(t,interval,predicate));
  Theorem sup_upper=real_use("real-sup-upper",good,good,logic_weaken(k,defined));
  Theorem ts=upper_member(good,s,t,sup_upper,tg);
  Theorem contradiction=logic_contradiction(ts,logic_rewrite(st,topology_opened(lt,s,t)),z);
  Theorem bs=logic_rewrite(topology_negate_after_contradiction(contradiction),proof_equation_symm(proof_instantiate(boolean.involution,reached,Y)));
  Symbol final_interval=term(intervalop,a,s),w=set_subset_witness(interval,final_interval),j=term(boolean.And,h,set_in(w,interval));
  Theorem wm=logic_rewrite(logic_extract(j,set_in(w,interval)),topology_interval_member(w,a,b));
  Theorem ws=topology_transitive(w,b,s,logic_and_right(logic_and_right(wm)),logic_weaken(j,bs));
  Theorem final_member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(wm),bool_implications_conjoin(logic_and_left(logic_and_right(wm)),ws)),topology_interval_member(w,a,s));
  Theorem final_subset=set_subset_intro(interval,final_interval,logic_curry(final_member));
  Theorem finite=topology_implication("finite-subcover-restrict",term(boolean.Pair,final_interval,interval),family,bool_implications_conjoin(at_sup,final_subset));
  Theorem every=fol_all_intro(all,logic_curry(finite));
  Theorem typed=topology_subset_chain(interval,require_real_set(topology_state),require_complex_set(topology_state),logic_from_truth(g,interval_subset_reals(a,b)),logic_from_truth(g,reals_subset_complexes()));
  Theorem nonempty_case=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,every),get_thm(def)->f),def);
  Theorem cases=logic_from_truth(boolean.True,proof_symm(bool_or_complement(empty)));
  Theorem result=logic_close(logic_or_cases(cases,empty_case,nonempty_case));
  for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  close_open_scopes(op);proximity_end(pr);for(int i=3;i>=0;--i)fol_fold_end(in+i);compact_end(ci);
  return result;
}
Theorem topology_add_positive_above(Symbol c,Symbol r,Theorem positive) {
  return add_positive_above(c,r,positive);
}
Theorem topology_subtract_positive_below(Symbol c,Symbol r,Theorem positive) {
  return subtract_positive_below(c,r,positive);
}
