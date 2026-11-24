/* Closed intervals live in the real subset of the plane. Their order interface
 * uses totalized comparisons, so endpoint normalization stays out of callers. */
static void interval_scopes(FolFold folds[4]) {
  Symbol ops[]={require_real_interval(topology_state),require_real_le(topology_state),require_real(topology_state),require_to_real(topology_state)};
  fol_prove_constant(require_real_set(topology_state));
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
}
static Theorem interval_member_schema(Symbol p,Symbol a,Symbol b) {
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold folds[4];interval_scopes(folds);
  Theorem def=topology_opened(require_real_interval(topology_state),a,b);ThmBody selection=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem t=topology_chain(proof_congruence(sets.In,proof_refl(p),def),set_select_membership(p,selection.x,selection.y));
  t=topology_chain(t,proof_congruence(boolean.And,real_eq("real-set-membership",p,p),fol_evaluate(p,selection.y)));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return t;
}
Theorem topology_interval_member(Symbol p,Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="topology closed interval membership.v1",.arity=3,.equation=true,.derive=interval_member_schema};
  return proof_recipe_apply(&r,p,a,b);
}
static Theorem interval_membership(void) {
  return eq_introduce(topology_interval_member(Y,term(boolean.P0,X,X),term(boolean.P1,X,X)));
}
static Theorem interval_subset_reals_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Theorem def=topology_opened(require_real_interval(topology_state),a,b);ThmBody selection=topology_application(get_thm(def)->f,require_select(topology_state));
  return topology_chain(proof_equation(set_select_subset(selection.x,selection.y)),proof_congruence(sets.Subset,proof_symm(def),proof_refl(selection.x)));
}
Theorem interval_subset_reals(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="topology closed interval contained in reals.v1",.arity=3,.equation=true,.derive=interval_subset_reals_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem interval_endpoints(void) {
  require_real_theorem(topology_state,real_challenge("real-le-linear"));
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold folds[4];interval_scopes(folds);
  Symbol le=require_real_le(topology_state),to=require_to_real(topology_state),g=term(le,X,Y);Theorem points[2];
  for(unsigned i=0;i<2;++i){Symbol p=i?Y:X,n=unary(to,p);Theorem left,right;
    if(i){left=logic_rewrite_reverse(logic_assume(g),comparison_second_normalized(le,X,Y));right=logic_from_truth(g,topology_chain(le_reflexive(Y),proof_symm(le_first_normalized(Y,Y))));}
    else{left=logic_from_truth(g,topology_chain(le_reflexive(X),proof_symm(comparison_second_normalized(le,X,X))));right=logic_rewrite_reverse(logic_assume(g),le_first_normalized(X,Y));}
    Theorem valid=logic_from_truth(g,real_truth(topology_state,"real-normalize-valid",p,p));
    points[i]=logic_rewrite_reverse(bool_implications_conjoin(valid,bool_implications_conjoin(left,right)),topology_interval_member(n,X,Y));
  }
  Theorem result=bool_implications_conjoin(points[0],points[1]);
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem interval_nonempty(void) {
  require_topology_theorem(topology_state,jordan_challenge("interval-endpoints"));
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  FolFold folds[4];interval_scopes(folds);
  Symbol interval=term(require_real_interval(topology_state),X,Y),g=unary(boolean.Not,term(equality_axioms.Eq,interval,boolean.False));
  Symbol w=set_nonempty_witness(interval),le=require_real_le(topology_state),h=term(le,X,Y);
  Theorem member=bool_implication_transitive(logic_assume(g),set_nonempty_member(interval));
  Theorem bounds=logic_and_right(logic_rewrite(member,topology_interval_member(w,X,Y)));
  Theorem forward=topology_transitive(X,w,Y,logic_and_left(bounds),logic_and_right(bounds));
  Theorem endpoints=topology_implication("interval-endpoints",X,Y,logic_assume(h));
  Symbol first=unary(require_to_real(topology_state),X);
  Theorem backward=set_member_nonempty(interval,first,topology_matched(logic_and_left(endpoints),set_in(first,interval)));
  Theorem result=eq_introduce(bool_implies_antisymm(forward,backward));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
/* Construct an upper bound from a subset of a closed interval. */
static Theorem interval_subset_upper(Symbol s,Symbol a,Symbol b,Theorem subset) {
  Symbol g=get_thm(subset)->x,interval=term(require_real_interval(topology_state),a,b),reals=require_real_set(topology_state);
  Theorem typed=topology_subset_chain(s,interval,reals,subset,logic_from_truth(g,interval_subset_reals(a,b)));
  Theorem def=topology_opened(require_real_upper_bound(topology_state),s,b);Symbol all=topology_application(get_thm(def)->f,boolean.And).y;
  Symbol w=fol_witness(all,false),h=term(boolean.And,g,set_in(w,s));
  Theorem inside=logic_apply(bool_implication_transitive(logic_weaken(h,subset),set_subset_eliminate(w,s,interval)),logic_extract(h,set_in(w,s)));
  Theorem upper=logic_and_right(logic_and_right(logic_rewrite(inside,topology_interval_member(w,a,b))));
  Theorem quantified=fol_all_intro(all,logic_curry(upper));
  return logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,quantified),get_thm(def)->f),def);
}
static Theorem interval_supremum(void) {
  const char *deps[]={"real-sup-valid","real-sup-upper","real-sup-least","real-le-transitive","real-set-membership"};
  for(unsigned i=0;i<5;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[4];interval_scopes(folds);FolFold upperfold,definedfold,supfold;
  Symbol upper=require_real_upper_bound(topology_state),defined=require_real_sup_defined(topology_state),sup=require_real_sup(topology_state);
  proof_recipes_add_constructor(upper);proof_recipes_add_constructor(defined);proof_recipes_add_constructor(sup);
  fol_fold_begin(&upperfold,upper);fol_fold_begin(&definedfold,defined);fol_fold_begin(&supfold,sup);
  Symbol s=term(boolean.P0,X,X),a=term(boolean.P1,X,X),b=Y,interval=term(require_real_interval(topology_state),a,b);
  Symbol ne=unary(boolean.Not,term(equality_axioms.Eq,s,boolean.False)),sub=set_subset(s,interval),g=term(boolean.And,ne,sub);
  Theorem subset=logic_extract(g,sub),bound=interval_subset_upper(s,a,b,subset);
  Theorem def=topology_opened(defined,s,s);Symbol ex=topology_application(get_thm(def)->f,boolean.And).y;
  Theorem exists=fol_exists_intro(ex,b,bound);
  Theorem valid=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(logic_extract(g,ne),exists),get_thm(def)->f),def);
  Theorem least=real_use("real-sup-least",s,b,bool_implications_conjoin(valid,bound));
  Theorem greatest=real_use("real-sup-upper",s,s,valid);
  Symbol value=unary(sup,s),w=set_nonempty_witness(s);
  Theorem member=bool_implication_transitive(logic_extract(g,ne),set_nonempty_member(s));
  Theorem inside=logic_apply(bool_implication_transitive(subset,set_subset_eliminate(w,s,interval)),member);
  Theorem lower=logic_and_left(logic_and_right(logic_rewrite(inside,topology_interval_member(w,a,b))));
  Theorem all=logic_and_right(logic_rewrite(greatest,topology_opened(upper,s,value)));
  Theorem at=logic_apply(fol_all_eliminate(all,w),member);
  lower=topology_transitive(a,w,value,lower,at);
  Theorem real=logic_from_truth(g,real_truth(topology_state,"real-sup-valid",s,s));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(real,bool_implications_conjoin(lower,least)),topology_interval_member(value,a,b));
  fol_fold_end(&supfold);fol_fold_end(&definedfold);fol_fold_end(&upperfold);
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

static Theorem interval_contained(void) {
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  FolFold folds[4];interval_scopes(folds);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("interval-contained")->recipe);
  Symbol g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=unary(boolean.P0,Y),d=unary(boolean.P1,Y),interval=require_real_interval(topology_state),small=term(interval,c,d),large=term(interval,a,b);
  Symbol w=set_subset_witness(small,large),h=term(boolean.And,g,set_in(w,small));
  Theorem given=logic_assume(h),bounds=logic_and_left(given),props=logic_rewrite(logic_and_right(given),topology_interval_member(w,c,d)),order=logic_and_right(props);
  Theorem lower=topology_transitive(a,c,w,logic_and_left(bounds),logic_and_left(order));
  Theorem upper=topology_transitive(w,d,b,logic_and_right(order),logic_and_right(bounds));
  Theorem member=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(logic_and_left(props),bool_implications_conjoin(lower,upper)),get_thm(topology_interval_member(w,a,b))->f),topology_interval_member(w,a,b));
  Theorem t=set_subset_intro(small,large,logic_curry(member));for(int i=3;i>=0;--i)fol_fold_end(folds+i);return t;
}
static Theorem separated_intervals_disjoint(void) {
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  FolFold folds[4];interval_scopes(folds);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("separated-intervals-disjoint")->recipe);
  Symbol g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=unary(boolean.P0,Y),d=unary(boolean.P1,Y),interval=require_real_interval(topology_state),first=term(interval,a,b),second=term(interval,c,d);
  Theorem def=set_disjoint_definition(first,second);Symbol all=get_thm(def)->f,w=fol_witness(all,false),h=term(boolean.And,g,set_in(w,first)),k=term(boolean.And,h,set_in(w,second));
  Theorem left=logic_rewrite(logic_extract(k,set_in(w,first)),topology_interval_member(w,a,b));
  Theorem right=logic_rewrite(logic_and_right(logic_assume(k)),topology_interval_member(w,c,d));
  Theorem backward=topology_transitive(c,w,b,logic_and_left(logic_and_right(right)),logic_and_right(logic_and_right(left)));
  Theorem negative=logic_rewrite(topology_matched(logic_extract(k,g),term(require_real_less(topology_state),b,c)),topology_opened(require_real_less(topology_state),b,c));
  Theorem absent=topology_negate_after_contradiction(logic_contradiction(backward,negative,boolean.False));
  Theorem t=logic_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),def);for(int i=3;i>=0;--i)fol_fold_end(folds+i);return t;
}
