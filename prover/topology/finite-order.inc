/* Attained finite extrema, independent of plane/grid geometry. */
static void finite_order_scopes(FolFold opens[4],FolFold folds[4]) {
  open_scopes(opens);Symbol ops[]={require_real_least(topology_state),require_finite(topology_state),require_real(topology_state),require_real_le(topology_state)};
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
}
static void finite_order_end(FolFold opens[4],FolFold folds[4]) {
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  close_open_scopes(opens);
}
static Symbol least_lower(Symbol x,Symbol s) {
  return quant_all_implies(set_in(context.Bvar0,ctx_lift(s)),term(require_real_le(topology_state),ctx_lift(x),context.Bvar0));
}
static Symbol has_least(Symbol s) {return quant_exists(term(require_real_least(topology_state),context.Bvar0,ctx_lift(s)));}
static Theorem least_finish(Symbol x,Symbol s,Theorem real,Theorem member,Theorem lower) {
  Theorem def=topology_opened(require_real_least(topology_state),x,s);
  return logic_rewrite_reverse(topology_matched(bool_implications_conjoin(real,bool_implications_conjoin(member,lower)),get_thm(def)->f),def);
}
static Theorem real_least_singleton(void) {
  require_real_theorem(topology_state,real_challenge("real-le-linear"));
  FolFold opens[4],folds[4];finite_order_scopes(opens,folds);
  Symbol g=unary(require_real(topology_state),X),s=set_singleton(X),all=least_lower(X,s),y=fol_witness(all,false),h=term(boolean.And,g,set_in(y,s)),le=require_real_le(topology_state);
  Theorem same=logic_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(y,X));
  Theorem lower=logic_eq_rewrite(logic_from_truth(h,le_reflexive(X)),topology_guarded_argument(le,logic_eq_symmetry(same),X,true));
  lower=fol_all_intro(all,logic_curry(lower));
  Theorem member=logic_rewrite_reverse(logic_from_truth(g,proof_equation(eq_introduce(proof_refl(X)))),set_singleton_membership(X,X));
  Theorem result=least_finish(X,s,logic_assume(g),member,lower);finite_order_end(opens,folds);return result;
}
static Theorem real_least_unique(void) {
  require_real_theorem(topology_state,real_challenge("real-le-antisymmetric"));require_real_theorem(topology_state,real_challenge("real-normalize"));
  FolFold opens[4],folds[4];finite_order_scopes(opens,folds);
  Symbol least=require_real_least(topology_state),a=unary(boolean.P0,X),b=unary(boolean.P1,X),g=term(boolean.And,term(least,a,Y),term(least,b,Y));
  Theorem given=logic_assume(g),parts[]={logic_rewrite(logic_and_left(given),topology_opened(least,a,Y)),logic_rewrite(logic_and_right(given),topology_opened(least,b,Y))};
  Theorem ab=logic_apply(fol_all_eliminate(logic_and_right(logic_and_right(parts[0])),b),logic_and_left(logic_and_right(parts[1]))),ba=logic_apply(fol_all_eliminate(logic_and_right(logic_and_right(parts[1])),a),logic_and_left(logic_and_right(parts[0])));
  Theorem equal=logic_rewrite(bool_implications_conjoin(ab,ba),real_eq("real-le-antisymmetric",a,b));
  Theorem result=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(real_fixed(a,logic_and_left(parts[0]))),equal),real_fixed(b,logic_and_left(parts[1])));finite_order_end(opens,folds);return result;
}
static Theorem real_least_insert(void) {
  const char *deps[]={"real-min-valid","real-le-linear","real-le-min","real-min-comm","real-le-transitive","real-normalize"};for(unsigned i=0;i<6;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold opens[4],folds[4];finite_order_scopes(opens,folds);
  Symbol least=require_real_least(topology_state),real=require_real(topology_state),min=require_real_min(topology_state),le=require_real_le(topology_state),m=unary(boolean.P0,X),x=unary(boolean.P1,X),g=term(boolean.And,term(least,m,Y),unary(real,x)),joined=set_union2(Y,set_singleton(x)),value=term(min,m,x);
  Theorem given=logic_assume(g),old=logic_rewrite(logic_and_left(given),topology_opened(least,m,Y)),oldRest=logic_and_right(old);
  Theorem oldMember=logic_rewrite_reverse(logic_or_intro(logic_and_left(oldRest),eq_value(m,x),false),set_insert_membership(m,Y,x));
  Theorem newMember=logic_rewrite_reverse(logic_or_intro(logic_from_truth(g,proof_equation(eq_introduce(proof_refl(x)))),set_in(x,Y),true),set_insert_membership(x,Y,x));
  Theorem alternatives=logic_from_truth(g,real_truth(topology_state,"real-le-linear",m,x)),branches[2];Symbol choices[]={term(le,m,x),term(le,x,m)};
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,choices[i]),small=i?x:m,large=i?m:x;
    Theorem selected=logic_rewrite(logic_and_right(logic_assume(h)),real_eq("real-le-min",small,large));
    if(i)selected=topology_equal_chain(topology_exact_under(h,real_eq("real-min-comm",m,x)),selected);
    selected=topology_equal_chain(selected,real_fixed(small,logic_weaken(h,i?logic_and_right(given):logic_and_left(old))));
    Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(selected),joined,false);
    branches[i]=logic_eq_rewrite(topology_matched(logic_weaken(h,i?newMember:oldMember),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  }
  Theorem member=logic_or_cases(alternatives,branches[0],branches[1]);
  Symbol all=least_lower(value,joined),y=fol_witness(all,false),h=term(boolean.And,g,set_in(y,joined));
  Theorem cases=logic_rewrite(logic_and_right(logic_assume(h)),set_insert_membership(y,Y,x));
  Symbol left=term(boolean.And,h,set_in(y,Y)),right=term(boolean.And,h,eq_value(y,x));
  Theorem my=logic_apply(fol_all_eliminate(logic_weaken(left,logic_and_right(oldRest)),y),logic_and_right(logic_assume(left)));
  Theorem first=topology_transitive(value,m,y,logic_from_truth(left,min_bound(m,x,false)),my);
  Theorem second=logic_eq_rewrite(logic_from_truth(right,min_bound(m,x,true)),topology_guarded_argument(le,logic_eq_symmetry(logic_and_right(logic_assume(right))),value,true));
  Theorem lower=fol_all_intro(all,logic_curry(logic_or_cases(cases,first,second)));
  Theorem result=least_finish(value,joined,logic_from_truth(g,real_truth(topology_state,"real-min-valid",m,x)),member,lower);finite_order_end(opens,folds);return result;
}
static Symbol least_or_empty(Symbol s) {return term(boolean.Or,eq_value(s,boolean.False),has_least(s));}
static Theorem finite_real_minimum_exists(void) {
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-induction"));
  require_topology_theorem(topology_state,jordan_challenge("real-least-singleton"));require_topology_theorem(topology_state,jordan_challenge("real-least-insert"));
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold opens[4],folds[4];finite_order_scopes(opens,folds);
  Symbol reals=require_real_set(topology_state),least=require_real_least(topology_state),z=boolean.False;
  Symbol predicate=term(boolean.Impl,set_subset(context.Bvar0,ctx_lift(reals)),least_or_empty(context.Bvar0));
  Theorem law=topology_cardinal_truth("finite-induction",predicate,predicate);ThmBody statement=topology_application(get_thm(law)->f,boolean.Impl),premise=topology_application(statement.x,boolean.And);
  Symbol baseguard=term(boolean.And,boolean.True,set_subset(z,reals));
  Theorem base=logic_curry(logic_or_intro(logic_from_truth(baseguard,proof_equation(eq_introduce(proof_refl(z)))),has_least(z),false));
  Theorem evaluation=topology_chain(ite_round_definition(ctx_let(z,predicate)),fol_evaluate(z,predicate));base=logic_rewrite_reverse(topology_matched(base,get_thm(evaluation)->f),evaluation);
  Symbol pair=fol_witness(premise.y,false),a=unary(boolean.P0,pair),x=unary(boolean.P1,pair),joined=set_union2(a,set_singleton(x)),fresh=unary(boolean.Not,set_in(x,a)),ih=term(boolean.Impl,set_subset(a,reals),least_or_empty(a));
  Symbol g=term(boolean.And,term(boolean.And,term(boolean.And,boolean.True,fresh),ih),set_subset(joined,reals));
  Theorem typed=logic_and_right(logic_assume(g));Symbol y=set_subset_witness(a,reals),h=term(boolean.And,g,set_in(y,a));
  Theorem member=logic_rewrite_reverse(logic_or_intro(logic_and_right(logic_assume(h)),eq_value(y,x),false),set_insert_membership(y,a,x));
  Theorem inherited=set_subset_intro(a,reals,logic_curry(topology_subset_member(y,joined,reals,logic_weaken(h,typed),member)));
  Theorem self=logic_from_truth(g,proof_equation(eq_introduce(proof_refl(x))));
  member=logic_rewrite_reverse(logic_or_intro(self,set_in(x,a),true),set_insert_membership(x,a,x));
  Theorem xreal=logic_rewrite(topology_subset_member(x,joined,reals,typed,member),real_eq("real-set-membership",x,x));
  Theorem old=logic_apply(logic_extract(g,ih),inherited),branches[2];
  h=term(boolean.And,g,eq_value(a,z));
  Theorem singleton=topology_implication("real-least-singleton",x,x,logic_weaken(h,xreal));
  Theorem reduction=topology_equal_chain(topology_guarded_argument(sets.Union2,logic_and_right(logic_assume(h)),set_singleton(x),false),topology_exact_under(h,set_union_empty(set_singleton(x))));
  Theorem transport=topology_guarded_argument(least,logic_eq_symmetry(reduction),x,true);
  Theorem at=logic_eq_rewrite(topology_matched(singleton,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  branches[0]=logic_or_intro(fol_exists_intro(has_least(joined),x,at),eq_value(joined,z),true);
  h=term(boolean.And,g,has_least(a));Theorem ex=logic_and_right(logic_assume(h));Symbol m=fol_witness(get_thm(ex)->y,true);
  at=fol_exists_eliminate(ex);
  Theorem inserted=topology_implication("real-least-insert",term(boolean.Pair,m,x),a,bool_implications_conjoin(at,logic_weaken(h,xreal)));
  branches[1]=logic_or_intro(fol_exists_intro(has_least(joined),term(require_real_min(topology_state),m,x),inserted),eq_value(joined,z),true);
  Theorem next=logic_or_cases(old,branches[0],branches[1]);next=logic_curry(logic_curry(logic_curry(next)));
  next=topology_matched(next,get_thm(fol_evaluate(pair,fol_body(premise.y,false)))->f);
  Theorem steps=fol_all_intro(premise.y,next),induction=logic_apply(logic_from_truth(boolean.True,law),topology_matched(bool_implications_conjoin(base,steps),statement.x));
  Symbol finalguard=term(boolean.And,unary(require_finite(topology_state),X),term(boolean.And,set_subset(X,reals),unary(boolean.Not,eq_value(X,z))));
  Theorem given=logic_assume(finalguard),rest=logic_and_right(given);
  at=fol_all_eliminate(logic_from_truth(finalguard,logic_close(induction)),X);
  at=logic_apply(at,topology_matched(logic_and_left(given),topology_application(get_thm(at)->y,boolean.Impl).x));
  at=logic_apply(topology_matched(at,term(boolean.Impl,set_subset(X,reals),least_or_empty(X))),logic_and_left(rest));
  Symbol empty=eq_value(X,z),exists=has_least(X),atoms[]={empty,exists},p=term(boolean.And,term(boolean.Or,empty,exists),unary(boolean.Not,empty));
  Theorem result=logic_apply(logic_from_truth(finalguard,boolean_tautology(term(boolean.Impl,p,exists),2,atoms)),topology_matched(bool_implications_conjoin(at,logic_and_right(rest)),p));
  finite_order_end(opens,folds);return result;
}
static Theorem real_minimum_choice(void) {
  FolFold opens[4],folds[4];finite_order_scopes(opens,folds);
  Symbol minimum=require_real_set_minimum(topology_state),least=require_real_least(topology_state),g=has_least(X);
  Theorem at=fol_exists_eliminate(logic_assume(g));
  /* Normalize the named unary call without opening the least-element predicate. */
  Theorem result=topology_matched(at,term(least,unary(minimum,X),X));finite_order_end(opens,folds);return result;
}
static Theorem finite_real_minimum(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-real-minimum-exists"));
  require_topology_theorem(topology_state,jordan_challenge("real-minimum-choice"));
  FolFold opens[4],folds[4];finite_order_scopes(opens,folds);
  Symbol g=term(boolean.And,unary(require_finite(topology_state),X),term(boolean.And,set_subset(X,require_real_set(topology_state)),unary(boolean.Not,eq_value(X,boolean.False))));
  Theorem exists=topology_implication("finite-real-minimum-exists",X,Y,logic_assume(g));
  Theorem result=topology_implication("real-minimum-choice",X,Y,exists);finite_order_end(opens,folds);return result;
}
