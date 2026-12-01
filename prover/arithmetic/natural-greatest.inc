/* A subset of a finite ordinal, given one member, has a greatest member.
 * The set and its known member are parameters of the ordinary induction. */
static Symbol natural_maximum_set(void){return un(boolean.P1,Y);}
static Symbol natural_maximum_witness(void){return un(boolean.P0,Y);}
static Symbol natural_maximum_premise(Symbol n,Symbol a,Symbol w){
 return and(set_subset(a,n),set_in(w,a));
}
static Symbol natural_maximum_exists(Symbol a){
 Symbol i=context.Bvar0,j=ctx_bvar(1),outer=ctx_lift(a);
 Symbol higher=term(boolean.Or,set_in(i,j),eq_value(i,j));
 Symbol all=quant_all_implies(set_in(i,ctx_lift(outer)),higher);
 return quant_exists_and(set_in(i,outer),all);
}
static Theorem natural_maximum_split(Symbol n,Symbol x,Theorem member){
 Symbol before=set_in(x,n),equal=eq_value(x,n);
 Theorem law=set_law("successor-membership",n,x);
 Theorem exact=proof_equation(eq_eliminate(proof_as_application(law,equality_axioms.Eq,
   set_in(x,un(require_successor(state),n)),term(boolean.Or,before,equal))));
 return fol_rewrite(member,exact);
}
static Theorem natural_maximum_bound(Symbol a,Symbol n,Symbol x,Theorem subset,Theorem member){
 Symbol g=get_thm(member)->x;
 Theorem rule=logic_from_truth(g,proof_equation(set_subset_eliminate(x,a,n)));
 return logic_apply(logic_apply(rule,logic_weaken(g,subset)),member);
}
static Theorem natural_maximum_present(Symbol a,Symbol n,Symbol N,Theorem top,Theorem subset,Symbol goal){
 Symbol g=get_thm(top)->x;
 Theorem witness=fol_evaluate(n,fol_body(goal,true));
 Symbol all=app(get_thm(witness)->f,boolean.And).y,x=fol_witness(all,false);
 ThmBody row=app(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=and(g,row.x);
 Theorem in=natural_maximum_bound(a,N,x,subset,logic_and_right(logic_assume(h)));
 Theorem cases=fol_align_conclusion(natural_maximum_split(n,x,in),row.y);
 Theorem upper=fol_all_intro(all,logic_curry(cases));
 return fol_exists_intro(goal,n,bool_implications_conjoin(top,upper));
}
static Theorem natural_maximum_absent(Symbol a,Symbol n,Symbol N,Theorem absent,Theorem subset){
 Symbol g=get_thm(absent)->x,x=set_subset_witness(a,n),h=and(g,set_in(x,a));
 Theorem in=natural_maximum_bound(a,N,x,subset,logic_and_right(logic_assume(h)));
 Theorem cases=natural_maximum_split(n,x,in);
 Symbol smaller=set_in(x,n),same=eq_value(x,n),yes=and(h,smaller),no=and(h,same);
 Theorem substitute=logic_eq_argument(sets.In,logic_and_right(logic_assume(no)),a,false);
 Theorem bad=logic_eq_rewrite(logic_extract(no,set_in(x,a)),substitute);
 Theorem branch=logic_contradiction(bad,logic_weaken(no,absent),smaller);
 Theorem narrower=logic_or_cases(cases,logic_and_right(logic_assume(yes)),branch);
 return set_subset_intro(a,n,logic_curry(narrower));
}
static Theorem natural_maximum_step(Symbol n,Theorem number,Theorem hypothesis){
 Symbol g=get_thm(number)->x,a=natural_maximum_set(),w=natural_maximum_witness(),N=un(require_successor(state),n);
 Symbol input=natural_maximum_premise(N,a,w),h=and(g,input),test=set_in(n,a),yes=and(h,test),no=and(h,neg(test));
 Symbol goal=natural_maximum_exists(a);
 Theorem given=logic_and_right(logic_assume(h)),sub=logic_and_left(given),witness=logic_and_right(given);
 Theorem first=natural_maximum_present(a,n,N,logic_and_right(logic_assume(yes)),logic_weaken(yes,sub),goal);
 Theorem absent=logic_and_right(logic_assume(no));
 Theorem subset=natural_maximum_absent(a,n,N,absent,sub);
 Theorem premise=bool_implications_conjoin(subset,logic_weaken(no,witness));
 Theorem previous=logic_weaken(no,hypothesis);
 Theorem second=logic_apply(previous,fol_align_conclusion(premise,app(get_thm(previous)->y,boolean.Impl).x));
 second=fol_align_conclusion(second,goal);
 Theorem alternatives=logic_from_truth(h,proof_symm(bool_or_complement(test)));
 return logic_curry(logic_or_cases(alternatives,first,second));
}
static Theorem natural_bounded_greatest(void){
 prepare_set_theory("successor-membership");prepare_set_theory("nat-weak-induction");
 FolOperator ops[]={{nat,0,1},{require_successor(state),0,1}};
 FolFold folds[2];fol_operators_begin(folds,2,ops);
 Symbol a=natural_maximum_set(),w=natural_maximum_witness(),goal=natural_maximum_exists(a);
 Symbol zero=boolean.False,g=natural_maximum_premise(zero,a,w);
 Theorem parts=logic_assume(g);
 Theorem impossible=natural_maximum_bound(a,zero,w,logic_and_left(parts),logic_and_right(parts));
 impossible=fol_rewrite(impossible,set_empty(w));
 Theorem contradiction=logic_from_truth(g,proof_symm(bool_evaluate(neg(zero))));
 Theorem base=proof_equation(logic_contradiction(impossible,contradiction,goal));
 Symbol b=context.Bvar0,input=natural_maximum_premise(b,ctx_lift(a),ctx_lift(w));
 Symbol body=term(boolean.Impl,input,natural_maximum_exists(ctx_lift(a)));
 Theorem rule=natural_induction(body,base,natural_maximum_step,require_successor(state));
 Symbol premise=natural_maximum_premise(X,a,w),h=and(un(nat,X),premise);
 Theorem local=logic_assume(h);
 Theorem theorem=fol_all_eliminate(logic_from_truth(h,proof_equation(rule)),X);
 Theorem at=logic_apply(theorem,fol_align_conclusion(logic_and_left(local),app(get_thm(theorem)->y,boolean.Impl).x));
 Theorem result=logic_apply(at,fol_align_conclusion(logic_and_right(local),app(get_thm(at)->y,boolean.Impl).x));
 result=fol_align_conclusion(result,goal);
 fol_operators_end(folds,2);
 return result;
}
