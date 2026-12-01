/* One supported coordinate contributes its signed value exactly once. */
static Symbol finite_sum_delta_body(Symbol index,Symbol value){
 return ite(eq_value(ctx_lift(index),context.Bvar0),ctx_lift(value),boolean.False);
}
static Symbol finite_sum_delta_result(Symbol n,Symbol data){
 Symbol index=un(boolean.P0,data),value=un(boolean.P1,data);
 return eq_value(finite_sum(n,finite_sum_delta_body(index,value)),un(to_int,value));
}
static Theorem finite_sum_reject_equality(Symbol key,Symbol n,Theorem member){
 Symbol g=get_thm(member)->x,test=eq_value(key,n),h=and(g,test),b=context.Bvar0;
 Theorem exact=logic_and_right(logic_assume(h));
 Theorem current=fol_object_congruence(exact,set_in(b,ctx_lift(n)));
 Theorem self=fol_eq_rewrite_bounded(logic_weaken(h,member),current,NULL);
 Theorem impossible=logic_from_truth(h,proof_equation(set_law("membership-irreflexive",n,Y)));
 Theorem deny=logic_curry(logic_contradiction(self,impossible,boolean.False));
 return fol_rewrite(deny,boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}
static Theorem finite_sum_delta_value(Symbol key,Symbol n,Symbol value,Theorem known,bool yes){
 Symbol g=get_thm(known)->x,z=boolean.False;
 Symbol gate=eq_value(key,n),condition=yes?gate:neg(gate),raw=ite(gate,value,z),goal=yes?value:z;
 Theorem fold=fol_value(n,finite_sum_delta_body(key,value));
 fold=proof_trans(fold,fol_equal(get_thm(fold)->f,raw));
 Theorem expression=proof_refl(raw);
 if(!yes)expression=proof_symm(ite_swap(gate,z,value));
 Symbol alternative=yes?z:value;
 Theorem choose=proof_trans(ite_same_then(condition,goal,alternative,goal),ite_diagonal(condition,goal));
 ConditionalEquation selection=conditional_selection(condition,ite(condition,goal,alternative),goal,choose);
 Theorem closed=conditional_predicate_with_round(selection,logic_proposition(condition));
 Theorem selected=interval_apply(logic_from_truth(g,proof_equation(closed)),known);
 selected=finite_sum_join(guarded_exact(g,expression),selected);
 return finite_sum_join(guarded_exact(g,fold),selected);
}
typedef struct {Symbol key,n,value;Theorem natural,key_equal;} DeltaSum;
static Theorem finite_sum_delta_away(Symbol i,Symbol h,void *data){
 DeltaSum *q=data;
 Symbol b=context.Bvar0;
 /* The agreement quantifier supplies i in toNat(n). Move only its bound. */
 Theorem cap=logic_and_right(logic_assume(h));
 Theorem normal=interval_apply(interval_law(h,"to-nat-identity",q->n,Y),logic_weaken(h,q->natural));
 Symbol expected=set_in(i,un(to_nat,q->n));
 cap=fol_align_conclusion(cap,expected);
 cap=fol_eq_rewrite_bounded(cap,fol_object_congruence(normal,set_in(ctx_lift(i),b)),NULL);
 Theorem outside=finite_sum_reject_equality(i,q->n,cap);
 Symbol condition=neg(eq_value(b,ctx_lift(i)));
 Theorem eq=fol_object_congruence(logic_eq_symmetry(logic_weaken(h,q->key_equal)),condition);
 /* finite_sum_reject_equality used i=n; reverse the comparison before
  * replacing n by the distinguished coordinate. */
 Symbol c=eq_value(q->n,i);
 Theorem commute=eq_symmetric_values(i,q->n);
 outside=fol_rewrite(outside,proof_diagonal_congruence(boolean.Not,commute));
 outside=fol_align_conclusion(outside,neg(c));
 outside=fol_eq_rewrite_bounded(outside,eq,NULL);
 Theorem value=finite_sum_delta_value(q->key,i,q->value,outside,false);
 return finite_sum_join(value,guarded_exact(h,proof_symm(fol_value(i,boolean.False))));
}
static Theorem finite_sum_delta_step(Symbol n,Theorem number,Theorem previous){
 Symbol g0=get_thm(number)->x,key=un(boolean.P0,Y),value=un(boolean.P1,Y),z=boolean.False;
 Symbol sn=un(require_successor(state),n),premise=set_in(key,sn),g=and(g0,premise);
 Symbol body=finite_sum_delta_body(key,value),selected=set_in(key,n),last=eq_value(key,n),add=require_integer_add(state);
 Theorem member=logic_and_right(logic_assume(g));
 Theorem cases=fol_rewrite(member,product_successor_membership(n,key));
 Symbol earlier=and(g,selected),final=and(g,last);
 Theorem first=logic_and_right(logic_assume(earlier));
 Theorem old=interval_apply(logic_weaken(earlier,previous),first);
 Theorem outside=finite_sum_reject_equality(key,n,first);
 Theorem next=finite_sum_delta_value(key,n,value,outside,false);
 Theorem advancing=finite_sum_next(n,body,logic_weaken(earlier,number));
 Theorem many=finite_sum_join(advancing,binary_congruence(add,old,next));
 Theorem right_zero=exact_arithmetic("int-add-zero-right",un(to_int,value),Y);
 right_zero=proof_trans(right_zero,exact_arithmetic("to-int-idempotent",value,Y));
 many=finite_sum_join(many,guarded_exact(earlier,right_zero));

 Theorem equal=logic_and_right(logic_assume(final));
 DeltaSum q={.key=key,.n=n,.value=value,.natural=number,.key_equal=equal};
 Theorem empty=finite_sum_agree(n,body,z,final,finite_sum_delta_away,&q);
 Theorem all_zero=interval_apply(interval_law(final,"integer-finite-sum-constant-zero",n,Y),logic_weaken(final,number));
 empty=finite_sum_join(empty,all_zero);
 Theorem item=finite_sum_delta_value(key,n,value,equal,true);
 Theorem final_step=finite_sum_next(n,body,logic_weaken(final,number));
 Theorem single=finite_sum_join(final_step,binary_congruence(add,empty,item));
 single=finite_sum_join(single,guarded_exact(final,exact_arithmetic("int-add-zero-left",value,Y)));
 Symbol statement=finite_sum_delta_result(sn,Y);
 Theorem result=logic_or_cases(cases,interval_match(many,statement),interval_match(single,statement));
 return logic_curry(result);
}
static Theorem finite_sum_single_position(void){
 Symbol z=boolean.False,b=context.Bvar0,key=un(boolean.P0,Y);
 Symbol input=set_in(key,z),claim=finite_sum_delta_result(z,Y);
 Theorem nothing=fol_rewrite(logic_assume(input),set_empty(key));
 Theorem arbitrary=boolean_tautology(term(boolean.Impl,z,claim),1,&claim);
 Theorem base=interval_apply(logic_from_truth(input,proof_equation(arbitrary)),nothing);
 base=logic_close(logic_curry(logic_weaken(and(boolean.True,input),base)));
 Symbol value=un(boolean.P1,Y),f=finite_sum_delta_body(key,value);
 Symbol result=eq_value(finite_sum(b,sum_function_lift(f)),ctx_lift(un(to_int,value)));
 Symbol body=term(boolean.Impl,set_in(ctx_lift(key),b),result);
 Theorem induction=finite_sum_from_induction(body,base,finite_sum_delta_step,X);
 Symbol g=and(un(nat,X),set_in(key,X));
 return interval_apply(logic_weaken(g,induction),logic_and_right(logic_assume(g)));
}
