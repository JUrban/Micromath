/* Ordinary integer sums of values on a finite natural interval. */
static Theorem finite_sum_join(Theorem a,Theorem b){
 ThmBody lhs=app(get_thm(a)->y,equality_axioms.Eq),rhs=app(get_thm(b)->y,equality_axioms.Eq);
 if(lhs.y!=rhs.x)b=interval_match(b,eq_value(lhs.y,rhs.y));
 return logic_eq_transitive(a,b);
}
static Symbol finite_sum(Symbol n,Symbol function){
 return term(require_integer_finite_sum(state),n,function);
}
static Symbol sum_function_lift(Symbol function){
 return ctx_comp(function,ctx_keep(context.Tail));
}
static Theorem finite_sum_expose(Symbol n,Symbol function,Theorem natural){
 Symbol g=get_thm(natural)->x,rec=require_natural_recursion(state),z=boolean.False;
 Theorem definition=opened(require_integer_finite_sum(state),n,function);
 ThmBody call=app(get_thm(definition)->f,rec);
 Theorem normal=interval_apply(interval_law(g,"to-nat-identity",n,Y),natural);
 Symbol formula=term(rec,term(boolean.Pair,z,context.Bvar0),sum_function_lift(call.y));
 return finite_sum_join(guarded_exact(g,definition),fol_object_congruence(normal,formula));
}
static Theorem finite_sum_zero(Symbol function){
 Symbol g=boolean.True,z=boolean.False,rec=require_natural_recursion(state);
 Theorem zero=logic_from_truth(g,proof_equation(set_law("nat-zero",X,Y)));
 Theorem definition=finite_sum_expose(z,function,zero);
 ThmBody call=app(app(get_thm(definition)->y,equality_axioms.Eq).y,rec);
 Theorem law=proof_equation(set_law("nat-recursion-zero",z,call.y));
 definition=finite_sum_join(definition,logic_from_truth(g,law));
 return eq_eliminate(proof_as_application(logic_close(definition),equality_axioms.Eq,finite_sum(z,function),z));
}
static Theorem finite_sum_next(Symbol n,Symbol function,Theorem natural){
 Symbol g=get_thm(natural)->x,z=boolean.False,rec=require_natural_recursion(state),
  succ=require_successor(state),add=require_integer_add(state);
 Symbol sn=un(succ,n);
 Theorem number=interval_apply(logic_from_truth(g,proof_equation(set_law("nat-successor",n,Y))),natural);
 Theorem definition=finite_sum_expose(sn,function,number);
 ThmBody call=app(app(get_thm(definition)->y,equality_axioms.Eq).y,rec);
 Symbol seed=term(boolean.Pair,z,n),previous=term(rec,seed,call.y),item=ctx_let(n,function);
 Theorem law=set_law("nat-recursion-successor",seed,call.y);
 Theorem step=interval_apply(logic_from_truth(g,proof_equation(law)),natural);
 Theorem fold=proof_symm(opened(rec,seed,call.y));
 Symbol result=app(get_thm(step)->y,equality_axioms.Eq).y;
 step=finite_sum_join(step,guarded_exact(g,simplify(result,1,&fold)));
 Theorem compute=fol_value(term(boolean.Pair,n,previous),call.y);
 compute=proof_trans(compute,fol_equal(get_thm(compute)->f,term(add,previous,item)));
 step=finite_sum_join(step,guarded_exact(g,compute));
 Theorem earlier=finite_sum_expose(n,function,natural);
 earlier=interval_match(earlier,eq_value(finite_sum(n,function),previous));
 step=finite_sum_join(step,argument_first(add,logic_eq_symmetry(earlier),item));
 return interval_match(finite_sum_join(definition,step),eq_value(finite_sum(sn,function),term(add,finite_sum(n,function),item)));
}

static Theorem finite_sum_zero_step(Symbol n,Theorem number,Theorem previous){
 Symbol g=get_thm(number)->x,z=boolean.False,add=require_integer_add(state);
 Theorem advance=finite_sum_next(n,z,number);
 previous=interval_match(previous,eq_value(finite_sum(n,z),z));
 Theorem value=guarded_exact(g,fol_value(n,z));
 Theorem both=finite_sum_join(advance,binary_congruence(add,previous,value));
 Theorem zero=exact_arithmetic("int-add-zero-left",z,Y);
 zero=proof_trans(zero,normal_zero(to_int));
 return finite_sum_join(both,guarded_exact(g,zero));
}
static Theorem finite_sum_integer_step(Symbol n,Theorem number,Theorem previous){
 Symbol g=get_thm(number)->x,add=require_integer_add(state);
 Theorem advance=finite_sum_next(n,Y,number);
 Symbol i=finite_sum(n,Y),item=ctx_let(n,Y);
 Theorem closed=interval_law(g,"int-add-closed",i,item);
 (void)previous;
 Theorem formed=interval_match(closed,un(integer,term(add,i,item)));
 Theorem equality=fol_object_congruence(logic_eq_symmetry(advance),un(integer,context.Bvar0));
 return fol_eq_rewrite_bounded(formed,equality,NULL);
}
static Theorem finite_sum_add_step(Symbol n,Theorem number,Theorem previous){
 Symbol g=get_thm(number)->x,add=require_integer_add(state),sn=un(require_successor(state),n);
 Symbol a=un(boolean.P0,Y),b=un(boolean.P1,Y),body=term(add,a,b);
 Symbol sa=finite_sum(n,a),sb=finite_sum(n,b),x=ctx_let(n,a),y=ctx_let(n,b);
 previous=interval_match(previous,eq_value(finite_sum(n,body),term(add,sa,sb)));
 Theorem step=finite_sum_next(n,body,number);
 Theorem item=fol_fold_context(add,a,b,ctx_extend(n));
 Symbol combined=term(add,x,y);
 Theorem selected=opened(context.Let,n,body);
 selected=proof_trans(selected,fol_equal(get_thm(selected)->f,get_thm(item)->out));
 selected=proof_trans(selected,item);
 selected=proof_trans(selected,fol_equal(get_thm(selected)->f,combined));
 Theorem left=finite_sum_join(step,binary_congruence(add,previous,guarded_exact(g,selected)));
 Theorem right=binary_congruence(add,finite_sum_next(n,a,number),finite_sum_next(n,b,number));
 Symbol from=term(add,term(add,sa,sb),combined),to=term(add,term(add,sa,x),term(add,sb,y));
 left=finite_sum_join(left,guarded_exact(g,integer_additive_equation(state,from,to)));
 return interval_match(finite_sum_join(left,logic_eq_symmetry(right)),
  eq_value(finite_sum(sn,body),term(add,finite_sum(sn,a),finite_sum(sn,b))));
}
static Theorem finite_sum_scale_step(Symbol n,Theorem number,Theorem previous){
 Symbol g=get_thm(number)->x,mul=require_integer_mul(state),add=require_integer_add(state),
  factor=un(boolean.P0,X),sa=finite_sum(n,Y),item=ctx_let(n,Y),body=term(mul,Y,ctx_lift(factor));
 previous=interval_match(previous,eq_value(finite_sum(n,body),term(mul,sa,factor)));
 Theorem pick=fol_value(n,body);
 Symbol product=term(mul,item,factor);
 pick=proof_trans(pick,fol_equal(get_thm(pick)->f,product));
 Theorem left=finite_sum_next(n,body,number);
 left=finite_sum_join(left,binary_congruence(add,previous,guarded_exact(g,pick)));
 Theorem combine=exact_arithmetic("int-mul-add-left",term(boolean.Pair,sa,item),factor);
 left=finite_sum_join(left,guarded_exact(g,proof_symm(combine)));
 Theorem right=argument_first(mul,finite_sum_next(n,Y,number),factor);
 return finite_sum_join(left,logic_eq_symmetry(right));
}

static Theorem finite_sum_from_induction(Symbol body,Theorem base,NaturalStep step,Symbol n){
 Symbol guard=un(nat,n);
 Theorem all=natural_induction(body,base,step,to_nat);
 return interval_apply(fol_all_eliminate(logic_from_truth(guard,proof_equation(all)),n),logic_assume(guard));
}
static Theorem finite_sum_linear(const char *name){
 Symbol z=boolean.False,b=context.Bvar0,fold=require_integer_finite_sum(state),
  add=require_integer_add(state),mul=require_integer_mul(state);
 Symbol body,n=X;
 Theorem base;
 NaturalStep step;
 if(!strcmp(name,"integer-finite-sum-constant-zero")){
  base=proof_equation(eq_introduce(finite_sum_zero(z)));
  body=eq_value(term(fold,b,z),z);
  step=finite_sum_zero_step;
 }else if(!strcmp(name,"integer-finite-sum-closed")){
  Theorem known=proof_equation(arith_law("int-zero",X,Y));
  base=proof_trans(known,proof_diagonal_congruence(integer,proof_symm(finite_sum_zero(Y))));
  body=un(integer,term(fold,b,sum_function_lift(Y)));
  step=finite_sum_integer_step;
 }else if(!strcmp(name,"integer-finite-sum-add")){
  Symbol a=un(boolean.P0,Y),bodies=un(boolean.P1,Y);
  Theorem both=proof_congruence(add,finite_sum_zero(a),finite_sum_zero(bodies));
  both=proof_trans(both,exact_arithmetic("int-add-zero-left",z,Y));
  both=proof_trans(both,normal_zero(to_int));
  base=proof_equation(eq_introduce(proof_trans(finite_sum_zero(term(add,a,bodies)),proof_symm(both))));
  Symbol f=sum_function_lift(a),h=sum_function_lift(bodies);
  body=eq_value(finite_sum(b,term(add,f,h)),term(add,finite_sum(b,f),finite_sum(b,h)));
  step=finite_sum_add_step;
 }else{
  Symbol factor=un(boolean.P0,X),family=term(mul,Y,ctx_lift(factor));n=un(boolean.P1,X);
  Theorem both=proof_congruence(mul,finite_sum_zero(Y),proof_refl(factor));
  both=proof_trans(both,exact_arithmetic("int-mul-zero-left",factor,Y));
  base=proof_equation(eq_introduce(proof_trans(finite_sum_zero(family),proof_symm(both))));
  Symbol f=sum_function_lift(Y),a=ctx_lift(factor);
  body=eq_value(finite_sum(b,term(mul,f,ctx_lift(a))),term(mul,finite_sum(b,f),a));
  step=finite_sum_scale_step;
 }
 return finite_sum_from_induction(body,base,step,n);
}

static Symbol finite_sum_rows(Symbol n,Symbol f,Symbol h,bool order){
 Symbol b=context.Bvar0;
 Symbol a=ctx_let(b,sum_function_lift(f)),c=ctx_let(b,sum_function_lift(h));
 Symbol body=order?term(require_integer_le(state),a,c):eq_value(a,c);
 return quant_all_implies(set_in(b,ctx_lift(n)),body);
}

static Theorem finite_sum_congruent(void){
 Symbol z=boolean.False,rec=require_natural_recursion(state),add=require_integer_add(state);
 Symbol n=un(to_nat,X),f=un(boolean.P0,Y),h=un(boolean.P1,Y),rows=finite_sum_rows(n,f,h,false);
 Theorem left=opened(require_integer_finite_sum(state),X,f),right=opened(require_integer_finite_sum(state),X,h);
 ThmBody lc=app(get_thm(left)->f,rec),rc=app(get_thm(right)->f,rec);
 Symbol input=term(boolean.Pair,z,X),bodies=term(boolean.Pair,lc.y,rc.y);
 Theorem law=arith_law("nat-recursion-congruence",input,bodies);
 Symbol all=app(get_thm(proof_equation(law))->f,boolean.Impl).x,w=fol_witness(all,false);
 Symbol k=un(boolean.P0,w),value=un(boolean.P1,w);
 ThmBody item=app(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Symbol g=and(rows,item.x);
 Theorem equal=fol_all_eliminate(logic_extract(g,rows),k);
 equal=fol_apply_bounded(equal,logic_extract(g,item.x),NULL);
 equal=argument_second(add,equal,value);
 Symbol pair=term(boolean.Pair,k,value);
 Theorem l=fol_value(pair,lc.y),r=fol_value(pair,rc.y);
 equal=interval_match(equal,eq_value(get_thm(l)->f,get_thm(r)->f));
 equal=finite_sum_join(guarded_exact(g,l),equal);
 equal=finite_sum_join(equal,guarded_exact(g,proof_symm(r)));
 equal=interval_match(equal,item.y);
 Theorem raw=interval_apply(logic_from_truth(rows,proof_equation(law)),fol_all_intro(all,logic_curry(equal)));
 raw=finite_sum_join(guarded_exact(rows,left),raw);
 return finite_sum_join(raw,guarded_exact(rows,proof_symm(right)));
}

static Theorem finite_sum_row_member(Symbol i,Symbol n,bool equal,Theorem premise){
 Theorem alternatives=equal?logic_or_intro(premise,set_in(i,n),true):logic_or_intro(premise,eq_value(i,n),false);
 Theorem inside=fol_rewrite_reverse(alternatives,product_successor_membership(n,i));
 return fol_align_conclusion(inside,set_in(i,un(require_successor(state),n)));
}
static Theorem finite_sum_monotone_step(Symbol n,Theorem number,Theorem previous){
 Symbol g=get_thm(number)->x,sn=un(require_successor(state),n),le=require_integer_le(state);
 Symbol f=un(boolean.P0,Y),h=un(boolean.P1,Y),rows=finite_sum_rows(sn,f,h,true);
 Symbol home=and(g,rows),old_rows=finite_sum_rows(n,f,h,true),i=fol_witness(old_rows,false),small=and(home,set_in(i,n));
 Theorem member=finite_sum_row_member(i,n,false,logic_and_right(logic_assume(small)));
 Theorem all=logic_extract(small,rows);
 Theorem instance=fol_apply_bounded(fol_all_eliminate(all,i),member,NULL);
 Theorem earlier=fol_all_intro(old_rows,logic_curry(instance));
 Theorem compare=interval_apply(logic_weaken(home,previous),earlier);
 Symbol s=finite_sum(n,f),t=finite_sum(n,h),a=ctx_let(n,f),b=ctx_let(n,h);
 Theorem self=logic_from_truth(home,proof_equation(eq_reflexive(n)));
 Theorem last=finite_sum_row_member(n,n,true,self);
 Theorem end=fol_apply_bounded(fol_all_eliminate(logic_and_right(logic_assume(home)),n),last,NULL);
 end=fol_align_conclusion(end,term(le,a,b));
 compare=fol_align_conclusion(compare,term(le,s,t));
 Theorem sum=interval_apply(logic_from_truth(home,proof_equation(integer_le_add(state,s,t,a,b))),
  bool_implications_conjoin(compare,end));
 Theorem step_l=finite_sum_next(n,f,logic_weaken(home,number));
 Theorem step_r=finite_sum_next(n,h,logic_weaken(home,number));
 Theorem endpoints=binary_congruence(le,step_l,step_r);
 sum=fol_eq_rewrite_bounded(sum,logic_eq_symmetry(endpoints),NULL);
 return logic_curry(sum);
}
static Theorem finite_sum_monotone(void){
 Symbol z=boolean.False,b=context.Bvar0,le=require_integer_le(state),f=un(boolean.P0,Y),h=un(boolean.P1,Y);
 Symbol initial=finite_sum_rows(z,f,h,true);
 Theorem a=finite_sum_zero(f),c=finite_sum_zero(h);
 Theorem reflexive=interval_law(initial,"int-less-irreflexive",z,Y);
 reflexive=fol_rewrite_reverse(reflexive,opened(le,z,z));
 reflexive=fol_rewrite_reverse(reflexive,proof_congruence(le,a,c));
 Theorem base=logic_close(logic_curry(logic_weaken(and(boolean.True,initial),reflexive)));
 Symbol body=term(boolean.Impl,finite_sum_rows(b,sum_function_lift(f),sum_function_lift(h),true),
  term(le,finite_sum(b,sum_function_lift(f)),finite_sum(b,sum_function_lift(h))));
 Theorem result=finite_sum_from_induction(body,base,finite_sum_monotone_step,X);
 Symbol normalized=finite_sum_rows(un(to_nat,X),f,h,true),guard=and(un(nat,X),normalized);
 Theorem given=logic_assume(guard),number=logic_and_left(given);
 Theorem fixed=interval_apply(interval_law(guard,"to-nat-identity",X,Y),number);
 Symbol clause=finite_sum_rows(b,sum_function_lift(f),sum_function_lift(h),true);
 Theorem endpoints=fol_object_congruence(fixed,clause);
 Theorem rows=fol_eq_rewrite_bounded(logic_and_right(given),endpoints,NULL);
 return interval_apply(logic_weaken(guard,result),rows);
}
#include "finite-sum-matrix.inc"
#include "finite-sum-delta.inc"
#include "finite-sum-reindex.inc"
#include "finite-sum-groups.inc"
#include "finite-sum-transfers.inc"
/* Both definitions use the same normalized count and additive seed. */
static Theorem finite_sum_constant(void){
 Symbol rec=require_natural_recursion(state),add=require_integer_add(state),repeat=require_integer_nat_mul(state);
 ArithmeticFolds scopes;arithmetic_folds_begin(&scopes,repeat);
 (void)fol_prove_unary(to_int);
 Symbol body=ctx_lift(un(to_int,Y));
 Theorem sum=opened(require_integer_finite_sum(state),X,body),mul=opened(repeat,Y,X);
 ThmBody left=app(get_thm(sum)->f,rec),right=app(get_thm(mul)->f,rec),next=app(left.y,add);
 ThmBody call=app(next.y,context.Let);
 Theorem item=fol_value(call.x,call.y);
 ThmBody other=app(right.y,add);
 item=proof_trans(item,fol_equal(get_thm(item)->f,other.y));
 Theorem update=proof_congruence(add,fol_equal(next.x,other.x),item);
 Theorem folds=proof_congruence(rec,fol_equal(left.x,right.x),update);
 Theorem result=eq_introduce(proof_trans(proof_trans(sum,folds),proof_symm(mul)));
 arithmetic_folds_end(&scopes);
 return result;
}

static Theorem integer_finite_sum_proof(const char *name){
 if(!strcmp(name,"integer-finite-sum-constant"))return finite_sum_constant();
 prepare_set_theory("nat-zero");prepare_set_theory("nat-successor");prepare_set_theory("nat-recursion-zero");
 prepare_set_theory("nat-recursion-successor");prepare_arithmetic("to-nat-identity");
 prepare_arithmetic("int-add-closed");prepare_arithmetic("int-add-zero-left");prepare_arithmetic("int-zero");
 bool scale=!strcmp(name,"integer-finite-sum-scale"),mono=!strcmp(name,"integer-finite-sum-monotone"),
  congruence=!strcmp(name,"integer-finite-sum-congruence");
 if(scale){prepare_arithmetic("int-mul-add-left");prepare_arithmetic("int-mul-zero-left");}
 bool interchange=!strcmp(name,"integer-finite-sum-interchange");
 if(interchange){
  prepare_arithmetic("integer-finite-sum-add");prepare_arithmetic("integer-finite-sum-congruence");
  prepare_arithmetic("integer-finite-sum-constant-zero");
 }
 bool delta=!strcmp(name,"integer-finite-sum-delta");
 bool reindex=!strcmp(name,"integer-finite-sum-reindex"),inject=!strcmp(name,"integer-finite-sum-injection"),
  groups=!strcmp(name,"integer-finite-sum-groups"),transfers=!strcmp(name,"integer-finite-sum-transfers");
 if(reindex||inject||groups){
  prepare_arithmetic("integer-finite-sum-congruence");
  prepare_arithmetic("integer-finite-sum-interchange");
  prepare_arithmetic("integer-finite-sum-delta");
 }
 if(inject)prepare_arithmetic("integer-finite-sum-constant-zero");
 if(transfers){
  prepare_arithmetic("integer-finite-sum-reindex");
  prepare_arithmetic("integer-finite-sum-closed");
  prepare_arithmetic("to-int-identity");
 }
 if(delta){
  prepare_set_theory("successor-membership");prepare_set_theory("membership-irreflexive");
  prepare_arithmetic("integer-finite-sum-congruence");prepare_arithmetic("integer-finite-sum-constant-zero");
  prepare_arithmetic("int-add-zero-right");prepare_arithmetic("to-int-idempotent");
 }
 if(congruence)prepare_arithmetic("nat-recursion-congruence");
 if(mono){prepare_set_theory("successor-membership");prepare_arithmetic("int-less-irreflexive");}
 Symbol rec=require_natural_recursion(state),sum=require_integer_finite_sum(state);
 FolOperator ops[]={{nat,0,1},{integer,0,1},{to_nat,0,1},{to_int,0,1},{require_successor(state),0,1},
  {require_integer_add(state),0,2},{require_integer_le(state),0,2},{require_integer_mul(state),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops+2];fol_operators_begin(scopes,sizeof ops/sizeof *ops,ops);
 fol_fold_function_data_begin(scopes+sizeof ops/sizeof *ops,rec);
 fol_fold_function_data_begin(scopes+sizeof ops/sizeof *ops+1,sum);
 Theorem result;
 if(!strcmp(name,"integer-finite-sum-zero"))result=eq_introduce(finite_sum_zero(Y));
 else if(!strcmp(name,"integer-finite-sum-step"))result=finite_sum_next(X,Y,logic_assume(un(nat,X)));
 else if(congruence)result=finite_sum_congruent();
 else if(mono)result=finite_sum_monotone();
 else if(interchange)result=finite_matrix_interchange();
 else if(delta)result=finite_sum_single_position();
 else if(reindex||inject)result=finite_sum_reindex(name,inject);
 else if(groups)result=finite_sum_groups();
 else if(transfers){
  FolOperator operators[]={{require_integer_sub(state),0,2},{require_integer_neg(state),0,1}};
  FolFold local[sizeof operators/sizeof *operators];
  fol_operators_begin(local,sizeof local/sizeof *local,operators);
  result=finite_sum_transfers();
  fol_operators_end(local,sizeof local/sizeof *local);
 }
 else result=finite_sum_linear(name);
 fol_operators_end(scopes,sizeof ops/sizeof *ops+2);return result;
}
