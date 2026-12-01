/* Splitting a recurrence is independent of its accumulator and step algebra.
 * Both list-summary consumers use this law; no concrete list is traversed. */
/* Align only adjacent equation endpoints while named recursors stay folded. */
static Theorem split_chain(Theorem a,Theorem b) {
  ThmBody x=app(get_thm(a)->y,equality_axioms.Eq),y=app(get_thm(b)->y,equality_axioms.Eq);
  if(x.y!=y.x)a=interval_match(a,eq_value(x.x,y.x));
  return logic_eq_transitive(a,b);
}
static Symbol split_run(Symbol seed,Symbol n,Symbol body) {
  return term(require_natural_recursion(state),term(boolean.Pair,seed,n),body);
}
static Symbol split_body(Symbol m,Symbol body) {
  Symbol k=context.Bvar0,add=require_integer_add(state);
  Symbol input=term(boolean.Pair,term(add,ctx_lift(m),un(boolean.P0,k)),un(boolean.P1,k));
  return ctx_let(input,ctx_comp(body,ctx_keep(context.Tail)));
}
static Theorem split_normal(Symbol n,Theorem number) {
  return interval_apply(interval_law(get_thm(number)->x,"to-nat-identity",n,Y),number);
}
/* R(seed,succ(n),F)=let((n,R(seed,n,F)),F), under natural(n). */
static Theorem split_step_at(Symbol seed,Symbol n,Symbol body,Theorem number) {
  Symbol g=get_thm(number)->x,rec=require_natural_recursion(state),su=require_natural_successor(state);
  Theorem normal=split_normal(n,number);
  Theorem successor=split_chain(guarded_exact(g,opened(su,n,n)),
    fol_object_congruence(normal,un(require_successor(state),context.Bvar0)));
  Symbol input=term(boolean.Pair,ctx_lift(seed),context.Bvar0);
  Symbol call=term(rec,input,ctx_comp(body,ctx_keep(context.Tail)));
  Theorem t=fol_object_congruence(logic_eq_symmetry(successor),call);
  t=split_chain(t,guarded_exact(g,normalized_recursion(seed,n,body)));
  Symbol k=context.Bvar0,free=ctx_comp(body,ctx_keep(context.Tail));
  Symbol next=ctx_let(term(boolean.Pair,k,term(rec,term(boolean.Pair,ctx_lift(seed),k),free)),free);
  return split_chain(t,fol_object_congruence(normal,next));
}
static Theorem split_sum_step(Symbol m,Symbol n,Theorem nm,Theorem nn) {
  Symbol add=require_integer_add(state),g=get_thm(nn)->x,sum=term(add,m,n);
  Theorem total=natural_sum(nm,nn);
  Theorem ns=interval_apply(interval_law(g,"int-succ-natural",n,Y),nn);
  Theorem t=argument_second(add,logic_eq_symmetry(ns),m);
  t=split_chain(t,guarded_exact(g,addition_translation("int-add-succ-right",m,n)));
  return split_chain(t,interval_apply(interval_law(g,"int-succ-natural",sum,Y),total));
}
static Theorem split_induction_step(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol seed=boolean.P0,m=un(to_nat,un(boolean.P0,boolean.P1)),body=Y,
    add=require_integer_add(state),g=get_thm(number)->x,shift=split_body(m,body),sum=term(add,m,n),
    initial=split_run(seed,m,body),previous=split_run(initial,n,shift),rec=require_natural_recursion(state);
  Theorem nm=logic_from_truth(g,arith_law("to-nat-closed",un(boolean.P0,boolean.P1),Y));
  Theorem total=natural_sum(nm,number);
  Symbol free=ctx_comp(body,ctx_keep(context.Tail));
  Theorem t=fol_object_congruence(split_sum_step(m,n,nm,number),term(rec,term(boolean.Pair,ctx_lift(seed),context.Bvar0),free));
  t=split_chain(t,split_step_at(seed,sum,body,total));
  Symbol next=ctx_let(term(boolean.Pair,ctx_lift(sum),context.Bvar0),free);
  t=split_chain(t,fol_object_congruence(hypothesis,next));
  Theorem end=split_step_at(initial,n,shift,number);
  Theorem evaluated=fol_value(term(boolean.Pair,n,previous),shift);
  end=split_chain(end,guarded_exact(g,evaluated));
  return split_chain(t,logic_eq_symmetry(end));
}
static Theorem recursion_split(void) {
  const char *deps[]={"to-nat-closed","to-nat-identity","int-natural","to-int-identity",
    "int-add-zero-right","int-add-succ-right","int-succ-natural"};
  for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)prepare_arithmetic(deps[i]);
  prepare_set_theory("nat-recursion-zero");prepare_set_theory("nat-recursion-successor");prepare_set_theory("nat-weak-induction");
  Symbol rec=require_natural_recursion(state),add=require_integer_add(state),seed=boolean.P0,
    m=un(to_nat,un(boolean.P0,boolean.P1)),n=un(to_nat,un(boolean.P1,boolean.P1)),shift=split_body(m,Y),initial=split_run(seed,m,Y);
  Symbol preparation=and(un(nat,X),un(nat,Y));
  (void)natural_sum(logic_extract(preparation,un(nat,X)),logic_extract(preparation,un(nat,Y)));
  ArithmeticFolds folds;arithmetic_folds_begin(&folds,add);
  Theorem nm=logic_from_truth(boolean.True,arith_law("to-nat-closed",un(boolean.P0,boolean.P1),Y));
  Theorem ni=interval_apply(interval_law(boolean.True,"int-natural",m,Y),nm);
  Theorem id=interval_apply(interval_law(boolean.True,"to-int-identity",m,Y),ni);
  Theorem zero=split_chain(interval_law(boolean.True,"int-add-zero-right",m,Y),id);
  zero=fol_object_congruence(zero,term(rec,term(boolean.Pair,ctx_lift(seed),context.Bvar0),ctx_comp(Y,ctx_keep(context.Tail))));
  zero=interval_match(zero,eq_value(split_run(seed,term(add,m,boolean.False),Y),initial));
  Theorem rz=set_law("nat-recursion-zero",initial,shift);
  ThmBody e=app(get_thm(rz)->f,equality_axioms.Eq);
  rz=eq_eliminate(proof_as_application(rz,equality_axioms.Eq,e.x,e.y));
  zero=split_chain(zero,guarded_exact(boolean.True,proof_symm(rz)));
  Symbol k=context.Bvar0,predicate=eq_value(
    split_run(ctx_lift(seed),term(add,ctx_lift(m),k),ctx_comp(Y,ctx_keep(context.Tail))),
    split_run(ctx_lift(initial),k,ctx_comp(shift,ctx_keep(context.Tail))));
  Theorem all=natural_induction(predicate,logic_close(zero),split_induction_step,add);
  Theorem result=fol_all_eliminate(logic_from_truth(boolean.True,all),n);
  result=interval_apply(result,logic_from_truth(boolean.True,arith_law("to-nat-closed",un(boolean.P1,boolean.P1),Y)));
  arithmetic_folds_end(&folds);return logic_close(result);
}

/* Head-first form of recursion. Unlike an arbitrary split, this needs no
 * arithmetic normalization: the shifted index is simply ordSucc(index). */
static Symbol head_body(Symbol body) {
  Symbol b=context.Bvar0,input=term(boolean.Pair,un(require_successor(state),un(boolean.P0,b)),un(boolean.P1,b));
  return ctx_let(input,ctx_comp(body,ctx_keep(context.Tail)));
}
static Symbol head_statement(Symbol seed,Symbol n,Symbol body) {
  Symbol first=ctx_let(term(boolean.Pair,boolean.False,seed),body);
  return eq_value(split_run(seed,un(require_successor(state),n),body),split_run(first,n,head_body(body)));
}
static Theorem head_last_step(Symbol seed,Symbol n,Symbol body,Theorem number) {
  Symbol g=get_thm(number)->x;
  Theorem law=set_law("nat-recursion-successor",term(boolean.Pair,seed,n),body);
  Theorem fold=proof_symm(opened(require_natural_recursion(state),term(boolean.Pair,seed,n),body));
  law=proof_trans(law,simplify(get_thm(law)->f,1,&fold));
  Theorem t=interval_apply(logic_from_truth(g,law),number);
  return split_chain(t,guarded_exact(g,fol_value(term(boolean.Pair,n,split_run(seed,n,body)),body)));
}
static Theorem head_induction_step(Symbol n,Theorem number,Theorem previous) {
  Symbol seed=boolean.P0,g=get_thm(number)->x,sn=un(require_successor(state),n),
    first=ctx_let(term(boolean.Pair,boolean.False,seed),Y),shift=head_body(Y);
  previous=interval_match(previous,head_statement(seed,n,Y));
  Theorem next=interval_apply(logic_from_truth(g,set_law("nat-successor",n,Y)),number);
  Theorem left=head_last_step(seed,sn,Y,next);
  Symbol body=ctx_let(term(boolean.Pair,ctx_lift(sn),context.Bvar0),ctx_comp(Y,ctx_keep(context.Tail)));
  left=split_chain(left,fol_object_congruence(previous,body));
  Theorem right=head_last_step(first,n,shift,number);
  return split_chain(left,logic_eq_symmetry(right));
}
static Theorem recursion_head(void) {
  prepare_arithmetic("to-nat-closed");prepare_set_theory("nat-zero");prepare_set_theory("nat-successor");
  prepare_set_theory("nat-recursion-zero");prepare_set_theory("nat-recursion-successor");prepare_set_theory("nat-weak-induction");
  Symbol seed=boolean.P0,z=boolean.False,first=ctx_let(term(boolean.Pair,z,seed),Y),shift=head_body(Y),rec=require_natural_recursion(state);
  ArithmeticFolds folds;arithmetic_folds_begin(&folds,rec);
  Theorem zero=head_last_step(seed,z,Y,logic_from_truth(boolean.True,set_law("nat-zero",X,Y)));
  Theorem start=set_law("nat-recursion-zero",seed,Y);ThmBody a=app(get_thm(start)->f,equality_axioms.Eq);
  start=eq_eliminate(proof_as_application(start,equality_axioms.Eq,a.x,a.y));
  Theorem replace=proof_congruence(context.Let,proof_congruence(boolean.Pair,proof_refl(z),start),proof_refl(Y));
  zero=split_chain(zero,guarded_exact(boolean.True,replace));
  Theorem end=set_law("nat-recursion-zero",first,shift);ThmBody b=app(get_thm(end)->f,equality_axioms.Eq);
  end=eq_eliminate(proof_as_application(end,equality_axioms.Eq,b.x,b.y));
  zero=split_chain(zero,guarded_exact(boolean.True,proof_symm(end)));
  Symbol lifted=ctx_comp(Y,ctx_keep(context.Tail)),predicate=head_statement(ctx_lift(seed),context.Bvar0,lifted);
  Theorem all=natural_induction(predicate,logic_close(zero),head_induction_step,rec);
  Symbol n=un(to_nat,boolean.P1);
  Theorem result=fol_all_eliminate(logic_from_truth(boolean.True,all),n);
  result=interval_apply(result,logic_from_truth(boolean.True,arith_law("to-nat-closed",boolean.P1,Y)));
  arithmetic_folds_end(&folds);return logic_close(result);
}

/* A bounded step contract. Pair reconstruction is intentional: recursors
 * pass (index,value), and no pair-eta assertion is made for arbitrary data. */
static Symbol recurrence_rows(Symbol n,Symbol f,Symbol g) {
  Symbol b=context.Bvar0,arg=term(boolean.Pair,un(boolean.P0,b),un(boolean.P1,b)),
    shift=ctx_keep(context.Tail);
  return quant_all_implies(set_in(un(boolean.P0,b),ctx_lift(n)),
    eq_value(ctx_let(arg,ctx_comp(f,shift)),ctx_let(arg,ctx_comp(g,shift))));
}
static Theorem recurrence_member_successor(Symbol n,Symbol w,Theorem member,bool self) {
  Symbol guard=get_thm(member)->x;
  Theorem law=proof_congruence(sets.In,proof_refl(w),opened(require_successor(state),n,n));
  law=proof_trans(law,set_insert_membership(w,n,n));
  Theorem yes=self?logic_or_intro(member,set_in(w,n),true):logic_or_intro(member,eq_value(w,n),false);
  return logic_rewrite_reverse(logic_weaken(guard,yes),law);
}
static Theorem recurrence_rows_at(Theorem rows,Symbol index,Symbol value,Theorem bound) {
  Theorem at=fol_all_eliminate(rows,term(boolean.Pair,index,value));
  return interval_apply(at,bound);
}
static Theorem recurrence_congruence_step(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol f=un(boolean.P0,Y),g=un(boolean.P1,Y),seed=boolean.P0,
    sn=un(require_successor(state),n),rows=recurrence_rows(sn,f,g),
    guard=and(get_thm(number)->x,rows),lower=recurrence_rows(n,f,g);
  number=logic_weaken(guard,number);hypothesis=logic_weaken(guard,hypothesis);
  /* Restrict the supplied row agreement from succ(n) to n. */
  Symbol w=fol_witness(lower,false),k=un(boolean.P0,w),v=un(boolean.P1,w),
    local=and(guard,set_in(k,n));
  Theorem member=recurrence_member_successor(n,k,logic_extract(local,set_in(k,n)),false);
  Theorem same=recurrence_rows_at(logic_extract(local,rows),k,v,member);
  Theorem restricted=fol_all_intro(lower,logic_curry(same));
  Theorem previous=interval_apply(hypothesis,restricted);
  Symbol a=split_run(seed,n,f),b=split_run(seed,n,g);
  previous=interval_match(previous,eq_value(a,b));
  Theorem self=logic_from_truth(guard,proof_equation(eq_reflexive(n)));
  member=recurrence_member_successor(n,n,self,true);
  Theorem row=recurrence_rows_at(logic_extract(guard,rows),n,a,member);
  Theorem changed=fol_object_congruence(previous,
    ctx_let(term(boolean.Pair,ctx_lift(n),context.Bvar0),ctx_comp(g,ctx_keep(context.Tail))));
  Theorem result=split_chain(split_step_at(seed,n,f,number),row);
  result=split_chain(result,changed);
  result=split_chain(result,logic_eq_symmetry(split_step_at(seed,n,g,number)));
  return logic_curry(result);
}
static Theorem recursion_congruence(void) {
  prepare_arithmetic("to-nat-closed");prepare_arithmetic("to-nat-identity");
  prepare_set_theory("nat-recursion-zero");prepare_set_theory("nat-recursion-successor");prepare_set_theory("nat-weak-induction");
  Symbol rec=require_natural_recursion(state),seed=boolean.P0,f=un(boolean.P0,Y),g=un(boolean.P1,Y),
    n=un(to_nat,boolean.P1),rows=recurrence_rows(boolean.False,f,g);
  ArithmeticFolds folds;arithmetic_folds_begin(&folds,rec);
  Theorem a=set_law("nat-recursion-zero",seed,f),b=set_law("nat-recursion-zero",seed,g);
  ThmBody ea=app(get_thm(a)->f,equality_axioms.Eq),eb=app(get_thm(b)->f,equality_axioms.Eq);
  a=eq_eliminate(proof_as_application(a,equality_axioms.Eq,ea.x,ea.y));
  b=eq_eliminate(proof_as_application(b,equality_axioms.Eq,eb.x,eb.y));
  Theorem zero=proof_trans(a,proof_symm(b));
  Symbol k=context.Bvar0,shift=ctx_keep(context.Tail),lf=ctx_comp(f,shift),lg=ctx_comp(g,shift),
    predicate=term(boolean.Impl,recurrence_rows(k,lf,lg),
      eq_value(split_run(ctx_lift(seed),k,lf),split_run(ctx_lift(seed),k,lg)));
  Theorem all=natural_induction(predicate,proof_equation(guarded_exact(rows,zero)),recurrence_congruence_step,rec);
  Theorem at=fol_all_eliminate(logic_from_truth(boolean.True,all),n);
  at=interval_apply(at,logic_from_truth(boolean.True,arith_law("to-nat-closed",boolean.P1,Y)));
  arithmetic_folds_end(&folds);return logic_close(at);
}

/* No assumption on the seed. The step ignores both its index and accumulator. */
static Theorem constant_recursion_step(Symbol n,Theorem number,Theorem hypothesis) {
  (void)hypothesis;
  Symbol body=ctx_lift(X),g=get_thm(number)->x;
  Theorem step=split_step_at(X,n,body,number);
  Symbol previous=split_run(X,n,body);
  return split_chain(step,guarded_exact(g,fol_value(term(boolean.Pair,n,previous),body)));
}
static Theorem recursion_constant(void) {
  prepare_arithmetic("to-nat-closed");prepare_arithmetic("to-nat-identity");
  prepare_set_theory("nat-recursion-zero");prepare_set_theory("nat-recursion-successor");
  prepare_set_theory("nat-weak-induction");
  Symbol rec=require_natural_recursion(state),body=ctx_lift(X),n=un(to_nat,Y);
  ArithmeticFolds folds;arithmetic_folds_begin(&folds,rec);
  Theorem base=set_law("nat-recursion-zero",X,body);
  Symbol lifted=ctx_lift(X),predicate=eq_value(split_run(lifted,context.Bvar0,ctx_lift(lifted)),lifted);
  Theorem all=natural_induction(predicate,base,constant_recursion_step,rec);
  Theorem result=fol_all_eliminate(logic_from_truth(boolean.True,all),n);
  result=interval_apply(result,logic_from_truth(boolean.True,arith_law("to-nat-closed",Y,Y)));
  arithmetic_folds_end(&folds);return logic_close(result);
}
static Symbol fixed_recursion_rows(Symbol seed,Symbol body) {
  return quant_all(eq_value(ctx_let(term(boolean.Pair,context.Bvar0,ctx_lift(seed)),
    ctx_comp(body,ctx_keep(context.Tail))),ctx_lift(seed)));
}
static Theorem fixed_recursion_step(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol seed=boolean.P0,body=Y,rows=fixed_recursion_rows(seed,body),g=and(get_thm(number)->x,rows);
  number=logic_weaken(g,number);hypothesis=logic_weaken(g,hypothesis);
  Theorem previous=interval_apply(hypothesis,logic_extract(g,rows));
  Theorem t=split_step_at(seed,n,body,number);
  Symbol action=ctx_let(term(boolean.Pair,ctx_lift(n),context.Bvar0),ctx_comp(body,ctx_keep(context.Tail)));
  t=split_chain(t,fol_object_congruence(previous,action));
  t=split_chain(t,fol_all_eliminate(logic_extract(g,rows),n));
  return logic_curry(t);
}
static Theorem recursion_fixed_point(void) {
  prepare_arithmetic("to-nat-closed");prepare_arithmetic("to-nat-identity");
  prepare_set_theory("nat-recursion-zero");prepare_set_theory("nat-recursion-successor");
  prepare_set_theory("nat-weak-induction");
  Symbol rec=require_natural_recursion(state),seed=boolean.P0,rows=fixed_recursion_rows(seed,Y),
    n=un(to_nat,boolean.P1),ls=ctx_lift(seed),body=ctx_comp(Y,ctx_keep(context.Tail));
  ArithmeticFolds folds;arithmetic_folds_begin(&folds,rec);
  Theorem zero=set_law("nat-recursion-zero",seed,Y);
  Theorem base=proof_equation(logic_from_truth(rows,zero));
  Symbol predicate=term(boolean.Impl,ctx_lift(rows),eq_value(split_run(ls,context.Bvar0,body),ls));
  Theorem all=natural_induction(predicate,base,fixed_recursion_step,rec);
  Theorem result=fol_all_eliminate(logic_from_truth(boolean.True,all),n);
  result=interval_apply(result,logic_from_truth(boolean.True,arith_law("to-nat-closed",boolean.P1,Y)));
  arithmetic_folds_end(&folds);return logic_close(result);
}
