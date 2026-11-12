/* Finite translated intervals and cancellation, with no division operator. */
static Theorem add_cancel_value(Symbol m,Symbol x) {
  Symbol add=require_integer_add(state),minus=un(require_integer_neg(state),m);
  Theorem t=proof_symm(exact_arithmetic("int-add-assoc",term(boolean.Pair,minus,m),x));
  t=proof_trans(t,proof_congruence(add,exact_arithmetic("int-add-neg-left",m,m),proof_refl(x)));
  return proof_trans(t,exact_arithmetic("int-add-zero-left",x,x));
}
static Theorem addition_cancel_left(void) {
  prepare_arithmetic("int-add-assoc");prepare_arithmetic("int-add-neg-left");prepare_arithmetic("int-add-zero-left");
  Symbol add=require_integer_add(state),minus=require_integer_neg(state),x=un(boolean.P0,X),y=un(boolean.P1,X);
  proof_recipes_add_constructor(add);proof_recipes_add_constructor(minus);proof_recipes_add_constructor(to_int);
  Symbol guard=eq_value(term(add,Y,x),term(add,Y,y));
  Theorem t=argument_second(add,logic_assume(guard),un(minus,Y));
  return logic_rewrite(t,proof_congruence(equality_axioms.Eq,add_cancel_value(Y,x),add_cancel_value(Y,y)));
}
static Symbol interval_shift(Symbol m,Symbol n) {
  return set_image(n,term(require_integer_add(state),ctx_lift(m),context.Bvar0));
}
static Symbol interval_property(Symbol m,Symbol n) {
  Symbol sum=term(require_integer_add(state),m,n),shift=interval_shift(m,n);
  return and(un(nat,sum),and(eq_value(set_union2(m,shift),sum),set_disjoint(m,shift)));
}
static Theorem interval_match(Theorem t,Symbol goal) {return logic_rewrite(t,fol_equal(get_thm(t)->y,goal));}
static Theorem interval_law(Symbol guard,const char *name,Symbol a,Symbol b) {
  return logic_from_truth(guard,proof_template_instantiate(arith_law(name,X,Y),a,b));
}
static Theorem interval_apply(Theorem law,Theorem premise) {
  ThmBody h=app(get_thm(law)->y,boolean.Impl);return logic_apply(law,interval_match(premise,h.x));
}
static Theorem interval_step(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol m=X,add=require_integer_add(state),successor=require_successor(state);
  Symbol nm=un(nat,m),guard=and(get_thm(number)->x,nm),sum=term(add,m,n),sn=un(successor,n),ss=un(successor,sum);
  Symbol shift=interval_shift(m,n),shift_next=interval_shift(m,sn),insert=set_union2(shift,set_singleton(sum));
  Theorem ih=interval_apply(logic_weaken(guard,hypothesis),logic_extract(guard,nm));
  ih=interval_match(ih,interval_property(m,n));
  Theorem sum_nat=logic_and_left(ih),union_eq=logic_and_left(logic_and_right(ih)),disjoint=logic_and_right(logic_and_right(ih));
  Theorem ns=interval_apply(interval_law(guard,"int-succ-natural",n,n),logic_weaken(guard,number));
  Theorem recur=interval_law(guard,"int-add-succ-right",m,n);
  Theorem ss_eq=interval_apply(interval_law(guard,"int-succ-natural",sum,sum),sum_nat);
  Symbol next=require_integer_successor(state);
  ns=interval_match(ns,eq_value(un(next,n),sn));
  recur=interval_match(recur,eq_value(term(add,m,un(next,n)),un(next,sum)));
  ss_eq=interval_match(ss_eq,eq_value(un(next,sum),ss));
  Theorem sum_step=logic_eq_transitive(logic_eq_transitive(argument_second(add,logic_eq_symmetry(ns),m),recur),ss_eq);
  sum_step=interval_match(sum_step,eq_value(term(add,m,sn),ss));
  Theorem nat_next=logic_from_truth(guard,proof_equation(set_law("nat-successor",sum,sum)));
  nat_next=interval_apply(nat_next,sum_nat);
  Theorem natural=logic_eq_rewrite(nat_next,interval_match(fol_object_congruence(logic_eq_symmetry(sum_step),un(nat,context.Bvar0)),eq_value(un(nat,ss),un(nat,term(add,m,sn)))));
  Symbol body=term(add,ctx_lift(m),context.Bvar0);
  Theorem shift_eq=proof_congruence(sets.Image,opened(successor,n,n),proof_refl(body));
  shift_eq=proof_trans(shift_eq,set_image_insert(n,body,n));
  Theorem evaluated_shift=proof_congruence(sets.Union2,proof_refl(shift),proof_diagonal_congruence(sets.Singleton,fol_value(n,body)));
  shift_eq=proof_trans(proof_trans(shift_eq,fol_equal(get_thm(shift_eq)->f,get_thm(evaluated_shift)->out)),evaluated_shift);
  Theorem un_eq=proof_trans(proof_congruence(sets.Union2,proof_refl(m),shift_eq),set_union_insert(m,shift,sum));
  Theorem changed=fol_object_congruence(union_eq,set_union2(context.Bvar0,ctx_lift(set_singleton(sum))));
  changed=interval_match(changed,eq_value(set_union2(set_union2(m,shift),set_singleton(sum)),set_union2(sum,set_singleton(sum))));
  changed=logic_eq_transitive(logic_from_truth(guard,proof_equation(eq_introduce(un_eq))),changed);
  changed=logic_rewrite(changed,proof_congruence(equality_axioms.Eq,proof_refl(set_union2(m,shift_next)),proof_symm(opened(successor,sum,sum))));
  changed=logic_eq_transitive(changed,logic_eq_symmetry(sum_step));
  Theorem ddef=set_disjoint_definition(m,insert);Symbol all=get_thm(ddef)->f,w=fol_witness(all,false),local=and(guard,set_in(w,m));
  Theorem absent=set_disjoint_member(m,shift,w,logic_weaken(local,disjoint),logic_extract(local,set_in(w,m)));
  Symbol bad=and(local,eq_value(w,sum));
  Theorem inside=logic_eq_rewrite(logic_extract(bad,set_in(w,m)),logic_eq_argument(sets.In,logic_extract(bad,eq_value(w,sum)),m,false));
  inside=logic_or_intro(inside,set_in(sum,shift),false);
  inside=logic_rewrite_reverse(inside,set_union2_membership(sum,m,shift));
  inside=logic_eq_rewrite(inside,logic_eq_argument(sets.In,logic_weaken(bad,union_eq),sum,true));
  Theorem impossible=logic_from_truth(bad,proof_equation(set_law("membership-irreflexive",sum,sum)));
  Symbol atom=eq_value(w,sum);
  Theorem not_equal=logic_rewrite(logic_curry(logic_contradiction(inside,impossible,boolean.False)),boolean_equation(term(boolean.Impl,atom,boolean.False),neg(atom),1,&atom));
  Symbol atoms[]={set_in(w,shift),atom};
  Theorem both=bool_implications_conjoin(absent,not_equal);
  both=logic_rewrite(both,boolean_equation(and(neg(atoms[0]),neg(atoms[1])),neg(term(boolean.Or,atoms[0],atoms[1])),2,atoms));
  both=logic_rewrite_reverse(both,proof_diagonal_congruence(boolean.Not,set_insert_membership(w,shift,sum)));
  Theorem dj=logic_rewrite_reverse(fol_all_intro(all,logic_curry(both)),ddef);
  dj=logic_rewrite_reverse(dj,proof_congruence(sets.Disjoint,proof_refl(m),shift_eq));
  return logic_curry(bool_implications_conjoin(natural,bool_implications_conjoin(changed,dj)));
}
static Theorem natural_add_interval(void) {
  const char *deps[]={"int-natural","to-int-identity","int-add-zero-right","int-add-succ-right","int-succ-natural"};
  for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)prepare_arithmetic(deps[i]);
  prepare_set_theory("nat-successor");prepare_set_theory("membership-irreflexive");prepare_set_theory("nat-weak-induction");
  Symbol ops[]={nat,integer,to_int,require_integer_add(state),require_integer_successor(state),require_successor(state)};
  for(size_t i=0;i<sizeof(ops)/sizeof(*ops);++i)proof_recipes_add_constructor(ops[i]);
  Symbol add=require_integer_add(state),nm=un(nat,X),zero=boolean.False,sum=term(add,X,zero),body=term(add,ctx_lift(X),context.Bvar0);
  ArithmeticFolds scopes;arithmetic_folds_begin(&scopes,add);FolFold dj_fold;fol_fold_begin(&dj_fold,sets.Disjoint);
  Theorem integer_fact=interval_apply(interval_law(nm,"int-natural",X,X),logic_assume(nm));
  Theorem id=interval_apply(interval_law(nm,"to-int-identity",X,X),integer_fact);
  Theorem eq=logic_eq_transitive(interval_law(nm,"int-add-zero-right",X,X),id);
  Theorem natural=logic_eq_rewrite(logic_assume(nm),interval_match(fol_object_congruence(logic_eq_symmetry(eq),un(nat,context.Bvar0)),eq_value(un(nat,X),un(nat,sum))));
  Theorem shift_eq=set_image_empty(body),union_eq=proof_trans(proof_congruence(sets.Union2,proof_refl(X),shift_eq),set_union_empty_right(X));
  Theorem same=logic_eq_transitive(logic_from_truth(nm,proof_equation(eq_introduce(union_eq))),logic_eq_symmetry(eq));
  Theorem def=set_disjoint_definition(X,zero);Symbol all=get_thm(def)->f,w=fol_witness(all,false),local=and(nm,set_in(w,X));
  Theorem absent=logic_from_truth(local,boolean_tautology(neg(boolean.False),0,NULL));
  absent=logic_rewrite_reverse(absent,proof_diagonal_congruence(boolean.Not,set_empty(w)));
  Theorem disjoint=logic_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),def);
  disjoint=logic_rewrite_reverse(disjoint,proof_congruence(sets.Disjoint,proof_refl(X),shift_eq));
  Theorem base=proof_equation(bool_implications_conjoin(natural,bool_implications_conjoin(same,disjoint)));
  Symbol predicate=term(boolean.Impl,un(nat,ctx_lift(X)),interval_property(ctx_lift(X),context.Bvar0));
  Theorem quantified=natural_induction(predicate,base,interval_step,add);
  Symbol guard=and(un(nat,X),un(nat,Y));
  Theorem at=fol_all_eliminate(logic_from_truth(guard,quantified),Y);
  at=interval_apply(at,logic_extract(guard,un(nat,Y)));at=interval_apply(at,logic_extract(guard,un(nat,X)));
  fol_fold_end(&dj_fold);arithmetic_folds_end(&scopes);return at;
}

