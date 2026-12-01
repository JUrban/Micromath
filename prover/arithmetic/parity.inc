static void parity_folds_begin(FolFold folds[6]) {
  Symbol ops[]={nat,to_nat,require_successor(state),require_natural_successor(state),require_natural_recursion(state),require_natural_parity(state)};
  for(unsigned i=0;i<6;++i)fol_fold_binder_begin(folds+i,ops[i],i==4?2:0);
}
static void parity_folds_end(FolFold folds[6]) {for(int i=5;i>=0;--i)fol_fold_end(folds+i);}
/* Small exact interfaces for crossing parity; no order or ring preparation. */
static Theorem parity_normalize(void) {
  prepare_arithmetic("to-nat-idempotent");Symbol op=require_natural_parity(state);
  FolFold folds[6];parity_folds_begin(folds);
  Theorem left=opened(op,un(to_nat,X),un(to_nat,X)),right=opened(op,X,X),id=exact_arithmetic("to-nat-idempotent",X,X);
  left=proof_trans(left,simplify(get_thm(left)->f,1,&id));
  Theorem result=eq_introduce(proof_trans(left,proof_symm(right)));parity_folds_end(folds);return result;
}
static Theorem parity_zero(void) {
  prepare_set_theory("nat-recursion-zero");Symbol op=require_natural_parity(state),round=conditional.RoundBool,rec=require_natural_recursion(state);
  Theorem zero=normal_zero(to_nat);FolFold folds[6];parity_folds_begin(folds);
  Theorem def=opened(op,boolean.False,boolean.False);def=proof_trans(def,simplify(get_thm(def)->f,1,&zero));
  Symbol value=app(get_thm(def)->f,round).x;ThmBody call=app(value,rec);
  Theorem rule=align(set_law("nat-recursion-zero",boolean.False,call.y),eq_value(value,boolean.False));
  rule=eq_eliminate(proof_as_application(rule,equality_axioms.Eq,value,boolean.False));
  Theorem result=proof_trans(def,proof_diagonal_congruence(round,rule));
  result=proof_trans(result,ite_round_definition(boolean.False));
  result=proof_trans(result,ite_false(boolean.True,boolean.False));
  result=eq_introduce(result);parity_folds_end(folds);return result;
}
static Theorem parity_rounded(void) {
  Symbol op=require_natural_parity(state),round=conditional.RoundBool;
  FolFold folds[6];parity_folds_begin(folds);Theorem def=opened(op,X,X);Symbol value=app(get_thm(def)->f,round).x;
  Theorem rounded=ite_round_definition(value),id=ite_round_idempotent(value);
  Theorem result=proof_diagonal_congruence(round,def);
  result=proof_trans(result,proof_diagonal_congruence(round,rounded));
  result=proof_trans(result,ite_round_definition(get_thm(rounded)->f));
  result=proof_trans(result,id);result=proof_trans(result,proof_symm(rounded));result=proof_trans(result,proof_symm(def));
  result=eq_introduce(result);parity_folds_end(folds);return result;
}
static Theorem parity_step(void) {
  prepare_set_theory("nat-successor");prepare_set_theory("nat-recursion-successor");prepare_arithmetic("to-nat-closed");
  Symbol op=require_natural_parity(state),rec=require_natural_recursion(state),next=require_natural_successor(state),round=conditional.RoundBool,n=un(to_nat,X),sn=un(require_successor(state),n),step=un(next,X);
  Theorem number=align(arith_law("to-nat-closed",X,X),un(nat,n));
  Theorem successor=set_law("nat-successor",n,Y);successor=proof_as_application(successor,boolean.Impl,un(nat,n),un(nat,sn));successor=bool_apply_implication(successor,number);
  Theorem fixed=bool_apply_implication(normalize_case(to_nat,nat,sn,true),successor);fixed=eq_eliminate(proof_as_application(proof_equation(fixed),equality_axioms.Eq,un(to_nat,sn),sn));
  Theorem stepDef=opened(next,X,X);fixed=proof_trans(proof_trans(proof_diagonal_congruence(to_nat,stepDef),fixed),proof_symm(stepDef));
  FolFold folds[6];parity_folds_begin(folds);
  Theorem def=opened(op,step,step);def=proof_trans(def,simplify(get_thm(def)->f,1,&fixed));
  ThmBody call=app(app(get_thm(def)->f,round).x,rec);Symbol old=term(rec,term(boolean.Pair,boolean.False,n),call.y);
  Theorem formula=normalized_recursion(boolean.False,X,call.y);
  formula=proof_trans(formula,fol_value(term(boolean.Pair,n,old),call.y));
  formula=proof_trans(formula,fol_equal(get_thm(formula)->f,neg(old)));
  Theorem result=proof_trans(def,proof_diagonal_congruence(round,formula)),hom=ite_round_not(old);
  result=proof_trans(result,ite_round_definition(neg(old)));result=proof_trans(result,hom);
  result=proof_trans(result,proof_diagonal_congruence(boolean.Not,proof_symm(ite_round_definition(old))));
  Theorem back=proof_diagonal_congruence(boolean.Not,opened(op,X,X));
  result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(back)->f));result=proof_trans(result,proof_symm(back));
  result=eq_introduce(result);parity_folds_end(folds);return result;
}
static Theorem parity_two_steps(void) {
  prepare_arithmetic("nat-parity-step");Symbol next=require_natural_successor(state),op=require_natural_parity(state);
  FolFold folds[6];parity_folds_begin(folds);
  Theorem result=exact_arithmetic("nat-parity-step",un(next,X),Y);
  Theorem second=proof_diagonal_congruence(boolean.Not,exact_arithmetic("nat-parity-step",X,Y));
  /* An earlier definition may retain natSucc(X,X), while template
   * substitution uses its body. Prove the local view equality explicitly. */
  if(get_thm(result)->f!=get_thm(second)->out)
    result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(second)->out));
  result=proof_trans(result,second);
  Theorem cancel=proof_symm(proof_equation(proof_instantiate(boolean.involution,un(op,X),Y)));
  if(get_thm(result)->f!=get_thm(cancel)->out)
    result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(cancel)->out));
  result=proof_trans(result,cancel);
  result=eq_introduce(result);parity_folds_end(folds);return result;
}

/* Convert the normalized successor formula once at a known natural value. */
static Theorem parity_successor_at(Symbol n,Theorem number) {
  Symbol op=require_natural_parity(state),next=require_natural_successor(state),guard=get_thm(number)->x;
  Theorem fixed=positive_fixed(number),normal=named_congruence(require_successor(state),fixed);
  normal=logic_eq_transitive(guarded_exact(guard,opened(next,n,n)),normal);
  Theorem step=logic_from_truth(guard,arith_law("nat-parity-step",n,n));
  return logic_eq_transitive(logic_eq_symmetry(fol_object_congruence(normal,un(op,context.Bvar0))),step);
}
static Theorem parity_add_step(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol op=require_natural_parity(state),add=require_integer_add(state),next=require_integer_successor(state),a=un(to_nat,X),xor=require_xor(state),guard=get_thm(number)->x;
  Theorem first=logic_from_truth(guard,align(arith_law("to-nat-closed",X,X),un(nat,a))),sum=natural_sum(first,number);
  Theorem change=argument_second(add,logic_eq_symmetry(natural_unary_branch(next,number)),a);
  change=logic_eq_transitive(change,guarded_exact(guard,addition_translation("int-add-succ-right",a,n)));
  change=logic_eq_transitive(change,natural_unary_branch(next,sum));
  Theorem left=logic_eq_transitive(fol_object_congruence(change,un(op,context.Bvar0)),parity_successor_at(term(add,a,n),sum));
  left=logic_eq_transitive(left,logic_eq_congruence(boolean.Not,hypothesis,hypothesis));
  Symbol atoms[]={un(op,X),un(op,n)};
  Theorem right=fol_object_congruence(parity_successor_at(n,number),term(xor,ctx_lift(atoms[0]),context.Bvar0));
  right=logic_eq_transitive(right,guarded_exact(guard,boolean_equation(term(xor,atoms[0],neg(atoms[1])),neg(term(xor,atoms[0],atoms[1])),2,atoms)));
  return logic_eq_transitive(left,logic_eq_symmetry(right));
}
static Theorem parity_add(void) {
  const char *deps[]={"nat-parity-zero","nat-parity-normalize","nat-parity-step","int-add-zero-right","int-add-succ-right","int-succ-natural","to-nat-closed"};for(unsigned k=0;k<7;++k)prepare_arithmetic(deps[k]);
  Symbol op=require_natural_parity(state),add=require_integer_add(state),xor=require_xor(state),a=un(to_nat,X),b=context.Bvar0;
  FolFold folds[6],xorFold;parity_folds_begin(folds);fol_fold_begin(&xorFold,xor);
  Theorem zero=proof_trans(exact_arithmetic("int-add-zero-right",a,a),known_integer_normalized(a));
  Theorem left=proof_trans(proof_diagonal_congruence(op,zero),exact_arithmetic("nat-parity-normalize",X,X));
  Theorem right=proof_congruence(xor,proof_refl(un(op,X)),exact_arithmetic("nat-parity-zero",X,X));Symbol atom=un(op,X);right=proof_trans(right,boolean_equation(get_thm(right)->f,atom,1,&atom));
  Theorem base=eq_introduce(proof_trans(left,proof_symm(right)));
  Symbol predicate=eq_value(un(op,term(add,ctx_lift(a),b)),term(xor,ctx_lift(un(op,X)),un(op,b)));
  Theorem result=normalized_induction(predicate,base,parity_add_step,add,Y);
  Theorem normalize=exact_arithmetic("nat-parity-normalize",Y,Y);
  result=proof_trans(result,proof_congruence(equality_axioms.Eq,proof_refl(un(op,term(add,a,un(to_nat,Y)))),proof_congruence(xor,proof_refl(un(op,X)),normalize)));
  fol_fold_end(&xorFold);parity_folds_end(folds);return result;
}
