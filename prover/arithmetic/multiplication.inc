/* Multiplication follows natural iteration of integer addition. */
static Theorem multiplication_one(void) {
  Symbol op=require_integer_mul(state),iteration=require_integer_nat_mul(state);
  Symbol one=un(require_successor(state),boolean.False);
  Theorem number=successor_number(logic_from_truth(boolean.True,nat_zero()));
  number=logic_close(number);
  Theorem normalized=bool_apply_implication(normalize_case(to_int,integer,one,true),
    bool_apply_implication(int_natural_at(one),number));
  normalized=eq_eliminate(proof_as_application(normalized,equality_axioms.Eq,un(to_int,one),one));
  Theorem count=normal_zero(to_nat);
  Theorem step=exact_arithmetic("int-nat-mul-step",X,boolean.False);
  /* Fold the instantiated zero iterate before applying its base equation. */
  Theorem fold=proof_symm(opened(iteration,X,boolean.False));
  Theorem base=exact_arithmetic("int-nat-mul-zero",X,X),rules[]={count,fold,base};
  Theorem left=simplify(get_thm(step)->out,1,&count),right=simplify(get_thm(step)->f,3,rules);
  right=proof_trans(right,simplify(get_thm(right)->f,1,&base));
  step=proof_trans(proof_trans(proof_symm(left),step),right);
  step=proof_trans(step,exact_arithmetic("int-add-zero-left",X,X));
  Theorem definition=opened(op,X,one),shape[]={normalized,proof_symm(proof_equation(number))};
  definition=proof_trans(definition,simplify(get_thm(definition)->f,2,shape));
  definition=proof_trans(definition,normalized_argument(iteration,X,one,false));
  return eq_introduce(proof_trans(definition,step));
}

static Theorem natural_mul_step_derive(Symbol operator,Symbol a,Symbol n,Symbol unused) {
  (void)operator;(void)unused;
  Symbol op=require_integer_nat_mul(state),succ=require_successor(state);
  Theorem number=logic_assume(un(nat,n));
  Theorem normalized=bool_implication_transitive(number,normalize_case(to_nat,nat,n,true));
  Theorem mapped=argument_second(op,named_congruence(succ,normalized),a);
  Theorem formula=arith_law("int-nat-mul-step",a,n),fold=proof_symm(opened(op,a,n));
  formula=proof_trans(formula,simplify(get_thm(formula)->f,1,&fold));
  return logic_eq_transitive(logic_eq_symmetry(mapped),logic_from_truth(get_thm(number)->x,formula));
}
static Theorem natural_mul_step_at(Symbol a,Symbol n,Theorem number) {
  const ProofRecipe r={.library=true,.name="arithmetic natural multiplication successor index.v1",.arity=2,.parameter=require_integer_nat_mul(state),.derive_for=natural_mul_step_derive};
  Theorem law=proof_recipe_apply(&r,a,n,Y);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(number,law);
}
static Theorem normalized_induction(Symbol predicate,Theorem base,NaturalStep step,Symbol op,Symbol input) {
  Symbol n=un(to_nat,input);
  Theorem number=align(arith_law("to-nat-closed",input,input),un(nat,n));
  Theorem all=natural_induction(predicate,proof_equation(base),step,op);
  ArithmeticFolds folds; arithmetic_folds_begin(&folds,op);
  Theorem at=fol_all_eliminate(logic_from_truth(boolean.True,proof_equation(all)),n);
  at=logic_rewrite(at,remove_rounds(get_thm(at)->y));
  at=logic_close(at);
  ThmBody implication=app(get_thm(proof_equation(at))->f,boolean.Impl);
  at=bool_apply_implication(proof_as_application(at,boolean.Impl,implication.x,implication.y),number);
  arithmetic_folds_end(&folds);
  return proof_equation(at);
}

static Theorem natural_mul_negative_step(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol add=require_integer_add(state),minus=require_integer_neg(state),op=require_integer_nat_mul(state),guard=get_thm(number)->x;
  Theorem left=natural_mul_step_at(un(minus,X),n,number);
  left=logic_eq_transitive(left,argument_first(add,hypothesis,un(minus,X)));
  Theorem right=named_congruence(minus,natural_mul_step_at(X,n,number));
  right=logic_eq_transitive(right,guarded_exact(guard,negated_sum(term(op,X,n),X)));
  return logic_eq_transitive(left,logic_eq_symmetry(right));
}
static Theorem natural_mul_negative(void) {
  Symbol op=require_integer_nat_mul(state),minus=require_integer_neg(state),b=context.Bvar0;
  prepare_arithmetic("int-nat-mul-step");
  prepare_arithmetic("int-neg-add");
  Theorem left=exact_arithmetic("int-nat-mul-zero",un(minus,X),un(minus,X));
  Theorem right=exact_arithmetic("int-nat-mul-zero",X,X);
  right=proof_trans(proof_congruence(minus,right,right),exact_arithmetic("int-neg-zero",X,X));
  Theorem base=eq_introduce(proof_trans(left,proof_symm(right)));
  Symbol predicate=eq_value(term(op,ctx_lift(un(minus,X)),b),un(minus,term(op,ctx_lift(X),b)));
  Theorem result=normalized_induction(predicate,base,natural_mul_negative_step,op,Y);
  left=normalized_count(op,un(minus,X),Y);right=normalized_count(op,X,Y);
  return proof_trans(result,proof_congruence(equality_axioms.Eq,left,proof_congruence(minus,right,right)));
}
static Theorem natural_mul_sum_step(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol add=require_integer_add(state),op=require_integer_nat_mul(state),a=boolean.P0,b=boolean.P1,guard=get_thm(number)->x;
  Theorem left=natural_mul_step_at(term(add,a,b),n,number);
  left=logic_eq_transitive(left,argument_first(add,hypothesis,term(add,a,b)));
  left=logic_eq_transitive(left,guarded_exact(guard,sum_shuffle(term(op,a,n),term(op,b,n),a,b)));
  Theorem right=binary_congruence(add,natural_mul_step_at(a,n,number),natural_mul_step_at(b,n,number));
  return logic_eq_transitive(left,logic_eq_symmetry(right));
}
static Theorem natural_mul_sum(void) {
  Symbol add=require_integer_add(state),op=require_integer_nat_mul(state),a=boolean.P0,b=boolean.P1,z=context.Bvar0;
  prepare_arithmetic("int-nat-mul-step");
  prepare_arithmetic("int-add-comm");
  prepare_arithmetic("int-add-assoc");
  Theorem left=exact_arithmetic("int-nat-mul-zero",term(add,a,b),term(add,a,b));
  Theorem right=proof_congruence(add,exact_arithmetic("int-nat-mul-zero",a,a),exact_arithmetic("int-nat-mul-zero",b,b));
  right=proof_trans(right,exact_arithmetic("int-add-zero-right",boolean.False,boolean.False));
  right=proof_trans(right,normal_zero(to_int));
  Theorem base=eq_introduce(proof_trans(left,proof_symm(right)));
  Symbol predicate=eq_value(term(op,ctx_lift(term(add,a,b)),z),term(add,term(op,ctx_lift(a),z),term(op,ctx_lift(b),z)));
  Theorem result=normalized_induction(predicate,base,natural_mul_sum_step,op,Y);
  left=normalized_count(op,term(add,a,b),Y);
  right=proof_congruence(add,normalized_count(op,a,Y),normalized_count(op,b,Y));
  return proof_trans(result,proof_congruence(equality_axioms.Eq,left,right));
}

static Theorem canonical_multiplication(Symbol a,Symbol b) {
  Symbol op=require_integer_mul(state),iteration=require_integer_nat_mul(state);
  Theorem rules[]={normalized_argument(iteration,a,un(to_int,b),false),normalized_unary(require_integer_abs(state),b),
    normalized_argument(iteration,a,un(require_integer_abs(state),b),false)};
  Theorem result=opened(op,a,b);
  return proof_trans(result,simplify(get_thm(result)->f,3,rules));
}
static Theorem natural_mul_negation_at(Symbol a,Symbol b) {
  Symbol op=require_integer_nat_mul(state);
  Theorem result=exact_arithmetic("int-nat-mul-neg-left",a,b),fold=proof_symm(opened(op,a,b));
  return proof_trans(result,simplify(get_thm(result)->f,1,&fold));
}
static Theorem multiplication_negative(void) {
  Symbol minus=require_integer_neg(state),magnitude=un(require_integer_abs(state),Y);
  Theorem left=canonical_multiplication(un(minus,X),Y),right=canonical_multiplication(X,Y);
  ThmBody choice=app(get_thm(right)->f,conditional.Ite),branches=app(choice.y,boolean.Pair);
  Theorem positive=natural_mul_negation_at(X,un(to_int,Y)),negative=natural_mul_negation_at(X,magnitude);
  negative=proof_congruence(minus,negative,negative);
  Theorem distributed=ite_rewrite(proof_refl(choice.x),positive,negative);
  if (get_thm(left)->f!=get_thm(distributed)->out) {
    /* A normalization recipe can expose the negation definition and leave a
     * coercion on that unfolded value. Fold it before joining the branches. */
    Theorem fold=proof_symm(opened(minus,X,X));
    Theorem normalized=known_integer_normalized(un(minus,X));
    Theorem expanded=proof_trans(proof_diagonal_congruence(to_int,fold),normalized);
    Theorem rules[]={fold,normalized,expanded};
    left=proof_trans(left,simplify(get_thm(left)->f,3,rules));
  }
  left=group_chain(left,distributed);
  left=group_chain(left,proof_symm(named_ite(minus,choice.x,branches.x,branches.y)));
  return eq_introduce(group_chain(left,proof_diagonal_congruence(minus,proof_symm(right))));
}
static Theorem multiplication_sum_left(void) {
  Symbol add=require_integer_add(state),iteration=require_integer_nat_mul(state),minus=require_integer_neg(state);
  Symbol a=boolean.P0,b=boolean.P1,magnitude=un(require_integer_abs(state),Y);
  Theorem left=canonical_multiplication(term(add,a,b),Y),first=canonical_multiplication(a,Y),second=canonical_multiplication(b,Y);
  ThmBody f=app(get_thm(first)->f,conditional.Ite),fb=app(f.y,boolean.Pair),sb=app(app(get_thm(second)->f,conditional.Ite).y,boolean.Pair);
  Theorem positive=exact_arithmetic("int-nat-mul-add-left",X,un(to_int,Y));
  Theorem negative=exact_arithmetic("int-nat-mul-add-left",X,magnitude);
  negative=proof_congruence(minus,negative,negative);
  negative=proof_trans(negative,negated_sum(term(iteration,a,magnitude),term(iteration,b,magnitude)));
  left=proof_trans(left,ite_rewrite(proof_refl(f.x),positive,negative));
  left=proof_trans(left,proof_symm(named_binary_ite(add,f.x,fb.x,fb.y,sb.x,sb.y)));
  left=proof_trans(left,proof_congruence(add,proof_symm(first),proof_symm(second)));
  return eq_introduce(left);
}

static Theorem mul_natural_raw(Symbol a,Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x,iteration=require_integer_nat_mul(state);
  Theorem normalized=bool_implication_transitive(bool_implication_transitive(number,int_natural_at(n)),normalize_case(to_int,integer,n,true));
  Theorem condition=logic_eq_rewrite(number,logic_eq_symmetry(named_congruence(nat,normalized)));
  Theorem definition=canonical_multiplication(a,n);
  ThmBody choice=app(get_thm(definition)->f,conditional.Ite),branches=app(choice.y,boolean.Pair);
  Theorem chosen=selected(choice.x,choice.x,branches.x,branches.y,true);
  chosen=bool_implication_transitive(condition,chosen);
  chosen=logic_rewrite(chosen,proof_congruence(equality_axioms.Eq,proof_symm(definition),proof_refl(branches.x)));
  return logic_eq_transitive(chosen,argument_second(iteration,normalized,a));
}
static Theorem mul_natural_schema(Symbol a,Symbol n,Symbol unused) {
  (void)unused; return mul_natural_raw(a,logic_assume(un(nat,n)));
}
static Theorem mul_natural(Symbol a,Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x;
  const ProofRecipe r={.library=true,.name="arithmetic natural canonical multiplication.v1",.arity=3,.derive=mul_natural_schema};
  Theorem law=proof_recipe_apply(&r,a,n,Y);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(number,law);
}

static Theorem mul_negative_raw(Symbol a,Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x,guard=get_thm(number)->x,c=eq_value(n,boolean.False);
  Symbol op=require_integer_mul(state),iteration=require_integer_nat_mul(state),negative=require_negative_natural(state);
  Symbol minus=require_integer_neg(state),absolute=require_integer_abs(state),m=un(negative,n),ma=a;
  Symbol zero_guard=and(guard,c),positive_guard=and(guard,neg(c));
  Theorem mn=named_congruence(negative,logic_extract(zero_guard,c));
  mn=logic_eq_transitive(mn,guarded_exact(zero_guard,negative_zero_exact()));
  Theorem zero=argument_second(op,mn,a);
  zero=logic_eq_transitive(zero,guarded_exact(zero_guard,exact_arithmetic("int-mul-zero",a,a)));
  Theorem other=argument_second(iteration,logic_extract(zero_guard,c),ma);
  Theorem base=exact_arithmetic("int-nat-mul-zero",ma,ma);
  other=logic_eq_transitive(other,guarded_exact(zero_guard,base));
  other=named_congruence(minus,other);
  other=logic_eq_transitive(other,guarded_exact(zero_guard,exact_arithmetic("int-neg-zero",a,a)));
  zero=logic_eq_transitive(zero,logic_eq_symmetry(other));
  Theorem positive=logic_weaken(positive_guard,number),nonzero=logic_extract(positive_guard,neg(c));
  Theorem representation=negative_positive(positive,nonzero);
  Theorem assumptions=bool_implications_conjoin(positive,nonzero);
  Theorem disjoint=arith_law("negative-nat-disjoint",n,n);
  disjoint=proof_as_application(disjoint,boolean.Impl,get_thm(assumptions)->y,neg(un(nat,set_singleton(n))));
  Theorem notnat=bool_implication_transitive(assumptions,disjoint);
  Theorem equal=named_congruence(nat,representation);
  notnat=logic_eq_rewrite(notnat,logic_eq_symmetry(logic_eq_congruence(boolean.Not,equal,equal)));
  Theorem intm=align(arith_law("negative-nat-closed",n,n),un(integer,m));
  Theorem normalized=bool_apply_implication(normalize_case(to_int,integer,m,true),intm);
  normalized=eq_eliminate(proof_as_application(normalized,equality_axioms.Eq,un(to_int,m),m));
  Theorem abs=proof_equation(operation_branch(absolute,m,false));
  abs=proof_trans(abs,simplify(get_thm(abs)->f,1,&normalized));
  abs=proof_as_application(abs,boolean.Impl,neg(un(nat,m)),eq_value(un(absolute,m),set_bigunion(m)));
  abs=bool_implication_transitive(notnat,abs);
  abs=logic_eq_transitive(abs,named_congruence(sets.Bigunion,representation));
  abs=logic_eq_transitive(abs,guarded_exact(positive_guard,singleton_union_at(n)));
  Theorem definition=canonical_multiplication(a,m);
  definition=proof_trans(definition,simplify(get_thm(definition)->f,1,&normalized));
  ThmBody choice=app(get_thm(definition)->f,conditional.Ite),branches=app(choice.y,boolean.Pair);
  Theorem chosen=bool_implication_transitive(notnat,selected(neg(choice.x),choice.x,branches.x,branches.y,false));
  chosen=logic_rewrite(chosen,proof_congruence(equality_axioms.Eq,proof_symm(definition),proof_refl(branches.y)));
  chosen=logic_eq_transitive(chosen,named_congruence(minus,argument_second(iteration,abs,ma)));
  return logic_or_cases(logic_from_truth(guard,proof_symm(bool_or_complement(c))),zero,chosen);
}
static Theorem mul_negative_schema(Symbol a,Symbol n,Symbol unused) {
  (void)unused; return mul_negative_raw(a,logic_assume(un(nat,n)));
}
static Theorem mul_negative(Symbol a,Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x;
  const ProofRecipe r={.library=true,.name="arithmetic negative canonical multiplication.v1",.arity=3,.derive=mul_negative_schema};
  Theorem law=proof_recipe_apply(&r,a,n,Y);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(number,law);
}

static Theorem natural_mul_one_step(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol one=un(require_successor(state),boolean.False),add=require_integer_add(state),next=require_integer_successor(state);
  Theorem result=natural_mul_step_at(one,n,number);
  result=logic_eq_transitive(result,argument_first(add,hypothesis,one));
  result=logic_eq_transitive(result,guarded_exact(get_thm(number)->x,sum_one(n)));
  return logic_eq_transitive(result,natural_unary_branch(next,number));
}
static Theorem natural_mul_one(void) {
  Symbol op=require_integer_nat_mul(state),one=un(require_successor(state),boolean.False),b=context.Bvar0;
  prepare_arithmetic("int-nat-mul-step");
  prepare_arithmetic("int-add-succ-right");
  Theorem base=arith_law("int-nat-mul-zero",one,one);
  Symbol predicate=eq_value(term(op,ctx_lift(one),b),b);
  Theorem result=normalized_induction(predicate,base,natural_mul_one_step,op,X);
  return proof_trans(result,proof_congruence(equality_axioms.Eq,normalized_count(op,one,X),proof_refl(un(to_nat,X))));
}
static Theorem mul_one_natural(Symbol n,Theorem number,void *data) {
  (void)data;
  Symbol one=un(require_successor(state),boolean.False);
  Theorem result=mul_natural(one,number);
  result=logic_eq_transitive(result,guarded_exact(get_thm(number)->x,exact_arithmetic("int-nat-mul-one-left",n,n)));
  return logic_eq_transitive(result,bool_implication_transitive(number,normalize_case(to_nat,nat,n,true)));
}
static Theorem mul_one_negative(Symbol n,Theorem number,Theorem nonzero,void *data) {
  (void)nonzero; (void)data;
  Symbol one=un(require_successor(state),boolean.False),minus=require_integer_neg(state);
  Theorem result=mul_negative(one,number);
  Theorem value=guarded_exact(get_thm(number)->x,exact_arithmetic("int-nat-mul-one-left",n,n));
  value=logic_eq_transitive(value,bool_implication_transitive(number,normalize_case(to_nat,nat,n,true)));
  result=logic_eq_transitive(result,named_congruence(minus,value));
  return logic_eq_transitive(result,natural_unary_branch(minus,number));
}
static Theorem multiplication_one_left(void) {
  Symbol op=require_integer_mul(state),one=un(require_successor(state),boolean.False),b=context.Bvar0;
  prepare_arithmetic("int-nat-mul-one-left");
  Symbol predicate=eq_value(term(op,ctx_lift(one),b),b);
  Theorem result=integer_cases(X,predicate,op,mul_one_natural,mul_one_negative,NULL);
  return proof_trans(proof_equation(result),proof_congruence(equality_axioms.Eq,normalized_argument(op,one,X,true),proof_refl(un(to_int,X))));
}

static Theorem multiplication_zero_left(void) {
  Symbol mul=require_integer_mul(state),add=require_integer_add(state),minus=require_integer_neg(state),m=term(mul,boolean.False,X);
  Theorem twice=exact_arithmetic("int-mul-add-left",term(boolean.Pair,boolean.False,boolean.False),X);
  Theorem zero=proof_trans(exact_arithmetic("int-add-zero-right",boolean.False,boolean.False),normal_zero(to_int));
  zero=proof_congruence(mul,zero,proof_refl(X));
  twice=proof_trans(proof_symm(zero),twice);
  twice=proof_congruence(add,proof_refl(un(minus,m)),twice);
  twice=proof_trans(twice,sum_cancel(m,m));
  twice=proof_trans(twice,known_integer_normalized(m));
  Theorem inverse=proof_trans(sum_commute(un(minus,m),m),exact_arithmetic("int-add-neg",m,m));
  return eq_introduce(proof_trans(proof_symm(twice),inverse));
}
static Theorem multiplication_successor_left(void) {
  Symbol mul=require_integer_mul(state),add=require_integer_add(state),one=un(require_successor(state),boolean.False);
  Theorem result=proof_congruence(mul,proof_symm(sum_one(X)),proof_refl(Y));
  result=proof_trans(result,exact_arithmetic("int-mul-add-left",term(boolean.Pair,X,one),Y));
  result=proof_trans(result,proof_congruence(add,proof_refl(term(mul,X,Y)),exact_arithmetic("int-mul-one-left",Y,Y)));
  result=proof_trans(result,normalized_argument(add,term(mul,X,Y),Y,true));
  return eq_introduce(result);
}
static Theorem mul_successor_right_natural(Symbol n,Theorem number,void *data) {
  (void)data;
  Symbol mul=require_integer_mul(state),add=require_integer_add(state),next=require_integer_successor(state);
  Theorem result=argument_second(mul,natural_unary_branch(next,number),X);
  result=logic_eq_transitive(result,mul_natural(X,successor_number(number)));
  result=logic_eq_transitive(result,natural_mul_step_at(X,n,number));
  return logic_eq_transitive(result,logic_eq_symmetry(argument_first(add,mul_natural(X,number),X)));
}
static Theorem mul_successor_right_negative(Symbol n,Theorem number,Theorem nonzero,void *data) {
  (void)data;
  Symbol mul=require_integer_mul(state),iteration=require_integer_nat_mul(state),add=require_integer_add(state);
  Symbol next=require_integer_successor(state),minus=require_integer_neg(state),negative=require_negative_natural(state),succ=require_successor(state);
  Symbol p=set_bigunion(n),guard=get_thm(number)->x;
  Theorem predecessor=set_law("nat-predecessor",n,n);
  predecessor=proof_as_application(predecessor,boolean.Impl,and(un(nat,n),neg(eq_value(n,boolean.False))),and(un(nat,p),eq_value(un(succ,p),n)));
  predecessor=bool_implication_transitive(bool_implications_conjoin(number,nonzero),predecessor);
  Theorem pn=logic_and_left(predecessor),eq=logic_and_right(predecessor);
  Theorem result=named_congruence(next,named_congruence(negative,logic_eq_symmetry(eq)));
  result=logic_eq_transitive(result,successor_negative(pn));
  result=logic_eq_transitive(argument_second(mul,result,X),mul_negative(X,pn));
  Theorem other=mul_negative(X,number);
  Theorem value=argument_second(iteration,logic_eq_symmetry(eq),X);
  value=logic_eq_transitive(value,natural_mul_step_at(X,p,pn));
  other=logic_eq_transitive(other,named_congruence(minus,value));
  other=argument_first(add,other,X);
  other=logic_eq_transitive(other,guarded_exact(guard,sum_negative_cancel(term(iteration,X,p),X)));
  return logic_eq_transitive(result,logic_eq_symmetry(other));
}
static Theorem multiplication_successor_right(void) {
  prepare_set_theory("nat-predecessor");
  Symbol mul=require_integer_mul(state),add=require_integer_add(state),next=require_integer_successor(state),b=context.Bvar0,a=ctx_lift(X);
  Symbol predicate=eq_value(term(mul,a,un(next,b)),term(add,term(mul,a,b),a));
  Theorem result=integer_cases(Y,predicate,mul,mul_successor_right_natural,mul_successor_right_negative,NULL);
  Theorem left=proof_congruence(mul,proof_refl(X),normalized_unary(next,Y));
  Theorem right=proof_congruence(add,normalized_argument(mul,X,Y,true),proof_refl(X));
  return proof_trans(proof_equation(result),proof_congruence(equality_axioms.Eq,left,right));
}
static Theorem product_translation(const char *name,Symbol a,Symbol b) {
  Theorem result=exact_arithmetic(name,a,b),fold=proof_symm(opened(require_integer_mul(state),a,b));
  return proof_trans(result,simplify(get_thm(result)->f,1,&fold));
}
static Theorem multiplication_predecessor(bool second) {
  Symbol mul=require_integer_mul(state),add=require_integer_add(state),prev=require_integer_predecessor(state),minus=require_integer_neg(state);
  Symbol v=second?Y:X,fixed=second?X:Y,p=un(prev,v),a=second?X:p,b=second?p:Y,value=term(mul,a,b);
  Theorem result=product_translation(second?"int-mul-succ-right":"int-mul-succ-left",a,b);
  Theorem cancelled=exact_arithmetic("int-succ-prev",v,v);
  cancelled=second?proof_congruence(mul,proof_refl(X),cancelled):proof_congruence(mul,cancelled,proof_refl(Y));
  cancelled=proof_trans(cancelled,normalized_argument(mul,X,Y,second));
  result=proof_trans(proof_symm(cancelled),result);
  result=proof_congruence(add,result,proof_refl(un(minus,fixed)));
  result=proof_trans(result,sum_associate(value,fixed,un(minus,fixed)));
  result=proof_trans(result,proof_congruence(add,proof_refl(value),exact_arithmetic("int-add-neg",fixed,fixed)));
  result=proof_trans(result,exact_arithmetic("int-add-zero-right",value,value));
  result=proof_trans(result,known_integer_normalized(value));
  return eq_introduce(proof_symm(result));
}

static Theorem product_commutation_positive(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol mul=require_integer_mul(state),add=require_integer_add(state);
  Symbol value=n,guard=get_thm(number)->x;
  Theorem representation=natural_unary_branch(require_integer_successor(state),number);
  Theorem result=argument_first(mul,logic_eq_symmetry(representation),X);
  result=logic_eq_transitive(result,guarded_exact(guard,product_translation("int-mul-succ-left",value,X)));
  result=logic_eq_transitive(result,argument_first(add,hypothesis,X));
  result=logic_eq_transitive(result,guarded_exact(guard,proof_symm(product_translation("int-mul-succ-right",X,value))));
  return logic_eq_transitive(result,argument_second(mul,representation,X));
}
static Theorem product_commutation_negative_case(Symbol n,Theorem number,Theorem nonzero,void *data) {
  (void)nonzero;
  IntegerInductionCases *cases=data;
  Symbol op=require_integer_mul(state),minus=require_integer_neg(state),guard=get_thm(number)->x;
  Theorem representation=logic_eq_symmetry(natural_unary_branch(minus,number));
  Theorem left=argument_first(op,representation,X);
  Theorem negative=exact_arithmetic("int-mul-neg-left",n,X),fold=proof_symm(opened(op,n,X));
  negative=proof_trans(negative,simplify(get_thm(negative)->f,1,&fold));
  left=logic_eq_transitive(left,guarded_exact(guard,negative));
  Theorem positive=induction_case_at(cases->positive,n,number,op);
  positive=logic_rewrite(positive,fol_equal(get_thm(positive)->y,eq_value(term(op,n,X),term(op,X,n))));
  positive=logic_eq_transitive(positive,mul_natural(X,number));
  left=logic_eq_transitive(left,named_congruence(minus,positive));
  return logic_eq_transitive(left,logic_eq_symmetry(mul_negative(X,number)));
}

static Theorem multiplication_commutative(void) {
  Symbol op=require_integer_mul(state),b=context.Bvar0,x=ctx_lift(X);
  prepare_arithmetic("int-mul-succ-left");
  prepare_arithmetic("int-mul-succ-right");
  Theorem base=proof_trans(exact_arithmetic("int-mul-zero-left",X,X),proof_symm(exact_arithmetic("int-mul-zero",X,X)));
  Symbol predicate=eq_value(term(op,b,x),term(op,x,b));
  IntegerInductionCases cases={.fold_op=op};
  cases.positive=natural_induction(predicate,proof_equation(eq_introduce(base)),product_commutation_positive,op);
  Theorem result=integer_cases(Y,predicate,op,induction_positive_case,product_commutation_negative_case,&cases);
  result=proof_trans(proof_equation(result),proof_congruence(equality_axioms.Eq,normalized_argument(op,Y,X,false),normalized_argument(op,X,Y,true)));
  return proof_trans(result,eq_symmetric_values(term(op,Y,X),term(op,X,Y)));
}
static Theorem product_commute(Symbol a,Symbol b) {
  Symbol op=require_integer_mul(state);
  Theorem result=exact_arithmetic("int-mul-comm",a,b);
  if (get_thm(result)->out!=term(op,a,b)) result=proof_trans(opened(op,a,b),result);
  theory_require(get_thm(result)->f==term(op,b,a),"commuted product endpoint");
  return result;
}
/* (a*b)*c = (a*c)*b. Also used by the numeral multiplication algorithm. */
static Theorem product_exchange_derive(Symbol a,Symbol b,Symbol c) {
  Symbol mul=require_integer_mul(state);
  Theorem t=exact_arithmetic("int-mul-assoc",term(boolean.Pair,a,b),c);
  t=proof_trans(t,proof_congruence(mul,proof_refl(a),product_commute(b,c)));
  return proof_trans(t,proof_symm(exact_arithmetic("int-mul-assoc",term(boolean.Pair,a,c),b)));
}
static Theorem product_exchange(Symbol a,Symbol b,Symbol c) {
  /* Keep the existing recipe key so saved numeral libraries can reuse it. */
  static const ProofRecipe recipe={.library=true,.name="numeral product radix swap.v1",.arity=3,.equation=true,.derive=product_exchange_derive};
  return proof_recipe_apply(&recipe,a,b,c);
}
static Theorem product_distribute(Symbol a,Symbol b,Symbol c) {
  Symbol add=require_integer_add(state);
  Theorem result=product_commute(a,term(add,b,c));
  result=proof_trans(result,exact_arithmetic("int-mul-add-left",term(boolean.Pair,b,c),a));
  return proof_trans(result,proof_congruence(add,product_commute(b,a),product_commute(c,a)));
}
static Theorem product_negative_right(Symbol a,Symbol b) {
  Symbol minus=require_integer_neg(state),mul=require_integer_mul(state);
  Theorem result=product_commute(a,un(minus,b));
  Theorem negative=exact_arithmetic("int-mul-neg-left",b,a),fold=proof_symm(opened(mul,b,a));
  negative=proof_trans(negative,simplify(get_thm(negative)->f,1,&fold));
  result=proof_trans(result,negative);
  Theorem commuted=product_commute(b,a);
  return proof_trans(result,proof_congruence(minus,commuted,commuted));
}
static Theorem product_associativity_positive(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol mul=require_integer_mul(state),add=require_integer_add(state),a=boolean.P0,b=boolean.P1;
  Symbol value=n,guard=get_thm(number)->x;
  const char *law="int-mul-succ-right";
  Theorem representation=natural_unary_branch(require_integer_successor(state),number);
  Theorem first=argument_second(mul,logic_eq_symmetry(representation),term(mul,a,b));
  first=logic_eq_transitive(first,guarded_exact(guard,product_translation(law,term(mul,a,b),value)));
  first=logic_eq_transitive(first,argument_first(add,hypothesis,term(mul,a,b)));
  Theorem second=argument_second(mul,logic_eq_symmetry(representation),b);
  second=logic_eq_transitive(second,guarded_exact(guard,product_translation(law,b,value)));
  second=argument_second(mul,second,a);
  second=logic_eq_transitive(second,guarded_exact(guard,product_distribute(a,term(mul,b,value),b)));
  return logic_eq_transitive(first,logic_eq_symmetry(second));
}
static Theorem product_associativity_negative_case(Symbol n,Theorem number,Theorem nonzero,void *data) {
  (void)nonzero;
  IntegerInductionCases *cases=data;
  Symbol op=require_integer_mul(state),minus=require_integer_neg(state),a=boolean.P0,b=boolean.P1,guard=get_thm(number)->x;
  Theorem representation=logic_eq_symmetry(natural_unary_branch(minus,number));
  Theorem left=argument_second(op,representation,term(op,a,b));
  left=logic_eq_transitive(left,guarded_exact(guard,product_negative_right(term(op,a,b),n)));
  Theorem positive=induction_case_at(cases->positive,n,number,op);
  Symbol target=eq_value(term(op,term(op,a,b),n),term(op,a,term(op,b,n)));
  positive=logic_rewrite(positive,fol_equal(get_thm(positive)->y,target));
  left=logic_eq_transitive(left,named_congruence(minus,positive));
  Theorem right=argument_second(op,representation,b);
  right=logic_eq_transitive(right,guarded_exact(guard,product_negative_right(b,n)));
  right=argument_second(op,right,a);
  right=logic_eq_transitive(right,guarded_exact(guard,product_negative_right(a,term(op,b,n))));
  return logic_eq_transitive(left,logic_eq_symmetry(right));
}

static Theorem multiplication_associative(void) {
  Symbol op=require_integer_mul(state),a=boolean.P0,b=boolean.P1,z=context.Bvar0;
  prepare_arithmetic("int-mul-succ-right");
  prepare_arithmetic("int-mul-comm");
  Theorem base=exact_arithmetic("int-mul-zero",term(op,a,b),term(op,a,b));
  Theorem right=proof_congruence(op,proof_refl(a),exact_arithmetic("int-mul-zero",b,b));
  right=proof_trans(right,exact_arithmetic("int-mul-zero",a,a));
  base=proof_trans(base,proof_symm(right));
  Symbol predicate=eq_value(term(op,ctx_lift(term(op,a,b)),z),term(op,ctx_lift(a),term(op,ctx_lift(b),z)));
  IntegerInductionCases cases={.fold_op=op};
  cases.positive=natural_induction(predicate,proof_equation(eq_introduce(base)),product_associativity_positive,op);
  Theorem result=integer_cases(Y,predicate,op,induction_positive_case,product_associativity_negative_case,&cases);
  Theorem left=normalized_argument(op,term(op,a,b),Y,true);
  right=proof_congruence(op,proof_refl(a),normalized_argument(op,b,Y,true));
  return proof_trans(proof_equation(result),proof_congruence(equality_axioms.Eq,left,right));
}

static Theorem signed_mul_natural_step_derive(Symbol a,Symbol n,Symbol unused) {
  (void)unused;
  Symbol mul=require_integer_mul(state),next=require_integer_successor(state),guard=un(nat,n);
  Theorem representation=natural_unary_branch(next,logic_assume(guard));
  Theorem result=argument_second(mul,logic_eq_symmetry(representation),a);
  return logic_eq_transitive(result,guarded_exact(guard,product_translation("int-mul-succ-right",a,n)));
}
static Theorem signed_mul_natural_step(Symbol a,Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x;
  static const ProofRecipe r={.library=true,.name="integer product natural successor index.v1",.arity=3,.derive=signed_mul_natural_step_derive};
  Theorem law=proof_recipe_apply(&r,a,n,Y);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(number,law);
}
