/* Translation identities are exact kernel equalities. They provide the
 * algebraic steps later induction proofs use without reopening sign cases. */
static Theorem negate_successor(void) {
  Symbol minus=require_integer_neg(state),next=require_integer_successor(state),prev=require_integer_predecessor(state);
  Theorem expanded=opened(prev,un(minus,X),un(minus,X));
  Theorem inv=exact_arithmetic("int-neg-involution",X,X);
  Theorem reduced=proof_congruence(next,inv,inv);
  reduced=proof_trans(reduced,normalized_unary(next,X));
  reduced=proof_congruence(minus,reduced,reduced);
  return eq_introduce(proof_symm(proof_trans(expanded,reduced)));
}
static Theorem negate_predecessor(void) {
  Symbol minus=require_integer_neg(state),next=require_integer_successor(state),prev=require_integer_predecessor(state);
  Symbol value=un(next,un(minus,X));
  Theorem expanded=opened(prev,X,X);
  expanded=proof_congruence(minus,expanded,expanded);
  expanded=proof_trans(expanded,exact_arithmetic("int-neg-involution",value,value));
  return eq_introduce(proof_trans(expanded,known_integer_normalized(value)));
}
static Theorem add_predecessor_left(void) {
  Symbol op=require_integer_nat_add(state),prev=require_integer_predecessor(state);
  Symbol p=un(prev,X),value=term(op,p,Y);
  Theorem translated=exact_arithmetic("int-nat-add-succ-left",p,Y);
  Theorem folded=proof_symm(opened(op,p,Y));
  translated=proof_trans(translated,simplify(get_thm(translated)->f,1,&folded));
  Theorem cancelled=proof_congruence(op,exact_arithmetic("int-succ-prev",X,X),proof_refl(Y));
  Theorem normalization=normalized_argument(op,X,Y,false);
  if(get_thm(cancelled)->f!=get_thm(normalization)->out) {
    FolFold raw;fol_unfold_begin(&raw,op);
    cancelled=proof_trans(cancelled,fol_equal(get_thm(cancelled)->f,get_thm(normalization)->out));
    fol_fold_end(&raw);
  }
  cancelled=proof_trans(cancelled,normalization);
  translated=proof_trans(proof_symm(cancelled),translated);
  translated=proof_congruence(prev,translated,translated);
  translated=proof_trans(translated,exact_arithmetic("int-prev-succ",value,value));
  translated=proof_trans(translated,known_integer_normalized(value));
  return eq_introduce(proof_symm(translated));
}

/* The let/ite axiom and the checked pointwise context law suffice even for
 * operations defined using recursion; no extra congruence axiom is introduced. */
static Theorem named_ite_derive(Symbol op,Symbol c,Symbol a,Symbol b) {
  ArithmeticFolds scope; arithmetic_folds_begin(&scope,op);
  Symbol body=un(op,context.Bvar0);
  Theorem result=proof_symm(fol_value(ite(c,a,b),body));
  result=proof_trans(result,ctx_let_ite(c,a,b,body));
  result=proof_trans(result,ite_rewrite(proof_refl(c),fol_value(a,body),fol_value(b,body)));
  arithmetic_folds_end(&scope);
  return result;
}
static Theorem named_ite(Symbol op,Symbol c,Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="arithmetic unary ite transport.v1",.arity=3,.equation=true,.parameter=op,.derive_for=named_ite_derive};
  return proof_recipe_apply(&r,c,a,b);
}
static Theorem canonical_add(Symbol a,Symbol b) {
  Symbol op=require_integer_add(state),iteration=require_integer_nat_add(state);
  Theorem rules[]={normalized_argument(iteration,a,un(to_int,b),false),
    normalized_unary(require_integer_neg(state),a),normalized_unary(require_integer_abs(state),b)};
  Theorem result=opened(op,a,b);
  return proof_trans(result,simplify(get_thm(result)->f,3,rules));
}
static Theorem signed_add_successor_left(void) {
  Symbol iteration=require_integer_nat_add(state);
  Symbol next=require_integer_successor(state),minus=require_integer_neg(state);
  Symbol c=un(nat,un(to_int,Y)),magnitude=un(require_integer_abs(state),Y),mx=un(minus,X);
  Theorem left=canonical_add(un(next,X),Y),right=canonical_add(X,Y);
  Theorem normalized=known_integer_normalized(un(next,X));
  left=proof_trans(left,simplify(get_thm(left)->f,1,&normalized));
  Theorem positive=exact_arithmetic("int-nat-add-succ-left",X,un(to_int,Y));
  Theorem positive_fold=proof_symm(opened(iteration,X,un(to_int,Y)));
  positive=proof_trans(positive,simplify(get_thm(positive)->f,1,&positive_fold));
  Theorem negative=proof_congruence(iteration,exact_arithmetic("int-neg-succ",X,X),proof_refl(magnitude));
  Theorem previous=exact_arithmetic("int-nat-add-prev-left",mx,magnitude);
  Theorem fold=proof_symm(opened(iteration,mx,magnitude));
  previous=proof_trans(previous,simplify(get_thm(previous)->f,1,&fold));
  negative=proof_trans(negative,previous);
  negative=proof_congruence(minus,negative,negative);
  negative=proof_trans(negative,exact_arithmetic("int-neg-prev",term(iteration,mx,magnitude),term(iteration,mx,magnitude)));
  left=proof_trans(left,ite_rewrite(proof_refl(c),positive,negative));
  ThmBody branches=app(app(get_thm(right)->f,conditional.Ite).y,boolean.Pair);
  left=proof_trans(left,proof_symm(named_ite(next,c,branches.x,branches.y)));
  left=proof_trans(left,proof_diagonal_congruence(next,proof_symm(right)));
  return eq_introduce(left);
}

static Theorem add_natural_raw(Symbol a,Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x,iteration=require_integer_nat_add(state);
  Theorem normalized=bool_implication_transitive(bool_implication_transitive(number,int_natural_at(n)),normalize_case(to_int,integer,n,true));
  Theorem condition=logic_eq_rewrite(number,logic_eq_symmetry(named_congruence(nat,normalized)));
  Theorem definition=canonical_add(a,n);
  ThmBody choice=app(get_thm(definition)->f,conditional.Ite),branches=app(choice.y,boolean.Pair);
  Theorem chosen=selected(choice.x,choice.x,branches.x,branches.y,true);
  chosen=bool_implication_transitive(condition,chosen);
  chosen=logic_rewrite(chosen,proof_congruence(equality_axioms.Eq,proof_symm(definition),proof_refl(branches.x)));
  return logic_eq_transitive(chosen,argument_second(iteration,normalized,a));
}
static Theorem add_natural_schema(Symbol a,Symbol n,Symbol unused) {
  (void)unused;
  return add_natural_raw(a,logic_assume(un(nat,n)));
}
static Theorem add_natural(Symbol a,Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x;
  const ProofRecipe r={.library=true,.name="arithmetic add_natural canonical addition.v1",.arity=3,.derive=add_natural_schema};
  Theorem law=proof_recipe_apply(&r,a,n,Y);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(number,law);
}
static Theorem negative_zero_exact(void) {
  Theorem n=normal_zero(to_nat);
  Theorem d=opened(require_negative_natural(state),boolean.False,boolean.False);
  return proof_trans(d,simplify(get_thm(d)->f,1,&n));
}
static Theorem add_negative_raw(Symbol a,Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x,guard=get_thm(number)->x,c=eq_value(n,boolean.False);
  Symbol op=require_integer_add(state),iteration=require_integer_nat_add(state),negative=require_negative_natural(state);
  Symbol minus=require_integer_neg(state),absolute=require_integer_abs(state),m=un(negative,n),ma=un(minus,a);
  Symbol zero_guard=and(guard,c),positive_guard=and(guard,neg(c));
  Theorem mn=named_congruence(negative,logic_extract(zero_guard,c));
  mn=logic_eq_transitive(mn,guarded_exact(zero_guard,negative_zero_exact()));
  Theorem zero=argument_second(op,mn,a);
  zero=logic_eq_transitive(zero,guarded_exact(zero_guard,exact_arithmetic("int-add-zero-right",a,a)));
  Theorem other=argument_second(iteration,logic_extract(zero_guard,c),ma);
  Theorem base=exact_arithmetic("int-nat-add-zero",ma,ma);
  base=proof_trans(base,known_integer_normalized(ma));
  other=logic_eq_transitive(other,guarded_exact(zero_guard,base));
  other=named_congruence(minus,other);
  other=logic_eq_transitive(other,guarded_exact(zero_guard,exact_arithmetic("int-neg-involution",a,a)));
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
  Theorem definition=canonical_add(a,m);
  definition=proof_trans(definition,simplify(get_thm(definition)->f,1,&normalized));
  ThmBody choice=app(get_thm(definition)->f,conditional.Ite),branches=app(choice.y,boolean.Pair);
  Theorem chosen=bool_implication_transitive(notnat,selected(neg(choice.x),choice.x,branches.x,branches.y,false));
  chosen=logic_rewrite(chosen,proof_congruence(equality_axioms.Eq,proof_symm(definition),proof_refl(branches.y)));
  chosen=logic_eq_transitive(chosen,named_congruence(minus,argument_second(iteration,abs,ma)));
  return logic_or_cases(logic_from_truth(guard,proof_symm(bool_or_complement(c))),zero,chosen);
}
static Theorem add_negative_schema(Symbol a,Symbol n,Symbol unused) {
  (void)unused;
  return add_negative_raw(a,logic_assume(un(nat,n)));
}
static Theorem add_negative(Symbol a,Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x;
  const ProofRecipe r={.library=true,.name="arithmetic add_negative canonical addition.v1",.arity=3,.derive=add_negative_schema};
  Theorem law=proof_recipe_apply(&r,a,n,Y);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(number,law);
}

static Theorem successor_neg_successor(Symbol x) {
  Symbol next=require_integer_successor(state),minus=require_integer_neg(state);
  Theorem result=exact_arithmetic("int-neg-succ",x,x);
  result=proof_congruence(next,result,result);
  result=proof_trans(result,exact_arithmetic("int-succ-prev",un(minus,x),un(minus,x)));
  return proof_trans(result,known_integer_normalized(un(minus,x)));
}
static Theorem add_successor_right_natural(Symbol n,Theorem number,void *data) {
  (void)data;
  Symbol op=require_integer_add(state),next=require_integer_successor(state);
  Theorem result=argument_second(op,natural_unary_branch(next,number),X);
  result=logic_eq_transitive(result,add_natural(X,successor_number(number)));
  result=logic_eq_transitive(result,natural_add_step_at(X,n,number));
  return logic_eq_transitive(result,logic_eq_symmetry(named_congruence(next,add_natural(X,number))));
}
static Theorem add_successor_right_negative(Symbol n,Theorem number,Theorem nonzero,void *data) {
  (void)data;
  Symbol op=require_integer_add(state),iteration=require_integer_nat_add(state),next=require_integer_successor(state);
  Symbol minus=require_integer_neg(state),negative=require_negative_natural(state),succ=require_successor(state);
  Symbol p=set_bigunion(n),ma=un(minus,X),guard=get_thm(number)->x;
  Theorem predecessor=set_law("nat-predecessor",n,n);
  predecessor=proof_as_application(predecessor,boolean.Impl,and(un(nat,n),neg(eq_value(n,boolean.False))),and(un(nat,p),eq_value(un(succ,p),n)));
  predecessor=bool_implication_transitive(bool_implications_conjoin(number,nonzero),predecessor);
  Theorem pn=logic_and_left(predecessor),eq=logic_and_right(predecessor);
  Theorem result=named_congruence(next,named_congruence(negative,logic_eq_symmetry(eq)));
  result=logic_eq_transitive(result,successor_negative(pn));
  result=argument_second(op,result,X);
  result=logic_eq_transitive(result,add_negative(X,pn));
  Theorem other=add_negative(X,number);
  Theorem value=argument_second(iteration,logic_eq_symmetry(eq),ma);
  value=logic_eq_transitive(value,natural_add_step_at(ma,p,pn));
  other=logic_eq_transitive(other,named_congruence(minus,value));
  other=named_congruence(next,other);
  other=logic_eq_transitive(other,guarded_exact(guard,successor_neg_successor(term(iteration,ma,p))));
  return logic_eq_transitive(result,logic_eq_symmetry(other));
}
typedef Theorem (*NaturalCase)(Symbol,Theorem,void *);
typedef Theorem (*NegativeCase)(Symbol,Theorem,Theorem,void *);
/* The callbacks prove P(n) and P(-n) with explicit natural/positive guards.
 * Equality substitution transports the latter to the represented integer. */
static Theorem integer_cases(Symbol input,Symbol predicate,Symbol fold_op,NaturalCase positive,NegativeCase negative,void *data) {
  Symbol i=un(to_int,input);
  prepare_arithmetic("to-int-closed");
  Symbol c=un(nat,i);
  Theorem first=positive(i,logic_assume(c),data);
  Theorem parts=negative_parts(input),number=logic_and_left(parts),nonzero=logic_and_left(logic_and_right(parts));
  Symbol n=set_bigunion(i);
  Theorem representation=logic_and_right(logic_and_right(parts));
  representation=logic_eq_transitive(representation,logic_eq_symmetry(negative_positive(number,nonzero)));
  Theorem second=negative(n,number,nonzero,data);
  ArithmeticFolds folds; arithmetic_folds_begin(&folds,fold_op);
  Theorem transport=fol_predicate_congruence(representation,predicate);
  ThmBody values=app(get_thm(transport)->y,equality_axioms.Eq);
  second=logic_rewrite(second,fol_equal(get_thm(second)->y,values.y));
  second=logic_eq_rewrite(second,logic_eq_symmetry(transport));
  first=logic_rewrite(first,fol_equal(get_thm(first)->y,values.x));
  Theorem result=both_cases(c,first,second);
  arithmetic_folds_end(&folds);
  return result;
}
static Theorem signed_add_successor_right(void) {
  prepare_set_theory("nat-predecessor");
  Symbol op=require_integer_add(state),next=require_integer_successor(state);
  Symbol b=context.Bvar0,a=ctx_lift(X);
  Symbol predicate=eq_value(term(op,a,un(next,b)),un(next,term(op,a,b)));
  Theorem result=integer_cases(Y,predicate,op,add_successor_right_natural,add_successor_right_negative,NULL);
  Theorem left=proof_congruence(op,proof_refl(X),normalized_unary(next,Y));
  Theorem right=normalized_argument(op,X,Y,true);
  right=proof_congruence(next,right,right);
  return proof_trans(proof_equation(result),proof_congruence(equality_axioms.Eq,left,right));
}

static Theorem signed_add_predecessor(bool second) {
  Symbol op=require_integer_add(state),prev=require_integer_predecessor(state),v=second?Y:X;
  Symbol p=un(prev,v),a=second?X:p,b=second?p:Y,value=term(op,a,b);
  Theorem translated=exact_arithmetic(second?"int-add-succ-right":"int-add-succ-left",a,b);
  Theorem fold=proof_symm(opened(op,a,b));
  translated=proof_trans(translated,simplify(get_thm(translated)->f,1,&fold));
  Theorem cancelled=exact_arithmetic("int-succ-prev",v,v);
  cancelled=second?proof_congruence(op,proof_refl(X),cancelled):proof_congruence(op,cancelled,proof_refl(Y));
  cancelled=proof_trans(cancelled,normalized_argument(op,X,Y,second));
  translated=proof_trans(proof_symm(cancelled),translated);
  translated=proof_congruence(prev,translated,translated);
  translated=proof_trans(translated,exact_arithmetic("int-prev-succ",value,value));
  translated=proof_trans(translated,known_integer_normalized(value));
  return eq_introduce(proof_symm(translated));
}

static Theorem addition_translation(const char *name,Symbol a,Symbol b) {
  Theorem result=exact_arithmetic(name,a,b);
  Theorem fold=proof_symm(opened(require_integer_add(state),a,b));
  return proof_trans(result,simplify(get_thm(result)->f,1,&fold));
}
static Theorem commutation_step(Symbol n,Theorem number,Theorem hypothesis,bool negative) {
  Symbol op=require_integer_add(state),step=negative?require_integer_predecessor(state):require_integer_successor(state);
  Symbol value=negative?un(require_negative_natural(state),n):n,guard=get_thm(number)->x;
  Theorem representation=negative?previous_negative(number):natural_unary_branch(step,number);
  Theorem result=argument_first(op,logic_eq_symmetry(representation),X);
  result=logic_eq_transitive(result,guarded_exact(guard,addition_translation(negative?"int-add-prev-left":"int-add-succ-left",value,X)));
  result=logic_eq_transitive(result,named_congruence(step,hypothesis));
  result=logic_eq_transitive(result,guarded_exact(guard,proof_symm(addition_translation(negative?"int-add-prev-right":"int-add-succ-right",X,value))));
  return logic_eq_transitive(result,argument_second(op,representation,X));
}
static Theorem commutation_positive(Symbol n,Theorem number,Theorem hypothesis) {
  return commutation_step(n,number,hypothesis,false);
}
static Theorem commutation_negative(Symbol n,Theorem number,Theorem hypothesis) {
  return commutation_step(n,number,hypothesis,true);
}
typedef struct { Theorem positive,negative; Symbol fold_op; } IntegerInductionCases;
static Theorem induction_case_at(Theorem all,Symbol n,Theorem number,Symbol fold_op) {
  ArithmeticFolds folds; arithmetic_folds_begin(&folds,fold_op);
  Theorem result=fol_all_eliminate(logic_from_truth(get_thm(number)->x,proof_equation(all)),n);
  result=logic_rewrite(result,remove_rounds(get_thm(result)->y));
  result=logic_apply(result,number);
  arithmetic_folds_end(&folds);
  return result;
}
static Theorem induction_positive_case(Symbol n,Theorem number,void *data) {
  IntegerInductionCases *d=data;
  return induction_case_at(d->positive,n,number,d->fold_op);
}
static Theorem induction_negative_case(Symbol n,Theorem number,Theorem nonzero,void *data) {
  (void)nonzero;
  IntegerInductionCases *d=data;
  return induction_case_at(d->negative,n,number,d->fold_op);
}
static Theorem addition_commutative(void) {
  Symbol op=require_integer_add(state),negative=require_negative_natural(state),b=context.Bvar0,x=ctx_lift(X);
  prepare_arithmetic("int-add-succ-left");
  prepare_arithmetic("int-add-succ-right");
  prepare_arithmetic("int-add-prev-left");
  prepare_arithmetic("int-add-prev-right");
  Theorem base=proof_trans(exact_arithmetic("int-add-zero-left",X,X),proof_symm(exact_arithmetic("int-add-zero-right",X,X)));
  Symbol predicate=eq_value(term(op,b,x),term(op,x,b));
  IntegerInductionCases cases={.fold_op=op};
  cases.positive=natural_induction(predicate,proof_equation(eq_introduce(base)),commutation_positive,op);
  Symbol nb=un(negative,b),negative_predicate=eq_value(term(op,nb,x),term(op,x,nb));
  Theorem zero=negative_zero_exact();
  Theorem negative_base=proof_congruence(op,zero,proof_refl(X));
  negative_base=proof_trans(negative_base,base);
  negative_base=proof_trans(negative_base,proof_symm(proof_congruence(op,proof_refl(X),zero)));
  cases.negative=natural_induction(negative_predicate,proof_equation(eq_introduce(negative_base)),commutation_negative,op);
  Theorem result=integer_cases(Y,predicate,op,induction_positive_case,induction_negative_case,&cases);
  result=proof_trans(proof_equation(result),proof_congruence(equality_axioms.Eq,normalized_argument(op,Y,X,false),normalized_argument(op,X,Y,true)));
  return proof_trans(result,eq_symmetric_values(term(op,Y,X),term(op,X,Y)));
}

static Theorem associativity_step(Symbol n,Theorem number,Theorem hypothesis,bool negative) {
  Symbol op=require_integer_add(state),a=boolean.P0,b=boolean.P1;
  Symbol step=negative?require_integer_predecessor(state):require_integer_successor(state);
  Symbol value=negative?un(require_negative_natural(state),n):n,guard=get_thm(number)->x;
  const char *law=negative?"int-add-prev-right":"int-add-succ-right";
  Theorem representation=negative?previous_negative(number):natural_unary_branch(step,number);
  Theorem first=argument_second(op,logic_eq_symmetry(representation),term(op,a,b));
  first=logic_eq_transitive(first,guarded_exact(guard,addition_translation(law,term(op,a,b),value)));
  first=logic_eq_transitive(first,named_congruence(step,hypothesis));
  Theorem second=argument_second(op,logic_eq_symmetry(representation),b);
  second=logic_eq_transitive(second,guarded_exact(guard,addition_translation(law,b,value)));
  second=argument_second(op,second,a);
  second=logic_eq_transitive(second,guarded_exact(guard,addition_translation(law,a,term(op,b,value))));
  return logic_eq_transitive(first,logic_eq_symmetry(second));
}
static Theorem associativity_positive(Symbol n,Theorem number,Theorem hypothesis) {
  return associativity_step(n,number,hypothesis,false);
}
static Theorem associativity_negative(Symbol n,Theorem number,Theorem hypothesis) {
  return associativity_step(n,number,hypothesis,true);
}
static Theorem addition_associative(void) {
  Symbol op=require_integer_add(state),negative=require_negative_natural(state),a=boolean.P0,b=boolean.P1,z=context.Bvar0;
  prepare_arithmetic("int-add-succ-right");
  prepare_arithmetic("int-add-prev-right");
  Theorem base=exact_arithmetic("int-add-zero-right",term(op,a,b),term(op,a,b));
  base=proof_trans(base,known_integer_normalized(term(op,a,b)));
  Theorem right=proof_congruence(op,proof_refl(a),exact_arithmetic("int-add-zero-right",b,b));
  right=proof_trans(right,normalized_argument(op,a,b,true));
  base=proof_trans(base,proof_symm(right));
  Symbol predicate=eq_value(term(op,ctx_lift(term(op,a,b)),z),term(op,ctx_lift(a),term(op,ctx_lift(b),z)));
  IntegerInductionCases cases={.fold_op=op};
  cases.positive=natural_induction(predicate,proof_equation(eq_introduce(base)),associativity_positive,op);
  Symbol nz=un(negative,z),negative_predicate=eq_value(term(op,ctx_lift(term(op,a,b)),nz),term(op,ctx_lift(a),term(op,ctx_lift(b),nz)));
  Theorem zero=negative_zero_exact();
  Theorem negative_base=proof_congruence(op,proof_refl(term(op,a,b)),zero);
  negative_base=proof_trans(negative_base,base);
  right=proof_congruence(op,proof_refl(b),zero);
  right=proof_congruence(op,proof_refl(a),right);
  negative_base=proof_trans(negative_base,proof_symm(right));
  cases.negative=natural_induction(negative_predicate,proof_equation(eq_introduce(negative_base)),associativity_negative,op);
  Theorem result=integer_cases(Y,predicate,op,induction_positive_case,induction_negative_case,&cases);
  Theorem left=normalized_argument(op,term(op,a,b),Y,true);
  right=proof_congruence(op,proof_refl(a),normalized_argument(op,b,Y,true));
  return proof_trans(proof_equation(result),proof_congruence(equality_axioms.Eq,left,right));
}

static Theorem additive_inverse_positive(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol op=require_integer_add(state),minus=require_integer_neg(state);
  Symbol step=require_integer_successor(state);
  Symbol value=n,guard=get_thm(number)->x;
  Theorem representation=natural_unary_branch(step,number);
  Theorem first=argument_first(op,logic_eq_symmetry(representation),un(minus,app(get_thm(representation)->y,equality_axioms.Eq).y));
  first=logic_eq_transitive(first,argument_second(op,named_congruence(minus,logic_eq_symmetry(representation)),un(step,value)));
  Theorem negated=exact_arithmetic("int-neg-succ",value,value);
  negated=proof_congruence(op,proof_refl(un(step,value)),negated);
  first=logic_eq_transitive(first,guarded_exact(guard,negated));
  Symbol opposite=require_integer_predecessor(state),m=un(minus,value);
  Theorem left=addition_translation("int-add-succ-left",value,un(opposite,m));
  Theorem right=addition_translation("int-add-prev-right",value,m);
  right=proof_congruence(step,right,right);
  left=proof_trans(left,right);
  left=proof_trans(left,exact_arithmetic("int-succ-prev",term(op,value,m),term(op,value,m)));
  first=logic_eq_transitive(first,guarded_exact(guard,left));
  first=logic_eq_transitive(first,named_congruence(to_int,hypothesis));
  return logic_eq_transitive(first,guarded_exact(guard,normal_zero(to_int)));
}
static Theorem additive_inverse_negative_case(Symbol n,Theorem number,Theorem nonzero,void *data) {
  (void)nonzero;
  IntegerInductionCases *cases=data;
  Symbol op=require_integer_add(state),minus=require_integer_neg(state),mn=un(minus,n),guard=get_thm(number)->x;
  Theorem representation=logic_eq_symmetry(natural_unary_branch(minus,number));
  Theorem result=binary_congruence(op,representation,named_congruence(minus,representation));
  result=logic_eq_transitive(result,argument_second(op,guarded_exact(guard,exact_arithmetic("int-neg-involution",n,n)),mn));
  Theorem normalized=bool_implication_transitive(bool_implication_transitive(number,int_natural_at(n)),normalize_case(to_int,integer,n,true));
  result=logic_eq_transitive(result,argument_second(op,normalized,mn));
  Theorem comm=exact_arithmetic("int-add-comm",mn,n);
  if (get_thm(comm)->out!=term(op,mn,n)) comm=proof_trans(opened(op,mn,n),comm);
  result=logic_eq_transitive(result,guarded_exact(guard,comm));
  Theorem positive=induction_case_at(cases->positive,n,number,op);
  positive=logic_rewrite(positive,fol_equal(get_thm(positive)->y,eq_value(term(op,n,mn),boolean.False)));
  return logic_eq_transitive(result,positive);
}

static Theorem addition_inverse(void) {
  Symbol op=require_integer_add(state),minus=require_integer_neg(state),z=context.Bvar0;
  prepare_arithmetic("int-add-succ-left");
  prepare_arithmetic("int-add-prev-left");
  prepare_arithmetic("int-add-succ-right");
  prepare_arithmetic("int-add-prev-right");
  Theorem base=proof_congruence(op,proof_refl(boolean.False),exact_arithmetic("int-neg-zero",X,X));
  base=proof_trans(base,exact_arithmetic("int-add-zero-right",boolean.False,boolean.False));
  base=proof_trans(base,normal_zero(to_int));
  Symbol predicate=eq_value(term(op,z,un(minus,z)),boolean.False);
  IntegerInductionCases cases={.fold_op=op};
  cases.positive=natural_induction(predicate,proof_equation(eq_introduce(base)),additive_inverse_positive,op);
  Theorem result=integer_cases(X,predicate,op,induction_positive_case,additive_inverse_negative_case,&cases);
  Theorem left=proof_congruence(op,proof_refl(un(to_int,X)),normalized_unary(minus,X));
  left=proof_trans(left,normalized_argument(op,X,un(minus,X),false));
  return proof_trans(proof_equation(result),proof_congruence(equality_axioms.Eq,left,proof_refl(boolean.False)));
}
