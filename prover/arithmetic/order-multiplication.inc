/* min(x,0)=0 implies N(x)=P(x), hence N(x) is natural. */
static Theorem natural_from_min_zero(Symbol x,Theorem value) {
  Symbol add=require_integer_add(state),min=require_integer_min(state),p=un(to_nat,x),m=term(min,x,boolean.False),i=un(to_int,x),guard=get_thm(value)->x;
  Theorem zero=normal_zero(to_int,integer,int_zero());
  value=logic_eq_transitive(value,guarded_exact(guard,zero));
  Theorem rearrange=lattice_equal(term(add,m,p),i,0,NULL);
  Theorem result=logic_eq_transitive(guarded_exact(guard,proof_symm(rearrange)),argument_first(add,value,p));
  result=logic_eq_transitive(result,guarded_exact(guard,group_equal(term(add,boolean.False,p),p)));
  Theorem number=logic_from_truth(guard,align(arith_law("to-nat-closed",x,x),un(nat,p)));
  return logic_eq_rewrite(number,logic_eq_symmetry(named_congruence(nat,result)));
}
/* Compatibility comes from positive-part scaling and the min definition.
 * Strict positivity uses derived monotonicity and additive translation. */

static Theorem positive_natural(void) {
  Symbol less=require_integer_less(state),i=un(to_int,X),p=term(less,boolean.False,X),e=eq_value(i,boolean.False),local=and(p,e);
  Theorem selected=minimum_selected(boolean.False,X,logic_assume(p),true);
  selected=logic_eq_transitive(guarded_exact(p,minimum_law("int-min-comm",X,boolean.False)),selected);
  Theorem number=natural_from_min_zero(X,selected);
  Theorem same=less_equal_argument(X,boolean.False,boolean.False,logic_eq_transitive(logic_extract(local,e),guarded_exact(local,proof_symm(normal_zero(to_int,integer,int_zero())))),true);
  Theorem zero=logic_eq_rewrite(logic_extract(local,p),same);
  Theorem denied=logic_from_truth(local,proof_equation(arith_law("int-less-irreflexive",boolean.False,boolean.False)));
  Theorem impossible=logic_contradiction(zero,denied,boolean.False);
  Theorem notzero=logic_curry(impossible);
  Theorem end=proof_trans(opened(boolean.Impl,e,boolean.False),bool_or_false(neg(e)));
  notzero=logic_rewrite(notzero,end);
  return bool_implications_conjoin(number,notzero);
}
static Theorem max_zero_natural(void) {
  Theorem value=maximum_zero_positive(X);
  Theorem number=align(arith_law("to-nat-closed",X,X),un(nat,un(to_nat,X)));
  return proof_trans(number,proof_congruence(nat,proof_symm(value),proof_symm(value)));
}

static Theorem natural_mul_monotone(void) {
  Symbol mul=require_integer_mul(state),min=require_integer_min(state),a=boolean.P0,b=boolean.P1,n=Y;
  Symbol compared=neg(term(require_integer_less(state),b,a)),guard=and(un(nat,n),compared);
  Theorem normalized=bool_implication_transitive(logic_extract(guard,un(nat,n)),normalize_case(to_nat,nat,n,true));
  Theorem left=binary_congruence(min,argument_second(mul,normalized,b),argument_second(mul,normalized,a));
  Theorem right=argument_second(mul,normalized,term(min,b,a));
  Theorem result=logic_eq_transitive(logic_eq_symmetry(left),guarded_exact(guard,minimum_product(b,a,n)));
  result=logic_eq_transitive(result,right);
  Theorem premise=logic_rewrite(logic_extract(guard,compared),nonstrict_definition(b,a));
  result=logic_eq_transitive(result,argument_first(mul,premise,n));
  result=logic_eq_transitive(result,guarded_exact(guard,normalized_argument(mul,a,n,false)));
  result=logic_eq_transitive(result,guarded_exact(guard,proof_symm(known_integer_normalized(term(mul,a,n)))));
  return logic_rewrite_reverse(result,nonstrict_definition(term(mul,b,n),term(mul,a,n)));
}
static Theorem natural_mul_monotone_at(Symbol a,Symbol b,Theorem number,Theorem compared) {
  Symbol n=app(get_thm(number)->y,nat).x;
  Theorem law=arith_law("int-mul-natural-monotone",term(boolean.Pair,a,b),n);
  ThmBody implication=app(get_thm(law)->f,boolean.Impl);
  return bool_implication_transitive(bool_implications_conjoin(number,compared),proof_as_application(law,boolean.Impl,implication.x,implication.y));
}

static Theorem min_mul_nonnegative(void) {
  Symbol min=require_integer_min(state),mul=require_integer_mul(state),a=boolean.P0,b=boolean.P1;
  Theorem multiplier=maximum_zero_positive(Y);
  Theorem first=proof_congruence(mul,proof_refl(a),multiplier),second=proof_congruence(mul,proof_refl(b),multiplier);
  Theorem result=proof_congruence(min,first,second);
  result=proof_trans(result,minimum_product(a,b,Y));
  Theorem right=proof_congruence(mul,proof_refl(term(min,a,b)),multiplier);
  return eq_introduce(proof_trans(result,proof_symm(right)));
}

/* x*n is nonnegative by the min-based monotonicity theorem. Translation
 * gives x*n < x*n+x, hence the latter is positive. No new induction. */
static Theorem positive_natural_mul(void) {
  Symbol mul=require_integer_mul(state),less=require_integer_less(state),add=require_integer_add(state);
  Symbol p=term(less,boolean.False,X),guard=and(un(nat,Y),p),old=term(mul,X,Y),sum=term(add,old,X),target=term(less,boolean.False,sum),local=and(guard,neg(target));
  Theorem number=logic_extract(local,un(nat,Y));
  Theorem asym=less_pair_law("int-less-asymmetric",boolean.False,X);
  asym=proof_trans(asym,bool_not_and(p,term(less,X,boolean.False)));
  asym=proof_trans(asym,proof_symm(opened(boolean.Impl,p,neg(term(less,X,boolean.False)))));
  asym=proof_as_application(asym,boolean.Impl,p,neg(term(less,X,boolean.False)));
  Theorem nonnegative=bool_implication_transitive(logic_extract(local,p),asym);
  nonnegative=natural_mul_monotone_at(boolean.False,X,number,nonnegative);
  Theorem zero=proof_congruence(less,proof_refl(old),exact_arithmetic("int-mul-zero-left",Y,Y));
  nonnegative=logic_rewrite(nonnegative,proof_congruence(boolean.Not,zero,zero));
  Theorem denied=less_chain(nonnegative,logic_extract(local,neg(target)),true);
  Theorem shift=less_translate_at(boolean.False,X,old);
  Theorem endpoints=proof_congruence(less,proof_trans(exact_arithmetic("int-add-zero-left",old,old),known_integer_normalized(old)),sum_commute(X,old));
  Theorem increasing=logic_rewrite(logic_rewrite_reverse(logic_extract(local,p),shift),endpoints);
  Theorem impossible=logic_contradiction(increasing,denied,boolean.False);
  Theorem end=proof_trans(opened(boolean.Impl,neg(target),boolean.False),bool_or_false(neg(neg(target))));
  end=proof_trans(end,proof_equation_symm(proof_instantiate(boolean.involution,target,Y)));
  Theorem result=logic_rewrite(logic_curry(impossible),end);
  Theorem step=signed_mul_natural_step(X,logic_extract(guard,un(nat,Y)));
  return logic_eq_rewrite(result,logic_eq_symmetry(argument_second(less,step,boolean.False)));
}
static Theorem positive_mul(void) {
  Symbol mul=require_integer_mul(state),less=require_integer_less(state),succ=require_successor(state);
  Symbol px=term(less,boolean.False,X),py=term(less,boolean.False,Y),guard=and(px,py),iy=un(to_int,Y),n=set_bigunion(iy);
  Theorem natural=arith_law("int-positive-natural",Y,Y);
  natural=proof_as_application(natural,boolean.Impl,py,and(un(nat,iy),neg(eq_value(iy,boolean.False))));
  natural=bool_implication_transitive(logic_extract(guard,py),natural);
  Theorem predecessor=set_law("nat-predecessor",iy,iy);
  predecessor=proof_as_application(predecessor,boolean.Impl,get_thm(natural)->y,and(un(nat,n),eq_value(un(succ,n),iy)));
  predecessor=bool_implication_transitive(natural,predecessor);
  Theorem law=arith_law("int-positive-natural-mul-successor",X,n);
  Symbol positive=term(less,boolean.False,term(mul,X,un(succ,n)));
  law=proof_as_application(law,boolean.Impl,and(un(nat,n),px),positive);
  Theorem result=bool_implication_transitive(bool_implications_conjoin(logic_and_left(predecessor),logic_extract(guard,px)),law);
  Theorem value=argument_second(mul,logic_and_right(predecessor),X);
  value=logic_eq_transitive(value,guarded_exact(guard,normalized_argument(mul,X,Y,true)));
  return logic_eq_rewrite(result,argument_second(less,value,boolean.False));
}

/* A value that is not negative has a natural normal form. */
static Theorem nonnegative_natural(void) {
  Symbol p=neg(term(require_integer_less(state),X,boolean.False));
  return natural_from_min_zero(X,minimum_selected(X,boolean.False,logic_assume(p),false));
}
static Theorem mul_nonnegative_monotone(bool left) {
  Symbol less=require_integer_less(state),mul=require_integer_mul(state),a=boolean.P0,b=boolean.P1;
  Symbol compared=neg(term(less,b,a)),nonnegative=neg(term(less,Y,boolean.False)),guard=and(compared,nonnegative),iy=un(to_int,Y);
  Theorem number=arith_law("int-nonnegative-natural",Y,Y);
  number=proof_as_application(number,boolean.Impl,nonnegative,un(nat,iy));
  number=bool_implication_transitive(logic_extract(guard,nonnegative),number);
  Theorem result=natural_mul_monotone_at(a,b,number,logic_extract(guard,compared));
  Theorem normalization=proof_congruence(less,normalized_argument(mul,b,Y,true),normalized_argument(mul,a,Y,true));
  normalization=proof_congruence(boolean.Not,normalization,normalization);
  result=logic_rewrite(result,normalization);
  if (left) {
    Theorem commuted=proof_congruence(less,product_commute(b,Y),product_commute(a,Y));
    result=logic_rewrite(result,proof_congruence(boolean.Not,commuted,commuted));
  }
  return result;
}
static Theorem difference_comparison(Symbol a,Symbol b) {
  Symbol less=require_integer_less(state),minus=require_integer_neg(state);
  Theorem translated=proof_symm(less_translate_at(a,b,un(minus,a)));
  Theorem zero=exact_arithmetic("int-add-neg",a,a);
  return proof_trans(translated,proof_congruence(less,zero,proof_refl(term(require_integer_add(state),b,un(minus,a)))));
}
static Theorem mul_positive_monotone(bool left) {
  Symbol less=require_integer_less(state),mul=require_integer_mul(state),add=require_integer_add(state),minus=require_integer_neg(state);
  Symbol a=boolean.P0,b=boolean.P1,c=Y,ab=term(less,a,b),positive=term(less,boolean.False,c),guard=and(ab,positive);
  Symbol diff=term(add,b,un(minus,a)),product=term(mul,diff,c),ma=term(mul,a,c),mb=term(mul,b,c);
  Theorem first=logic_rewrite(logic_extract(guard,ab),difference_comparison(a,b));
  Theorem law=arith_law("int-positive-mul",diff,c),product_fold=proof_symm(opened(mul,diff,c));
  law=proof_trans(law,simplify(get_thm(law)->f,1,&product_fold));
  law=proof_as_application(law,boolean.Impl,and(term(less,boolean.False,diff),positive),term(less,boolean.False,product));
  Theorem result=bool_implication_transitive(bool_implications_conjoin(first,logic_extract(guard,positive)),law);
  Theorem distributed=exact_arithmetic("int-mul-add-left",term(boolean.Pair,b,un(minus,a)),c);
  Theorem sign=exact_arithmetic("int-mul-neg-left",a,c),fold=proof_symm(opened(mul,a,c));
  sign=proof_trans(sign,simplify(get_thm(sign)->f,1,&fold));
  distributed=proof_trans(distributed,proof_congruence(add,proof_refl(mb),sign));
  result=logic_rewrite(result,proof_congruence(less,proof_refl(boolean.False),distributed));
  result=logic_rewrite_reverse(result,difference_comparison(ma,mb));
  if (left) result=logic_rewrite(result,proof_congruence(less,product_commute(a,c),product_commute(b,c)));
  return result;
}
/* Strict multiplication preserves both branches of linear comparison.
 * Equal products rule out both strict branches, leaving normalized equality. */
static Theorem mul_cancel_positive_case(Symbol a,Symbol b,Symbol d,Symbol guard,bool reverse,Symbol target) {
  Symbol less=require_integer_less(state),mul=require_integer_mul(state);
  Symbol first=reverse?b:a,second=reverse?a:b;
  Symbol compared=term(less,first,second),positive=term(less,boolean.False,d);
  Symbol first_product=term(mul,first,d),second_product=term(mul,second,d);
  Symbol product_less=term(less,first_product,second_product);
  Theorem assumptions=bool_implications_conjoin(logic_extract(guard,compared),logic_extract(guard,positive));
  Theorem monotone=align(arith_law("int-less-mul-positive",term(boolean.Pair,first,second),d),
    term(boolean.Impl,and(compared,positive),product_less));
  monotone=proof_as_application(monotone,boolean.Impl,and(compared,positive),product_less);
  Theorem strict=bool_implication_transitive(assumptions,monotone);
  Theorem equal=logic_extract(guard,eq_value(term(mul,a,d),term(mul,b,d)));
  if (!reverse) equal=logic_eq_symmetry(equal);
  Theorem rewritten=logic_eq_rewrite(strict,argument_second(less,equal,first_product));
  Theorem denied=logic_from_truth(guard,align(arith_law("int-less-irreflexive",first_product,first_product),
    unary(boolean.Not,term(less,first_product,first_product))));
  return logic_contradiction(rewritten,denied,target);
}
static Theorem mul_cancel_positive(void) {
  Symbol a=boolean.P0,b=boolean.P1,d=Y,less=require_integer_less(state),mul=require_integer_mul(state);
  Symbol ab=term(less,a,b),ba=term(less,b,a),pa=term(mul,a,d),pb=term(mul,b,d);
  Symbol positive=term(less,boolean.False,d),equal=eq_value(pa,pb),guard=and(positive,equal);
  Symbol middle=eq_value(un(to_int,a),un(to_int,b)),tail=term(boolean.Or,middle,ba);
  Theorem comparison=align(arith_law("int-less-comparison",a,b),term(boolean.Or,ab,tail));
  comparison=logic_from_truth(guard,comparison);
  Symbol tail_guard=and(guard,tail),first_guard=and(guard,ab);
  Symbol middle_guard=and(tail_guard,middle),last_guard=and(tail_guard,ba);
  Theorem tail_proof=logic_or_cases(logic_extract(tail_guard,tail),
    logic_extract(middle_guard,middle),
    mul_cancel_positive_case(a,b,d,last_guard,true,middle));
  Theorem result=logic_or_cases(comparison,
    mul_cancel_positive_case(a,b,d,first_guard,false,middle),tail_proof);
  return result;
}
