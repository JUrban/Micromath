static Theorem rational_integer_constant(Symbol value) {
  Symbol integer=un(require_integer(state),value);
  if(value==boolean.False) return arithmetic_fact("int-zero",value,value,integer);
  theory_require(value==boolean.True,"rational unit constant");
  Symbol natural=un(require_natural(state),value);
  Theorem positive=logic_from_truth(boolean.True,rational_one_positive());
  positive=matched(positive,and(natural,un(boolean.Not,eq_value(value,boolean.False))));
  Theorem law=arithmetic_fact("int-natural",value,value,term(boolean.Impl,natural,integer));
  return logic_close(use(proof_as_application(law,boolean.Impl,natural,integer),logic_and_left(positive)));
}
static Theorem rational_constant(Symbol value) {
  return bool_apply_implication(rational_rule("rational-integer",value,value),rational_integer_constant(value));
}
static Theorem rational_constant_normal(Symbol value) {
  return positive_exact(logic_close(rational_canonical_fixed(logic_from_truth(boolean.True,rational_constant(value)))));
}
static Theorem rational_constant_totalized(Symbol value) {
  return positive_exact(bool_apply_implication(rational_rule("to-rat-integer",value,value),rational_integer_constant(value)));
}
static Theorem rational_arithmetic_exact(const char *name,Symbol a,Symbol b,Symbol left,Symbol right) {
  return positive_exact(arithmetic_fact(name,a,b,eq_value(left,right)));
}
static Theorem rational_denominator_integer(Theorem valid) {
  Theorem positive=logic_and_right(rational_components(valid));
  Symbol d=app(get_thm(positive)->y,require_positive_natural(state)).x;
  Symbol natural=un(require_natural(state),d),integer=un(require_integer(state),d);
  Theorem number=logic_and_left(matched(positive,and(natural,un(boolean.Not,eq_value(d,boolean.False)))));
  Theorem law=arithmetic_fact("int-natural",d,d,term(boolean.Impl,natural,integer));
  return use(proof_as_application(law,boolean.Impl,natural,integer),number);
}
static Theorem rational_unit(bool multiply) {
  Symbol to=require_to_rat(state),a=un(to,X),b=multiply?boolean.True:boolean.False;
  Symbol raw=multiply?require_rational_pair_mul(state):require_rational_pair_add(state);
  Symbol op=multiply?require_rational_mul(state):require_rational_add(state);
  Symbol normal=require_rational_normalize(state),mul=require_integer_mul(state),add=require_integer_add(state);
  Symbol num=require_rational_numerator(state),den=require_rational_denominator(state),n=un(num,a),d=un(den,a);
  Theorem canonical=rational_totalized(X),valid=rational_canonical_valid(canonical);
  Theorem ni=positive_exact(logic_close(rational_integer_identity(logic_and_left(rational_components(valid)))));
  Theorem di=positive_exact(logic_close(rational_integer_identity(rational_denominator_integer(valid))));
  Theorem data=rational_integer_data(logic_from_truth(boolean.True,rational_integer_constant(b)));
  Theorem nb=positive_exact(logic_close(logic_and_left(logic_and_right(data))));
  Theorem db=positive_exact(logic_close(logic_and_right(logic_and_right(data))));
  Theorem rules[6]={nb,db,proof_trans(rational_product_one(n),ni),proof_trans(rational_product_one(d),di)};
  size_t count=4;
  if(!multiply) {
    rules[count++]=rational_arithmetic_exact("int-mul-zero-left",d,d,term(mul,boolean.False,d),boolean.False);
    rules[count++]=proof_trans(rational_arithmetic_exact("int-add-zero-right",n,n,term(add,n,boolean.False),un(require_to_int(state),n)),ni);
  }
  Theorem calculation=opened(raw,a,b);
  calculation=proof_trans(calculation,rational_rewrite(get_thm(calculation)->f,count,rules));
  Theorem roundtrip=positive_exact(logic_close(use(rational_rule("rat-pair-roundtrip",a,a),valid)));
  calculation=proof_trans(calculation,roundtrip);
  calculation=proof_congruence(normal,calculation,calculation);
  calculation=proof_trans(calculation,positive_exact(logic_close(rational_canonical_fixed(canonical))));
  Theorem result=opened(op,X,b),constant=rational_constant_totalized(b);
  result=proof_trans(result,rational_rewrite(get_thm(result)->f,1,&constant));
  return eq_introduce(proof_trans(result,calculation));
}
static Theorem rational_inverse_zero(void) {
  Symbol zero=boolean.False,raw=require_rational_pair_inv(state),normal=require_rational_normalize(state);
  Theorem data=rational_integer_data(logic_from_truth(boolean.True,rational_integer_constant(zero)));
  Theorem numerator=positive_exact(logic_close(logic_and_left(logic_and_right(data))));
  Theorem definition=opened(raw,zero,zero);
  definition=proof_trans(definition,rational_rewrite(get_thm(definition)->f,1,&numerator));
  ThmBody branch=app(get_thm(definition)->f,conditional.Ite),values=app(branch.y,boolean.Pair);
  Theorem condition=proof_equation_symm(eq_reflexive(zero));
  Theorem selected=ite_rewrite(condition,proof_refl(values.x),proof_refl(values.y));
  selected=proof_trans(selected,ite_true(values.x,values.y));
  definition=proof_trans(definition,selected);
  definition=proof_congruence(normal,definition,definition);
  definition=proof_trans(definition,rational_constant_normal(zero));
  Theorem result=opened(require_rational_inv(state),zero,zero),total=rational_constant_totalized(zero);
  result=proof_trans(result,rational_rewrite(get_thm(result)->f,1,&total));
  return eq_introduce(proof_trans(result,definition));
}
/* A zero numerator represents zero at every positive denominator. */
static Theorem rational_zero_numerator(Theorem valid,Theorem numerator) {
  Symbol value=app(get_thm(valid)->y,require_rational_pair_valid(state)).x;
  Symbol den=require_rational_denominator(state),mul=require_integer_mul(state);
  Symbol zero=boolean.False,guard=get_thm(valid)->x;
  Theorem zd=rational_integer_data(logic_from_truth(guard,rational_integer_constant(zero)));
  Theorem zero_num=logic_and_left(logic_and_right(zd));
  Theorem left=arithmetic_congruence_first(state,mul,numerator,un(den,zero));
  left=logic_eq_transitive(left,guarded_exact(guard,rational_arithmetic_exact("int-mul-zero-left",un(den,zero),Y,term(mul,zero,un(den,zero)),zero)));
  Theorem right=arithmetic_congruence_first(state,mul,zero_num,un(den,value));
  right=logic_eq_transitive(right,guarded_exact(guard,rational_arithmetic_exact("int-mul-zero-left",un(den,value),Y,term(mul,zero,un(den,value)),zero)));
  Theorem equivalent=bool_implications_conjoin(bool_implications_conjoin(valid,logic_and_left(zd)),logic_eq_transitive(left,logic_eq_symmetry(right)));
  equivalent=matched(equivalent,term(require_rational_equivalent(state),value,zero));
  Theorem equality=use(rational_rule("rat-normalize-unique",value,zero),equivalent);
  return logic_eq_transitive(equality,guarded_exact(guard,rational_constant_normal(zero)));
}
static Theorem rational_multiply_zero(void) {
  Symbol a=un(require_to_rat(state),X),zero=boolean.False,mul=require_integer_mul(state);
  Theorem zv=logic_and_left(rational_integer_data(logic_from_truth(boolean.True,rational_integer_constant(zero))));
  RawFraction product=rational_raw(false,a,zero,rational_canonical_valid(rational_totalized(X)),zv);
  Theorem zd=rational_integer_data(logic_from_truth(boolean.True,rational_integer_constant(zero)));
  Theorem nz=positive_exact(logic_close(logic_and_left(logic_and_right(zd))));
  Theorem factors=proof_congruence(mul,proof_refl(un(require_rational_numerator(state),a)),nz);
  factors=proof_trans(factors,rational_arithmetic_exact("int-mul-zero",un(require_rational_numerator(state),a),Y,get_thm(factors)->f,zero));
  Theorem numerator=logic_eq_transitive(product.num,guarded_exact(boolean.True,factors));
  Theorem result=positive_exact(logic_close(rational_zero_numerator(product.valid,numerator)));
  Theorem expanded=opened(require_rational_mul(state),X,zero),total=rational_constant_totalized(zero);
  expanded=proof_trans(expanded,rational_rewrite(get_thm(expanded)->f,1,&total));
  return eq_introduce(proof_trans(expanded,result));
}
static Theorem rational_divide_zero(void) {
  Theorem expanded=opened(require_rational_div(state),X,boolean.False);
  Theorem inverse=rational_exact("rat-inv-zero",X,Y);
  expanded=proof_trans(expanded,rational_rewrite(get_thm(expanded)->f,1,&inverse));
  return eq_introduce(proof_trans(expanded,rational_exact("rat-mul-zero",X,Y)));
}
