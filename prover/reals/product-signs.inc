/* Signs are transported through named multiplication laws. The positive
 * product remains opaque while the additive group handles the difference. */
static Theorem positive_mul_double_negative(Symbol a,Symbol b) {
  Symbol pm=require_real_positive_mul(state);
  Theorem t=proof_congruence(pm,real_negation_involution(a),proof_refl(b));
  return real_chain(t,positive_mul_normalized_first(a,b));
}
static Theorem multiplication_negative_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol mul=require_real_mul(state),pm=require_real_positive_mul(state),neg=require_real_neg(state),add=require_real_add(state),sub=require_real_sub(state);
  Symbol na=unary(neg,a),nb=unary(neg,b),A=term(add,term(pm,a,b),term(pm,na,nb)),B=term(add,term(pm,a,nb),term(pm,na,b));
  Theorem first=proof_congruence(add,proof_refl(term(pm,na,b)),positive_mul_double_negative(a,nb));
  first=real_chain(first,real_exact("real-add-comm",term(pm,na,b),term(pm,a,nb)));
  Theorem second=proof_congruence(add,proof_refl(term(pm,na,nb)),positive_mul_double_negative(a,b));
  second=real_chain(second,real_exact("real-add-comm",term(pm,na,nb),term(pm,a,b)));
  Theorem t=real_chain(opened(mul,na,b),proof_congruence(sub,first,second));
  t=real_chain(t,proof_symm(real_neg_sub(A,B)));
  return real_chain(t,proof_diagonal_congruence(neg,proof_symm(opened(mul,a,b))));
}
static Theorem multiplication_negative(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real multiplication negative first.v1",.arity=3,.equation=true,.derive=multiplication_negative_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem multiplication_negative_second_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol neg=require_real_neg(state);
  Theorem t=real_chain(real_exact("real-mul-comm",a,unary(neg,b)),multiplication_negative(b,a));
  return real_chain(t,proof_diagonal_congruence(neg,real_exact("real-mul-comm",b,a)));
}
static Theorem multiplication_negative_second(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real multiplication negative second.v1",.arity=3,.equation=true,.derive=multiplication_negative_second_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem multiplication_normalized_first_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol mul=require_real_mul(state),pm=require_real_positive_mul(state),neg=require_real_neg(state),add=require_real_add(state),sub=require_real_sub(state),to=require_to_real(state),nb=unary(neg,b);
  Theorem first=proof_congruence(add,positive_mul_normalized_first(a,b),proof_congruence(pm,real_neg_normalized(a),proof_refl(nb)));
  Theorem second=proof_congruence(add,positive_mul_normalized_first(a,nb),proof_congruence(pm,real_neg_normalized(a),proof_refl(b)));
  Theorem t=real_chain(opened(mul,unary(to,a),b),proof_congruence(sub,first,second));
  return real_chain(t,proof_symm(opened(mul,a,b)));
}
static Theorem multiplication_normalized_first(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real multiplication normalized first.v1",.arity=3,.equation=true,.derive=multiplication_normalized_first_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem multiplication_normalized_second_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol to=require_to_real(state);
  Theorem t=real_chain(real_exact("real-mul-comm",a,unary(to,b)),multiplication_normalized_first(b,a));
  return real_chain(t,real_exact("real-mul-comm",b,a));
}
static Theorem multiplication_normalized_second(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real multiplication normalized second.v1",.arity=3,.equation=true,.derive=multiplication_normalized_second_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem positive_part_selected(Symbol a,Theorem nonnegative) {
  Symbol pos=require_real_pos(state);
  Theorem selected=real_maximum_selected(boolean.False,a,nonnegative);Symbol g=get_thm(nonnegative)->x;
  Theorem t=real_chain(opened(pos,a,a),real_exact("real-max-comm",a,boolean.False));
  return equal_chain(exact_under(g,t),selected);
}
static Theorem positive_part_idempotent(Symbol a) {
  Symbol pos=require_real_pos(state),p=unary(pos,a);
  Theorem selected=positive_part_selected(p,logic_from_truth(boolean.True,positive_nonnegative(a)));
  Theorem normal=real_use("real-normalize",p,p,logic_from_truth(boolean.True,real_fact("real-pos-valid",a,a)));
  return exact_truth(logic_close(equal_chain(selected,normal)));
}
static Theorem positive_mul_positive_first(Symbol a,Symbol b) {
  Symbol cut=require_real_cut(state),enc=require_real_encode(state),raw=require_real_product_lower_set(state),pos=require_real_pos(state);
  Theorem t=positive_product_definition(unary(pos,a),b);
  t=real_chain(t,proof_diagonal_congruence(enc,proof_congruence(raw,proof_diagonal_congruence(cut,positive_part_idempotent(a)),proof_refl(unary(cut,unary(pos,b))))));
  return real_chain(t,proof_symm(positive_product_definition(a,b)));
}
static Theorem positive_mul_positive_second(Symbol a,Symbol b) {
  Symbol pos=require_real_pos(state);
  Theorem t=real_chain(positive_mul_commutative(a,unary(pos,b)),positive_mul_positive_first(b,a));
  return real_chain(t,positive_mul_commutative(b,a));
}
static Theorem multiplication_positive_parts_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol pos=require_real_pos(state),neg=require_real_neg(state),pm=require_real_positive_mul(state),add=require_real_add(state);
  Symbol pa=unary(pos,a),pb=unary(pos,b),npa=unary(neg,pa),value=term(pm,pa,pb);
  Theorem zero=real_chain(positive_mul_commutative(npa,pb),positive_mul_vanishing(pb,npa,negative_positive_part_zero(a)));
  Theorem t=real_chain(nonnegative_multiplier_form(pa,b),proof_congruence(add,proof_refl(value),proof_diagonal_congruence(neg,zero)));
  t=real_chain(t,proof_congruence(add,proof_refl(value),real_neg_zero()));
  t=real_chain(t,real_exact("real-add-zero",value,value));t=real_chain(t,positive_mul_normalized(pa,pb));
  t=real_chain(t,positive_mul_positive_first(a,pb));return real_chain(t,positive_mul_positive_second(a,b));
}
static Theorem multiplication_positive_parts(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real multiplication of positive parts.v1",.arity=2,.equation=true,.derive=multiplication_positive_parts_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static void multiplication_signs_prepare(void) {
  additive_group_prepare();
  const char *deps[]={"real-mul-comm","real-mul-valid","real-pos-valid","real-neg-rational","real-min-absorption","real-le-min","real-max-comm","real-normalize-idempotent","cut-union-valid"};
  for(unsigned i=0;i<9;++i)require_real_theorem(state,real_challenge(deps[i]));
  Symbol ops[]={require_real_neg(state),require_real_pos(state),require_to_real(state),require_real_cut(state),require_real_encode(state),require_real_mul(state),require_real_positive_mul(state),require_real_add(state),require_real_sub(state),require_real_max(state)};
  for(unsigned i=0;i<5;++i)fol_prove_unary(ops[i]);
  for(unsigned i=0;i<10;++i)proof_recipes_add_constructor(ops[i]);
}
static Theorem multiplication_negation(void) {
  multiplication_signs_prepare();return eq_introduce(multiplication_negative(X,Y));
}
