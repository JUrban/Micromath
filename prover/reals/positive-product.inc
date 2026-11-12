/* Shared boundary and approximation laws for positive multiplication.
 * Arithmetic proofs use these without representation transport. */
static Theorem product_nonnegative_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol c0=unary(require_rational_cut(state),boolean.False),p=term(require_real_product_lower_set(state),a,b);
  Symbol z=set_subset_witness(c0,p),g=set_in(z,c0);
  Theorem parts=logic_rewrite(logic_assume(g),cut_member(z,boolean.False));
  Theorem member=product_negative_intro(z,a,b,logic_and_left(parts),logic_and_right(parts));
  return logic_close(set_subset_intro(c0,p,logic_from_truth(boolean.True,proof_equation(member))));
}
static Theorem product_nonnegative(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real product lower set nonnegative.v1",.arity=2,.derive=product_nonnegative_schema};
  return proof_equation(proof_recipe_apply(&r,a,b,Y));
}
static Theorem positive_mul_decoded_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol cut=require_real_cut(state),pos=require_real_pos(state),raw=require_real_product_lower_set(state);
  Symbol ca=unary(cut,unary(pos,a)),cb=unary(cut,unary(pos,b)),p=term(raw,ca,cb);
  const ProofRecipe valid={.library=true,.name="real product lower set validity.v1",.arity=2,.derive=product_valid_schema};
  Theorem law=proof_recipe_apply(&valid,ca,cb,Y);
  Theorem types=bool_implications_conjoin(logic_from_truth(boolean.True,real_fact("real-cut-valid",unary(pos,a),unary(pos,a))),
    logic_from_truth(boolean.True,real_fact("real-cut-valid",unary(pos,b),unary(pos,b))));
  Theorem typed=bool_implication_transitive(matched(types,get_thm(law)->x),law);
  Theorem decoded=exact_truth(logic_close(real_use("real-cut-encode",p,p,typed)));
  return real_chain(proof_diagonal_congruence(cut,positive_product_definition(a,b)),decoded);
}
static Theorem positive_mul_decoded(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real positive product decoded.v2",.arity=3,.equation=true,.derive=positive_mul_decoded_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem positive_mul_nonnegative_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol cut=require_real_cut(state),pos=require_real_pos(state),op=require_real_positive_mul(state),le=require_real_le(state);
  Symbol ca=unary(cut,unary(pos,a)),cb=unary(cut,unary(pos,b));
  Theorem t=comparison_cuts(le,boolean.False,term(op,a,b));
  t=real_chain(t,proof_congruence(sets.Subset,real_cut_zero(),positive_mul_decoded(a,b)));
  return real_chain(product_nonnegative(ca,cb),proof_symm(t));
}
static Theorem positive_mul_nonnegative(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real positive product nonnegative.v1",.arity=2,.derive=positive_mul_nonnegative_schema};
  return proof_equation(proof_recipe_apply(&r,a,b,Y));
}
static Theorem positive_mul_normalized_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol op=require_real_positive_mul(state),sup=require_real_sup(state),value=term(op,a,b);
  Theorem definition=opened(op,a,b);ThmBody body=real_application(get_thm(definition)->f,sup);
  Theorem typed=real_chain(proof_diagonal_congruence(require_real(state),definition),proof_symm(proof_equation(real_fact("real-sup-valid",body.x,body.x))));
  typed=logic_from_truth(boolean.True,proof_symm(typed));
  return exact_truth(logic_close(real_use("real-normalize",value,value,typed)));
}
static Theorem positive_mul_normalized(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real positive product normalized.v2",.arity=2,.equation=true,.derive=positive_mul_normalized_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem positive_mul_fixed_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol op=require_real_positive_mul(state),pos=require_real_pos(state),value=term(op,a,b);
  Theorem selected=real_maximum_selected(boolean.False,value,logic_from_truth(boolean.True,positive_mul_nonnegative(a,b)));
  Theorem t=real_chain(opened(pos,value,value),real_exact("real-max-comm",value,boolean.False));
  t=real_chain(t,exact_truth(logic_close(selected)));
  return real_chain(t,positive_mul_normalized(a,b));
}
static Theorem positive_mul_fixed(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real positive product fixed by positive part.v1",.arity=2,.equation=true,.derive=positive_mul_fixed_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static void positive_product_prepare(void) {
  const char *deps[]={"real-cut-valid","cut-positive-mul-valid","real-cut-encode","real-encode-valid","real-normalize","real-encode-cut","real-max-comm"};
  for(unsigned i=0;i<7;++i)require_real_theorem(state,real_challenge(deps[i]));
  Symbol ops[]={require_real_cut(state),require_real_pos(state),require_real_encode(state),require_dedekind_cut(state),require_real(state),require_to_real(state),require_rational_cut(state),require_real_positive_mul(state),require_real_product_lower_set(state),require_real_le(state)};
  for(unsigned i=0;i<7;++i)fol_prove_unary(ops[i]);
  for(unsigned i=0;i<10;++i)proof_recipes_add_constructor(ops[i]);
}

/* Positive-part lower approximations compose under positive multiplication.
 * Observe pos(x) uniformly, including intermediate product results. */
static Symbol positive_region(Symbol x) {
  return unary(require_real_cut(state),unary(require_real_pos(state),x));
}
static Symbol positive_lower(Symbol z,Symbol x) {return set_in(z,positive_region(x));}
static Theorem positive_product_observed_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  return proof_diagonal_congruence(require_real_cut(state),positive_mul_fixed(a,b));
}
static Theorem positive_product_observed(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real positive product observed.v1",.arity=2,.equation=true,.derive=positive_product_observed_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem positive_product_lower_schema(Symbol z,Symbol a,Symbol b) {
  Theorem decoded=real_chain(positive_product_observed(a,b),positive_mul_decoded(a,b));
  Theorem t=proof_congruence(sets.In,proof_refl(z),decoded);
  return real_chain(t,product_member(z,positive_region(a),positive_region(b)));
}
static const ProofRecipe positive_product_lower_recipe={.library=true,.name="real positive product lower approximations.v1",.arity=3,.equation=true,.derive=positive_product_lower_schema};
static Theorem positive_product_lower(Symbol z,Symbol a,Symbol b) {
  return proof_recipe_apply(&positive_product_lower_recipe,z,a,b);
}
static Theorem positive_product_negative_intro(Symbol z,Symbol a,Symbol b,Theorem rational,Theorem negative) {
  return product_membership_negative_intro(positive_product_lower(z,a,b),rational,negative);
}
static Theorem positive_product_positive_intro(Symbol z,Symbol a,Symbol b,ProductWitness w,Theorem rational,Theorem below) {
  return product_membership_positive_intro(positive_product_lower(z,a,b),w,rational,below);
}
static Theorem positive_product_equal_schema(Symbol left,Symbol right,Symbol unused) {
  (void)unused;Symbol op=require_real_positive_mul(state);
  Symbol a=unary(boolean.P0,left),b=unary(boolean.P1,left),c=unary(boolean.P0,right),d=unary(boolean.P1,right);
  Theorem t=proof_congruence(equality_axioms.Eq,positive_product_observed(a,b),positive_product_observed(c,d));
  t=real_chain(t,real_exact("real-cut-injective",term(op,a,b),term(op,c,d)));
  return real_chain(t,proof_congruence(equality_axioms.Eq,positive_mul_normalized(a,b),positive_mul_normalized(c,d)));
}
static const ProofRecipe positive_product_equal_recipe={.library=true,.name="real positive product extensionality.v1",.arity=2,.equation=true,.derive=positive_product_equal_schema};

