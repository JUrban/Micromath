/* Ordered-field consequences used by norms. No cut representation is opened. */
static Theorem square_nonnegative_case_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol le=require_real_le(state),zero=boolean.False,g=term(le,zero,a);
  Theorem form=nonnegative_product_form(a,a,logic_assume(g),logic_assume(g));
  Theorem change=fol_object_congruence(form,term(le,ctx_lift(zero),context.Bvar0));
  ThmBody endpoints=real_application(get_thm(change)->y,equality_axioms.Eq);
  Theorem fact=matched(logic_from_truth(g,positive_mul_nonnegative(a,a)),endpoints.y);
  return logic_eq_rewrite(fact,logic_eq_symmetry(change));
}
static Theorem square_nonnegative_case(Symbol a,Theorem nonnegative) {
  const ProofRecipe r={.library=true,.name="real nonnegative square.v1",.arity=3,.derive=square_nonnegative_case_schema};
  Theorem law=proof_recipe_apply(&r,a,Y,Y);
  return bool_implication_transitive(matched(nonnegative,get_thm(law)->x),law);
}
static Theorem square_nonnegative_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol le=require_real_le(state),mul=require_real_mul(state),neg=require_real_neg(state),zero=boolean.False,na=unary(neg,a),square=term(mul,a,a);
  Theorem cases=logic_from_truth(boolean.True,real_fact("real-le-linear",zero,a)),branches[2];
  Symbol g=and(boolean.True,term(le,zero,a));branches[0]=square_nonnegative_case(a,logic_extract(g,term(le,zero,a)));
  g=and(boolean.True,term(le,a,zero));
  Theorem positive=real_negation_order(a,zero,logic_extract(g,term(le,a,zero)));
  positive=logic_rewrite(positive,proof_congruence(le,real_neg_zero(),proof_refl(na)));
  branches[1]=square_nonnegative_case(na,positive);
  Theorem flipped=multiplication_negative(a,na);
  flipped=real_chain(flipped,proof_diagonal_congruence(neg,multiplication_negative_second(a,a)));
  flipped=real_chain(flipped,real_negation_involution(square));
  flipped=real_chain(flipped,real_closed_normalized(mul,a,a));
  branches[1]=logic_rewrite(branches[1],proof_congruence(le,proof_refl(zero),flipped));
  return logic_close(logic_or_cases(cases,branches[0],branches[1]));
}
static Theorem square_nonnegative(Symbol a) {
  const ProofRecipe r={.library=true,.name="real square nonnegative.v1",.arity=3,.equation=true,.derive=square_nonnegative_schema};
  return proof_recipe_apply(&r,a,Y,Y);
}
static Theorem square_positive_part_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol mul=require_real_mul(state),square=term(mul,a,a);
  Theorem t=positive_part_selected(square,logic_from_truth(boolean.True,square_nonnegative(a)));
  t=equal_chain(t,exact_under(boolean.True,real_closed_normalized(mul,a,a)));
  return exact_truth(logic_close(t));
}
Theorem real_square_positive_part(DefinitionState *s,Symbol a) {
  DefinitionState *prior=state;state=s;
  multiplication_signs_prepare();positive_product_prepare();
  const char *deps[]={"real-le-linear","real-mul-neg","real-neg-valid","real-mul-valid"};
  for(unsigned i=0;i<4;++i)require_real_theorem(s,real_challenge(deps[i]));
  Symbol ops[]={require_real_mul(s),require_real_positive_mul(s),require_real_pos(s),require_real_neg(s),require_to_real(s),require_real_le(s),require_real_min(s),require_real_max(s),require_real_cut(s),require_real_encode(s),require_real_add(s),require_real_sub(s)};
  FolFold folds[12];for(unsigned i=0;i<12;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  const ProofRecipe r={.library=true,.name="real square fixed by positive part.v1",.arity=3,.equation=true,.derive=square_positive_part_schema};
  Theorem t=proof_recipe_apply(&r,a,Y,Y);for(int i=11;i>=0;--i)fol_fold_end(folds+i);state=prior;return t;
}
Theorem real_positive_sum_fixed(DefinitionState *s,Symbol a,Symbol b) {
  DefinitionState *prior=state;state=s;
  Theorem t=positive_sum_fixed(a,b);state=prior;return t;
}
static Theorem square_zero_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol mul=require_real_mul(state),inv=require_real_inv(state),to=require_to_real(state),zero=boolean.False,one=boolean.True;
  Symbol square=term(mul,a,a),g=eq_value(square,zero),ta=unary(to,a),iszero=eq_value(ta,zero),ia=unary(inv,a);
  Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(iszero))),branches[2];
  branches[0]=logic_extract(and(g,iszero),iszero);
  Symbol h=and(g,unary(boolean.Not,iszero));
  Theorem product=exact_under(h,real_exact("real-mul-inverse",a,a));
  product=equal_chain(product,selected_under(iszero,zero,one,logic_extract(h,unary(boolean.Not,iszero)),false));
  Theorem evaluated=real_binary_equality(mul,exact_under(h,proof_refl(a)),product);
  evaluated=equal_chain(evaluated,exact_under(h,real_exact("real-mul-one",a,a)));
  Theorem annihilated=fol_object_congruence(logic_extract(h,g),term(mul,context.Bvar0,ctx_lift(ia)));
  Theorem vanishes=real_chain(real_exact("real-mul-comm",zero,ia),real_exact("real-mul-zero",ia,ia));
  annihilated=equal_chain(annihilated,exact_under(h,vanishes));
  Theorem associative=real_exact("real-mul-assoc",term(boolean.Pair,a,a),ia);
  Theorem contradiction=equal_chain(logic_eq_symmetry(evaluated),exact_under(h,proof_symm(associative)));
  contradiction=equal_chain(contradiction,annihilated);
  branches[1]=logic_contradiction(matched(contradiction,iszero),logic_extract(h,unary(boolean.Not,iszero)),iszero);
  return logic_or_cases(cases,branches[0],branches[1]);
}
static Theorem square_zero(Symbol a,Theorem zero) {
  const ProofRecipe r={.library=true,.name="real square zero implies zero.v1",.arity=3,.derive=square_zero_schema};
  Theorem law=proof_recipe_apply(&r,a,Y,Y);
  return bool_implication_transitive(matched(zero,get_thm(law)->x),law);
}
/* The square of the first summand is bounded by the sum of squares. */
static Theorem sum_squares_zero_first_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol mul=require_real_mul(state),add=require_real_add(state),le=require_real_le(state),zero=boolean.False;
  Symbol aa=term(mul,a,a),bb=term(mul,b,b),sum=term(add,aa,bb),g=eq_value(sum,zero);
  Theorem lower=logic_from_truth(g,square_nonnegative(a)),other=logic_from_truth(g,square_nonnegative(b));
  Theorem upper=real_sum_monotone(zero,bb,aa,other);
  Theorem begin=real_chain(real_exact("real-add-comm",zero,aa),real_exact("real-add-zero",aa,aa));
  begin=real_chain(begin,real_closed_normalized(mul,a,a));
  upper=logic_rewrite(upper,proof_congruence(le,begin,real_exact("real-add-comm",bb,aa)));
  Theorem change=fol_object_congruence(logic_assume(g),term(le,ctx_lift(aa),context.Bvar0));
  ThmBody ends=real_application(get_thm(change)->y,equality_axioms.Eq);
  upper=logic_eq_rewrite(matched(upper,ends.x),change);
  Theorem equal=logic_rewrite(bool_implications_conjoin(upper,lower),real_exact("real-le-antisymmetric",aa,zero));
  Theorem bridge=proof_congruence(equality_axioms.Eq,real_closed_normalized(mul,a,a),real_zero_normalized());
  return square_zero(a,logic_rewrite(equal,bridge));
}
Theorem real_sum_squares_zero_first(DefinitionState *s,Symbol a,Symbol b) {
  DefinitionState *prior=state;state=s;
  real_square_positive_part(s,a);
  const char *deps[]={"real-mul-inverse","real-mul-one","real-le-antisymmetric"};
  for(unsigned i=0;i<3;++i)require_real_theorem(s,real_challenge(deps[i]));
  Symbol ops[]={require_real_mul(s),require_real_inv(s),require_real_pos(s),require_real_neg(s),require_to_real(s),require_real_le(s),require_real_add(s)};
  FolFold folds[7];for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  const ProofRecipe r={.library=true,.name="real sum of squares zero first.v1",.arity=3,.derive=sum_squares_zero_first_schema};
  Theorem t=proof_recipe_apply(&r,a,b,Y);for(int i=6;i>=0;--i)fol_fold_end(folds+i);
  state=prior;return t;
}
