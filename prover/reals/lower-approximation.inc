/* Real lower-approximation rules. Only their derivations refer to raw cut
 * validity, representation injectivity, and result normalization. Arithmetic
 * proofs consume these saved rules directly. */
static Theorem real_neg_lower_schema(Symbol z,Symbol x,Symbol unused) {
  (void)unused;
  Theorem t=proof_congruence(sets.In,proof_refl(z),decoded_neg(x));
  return real_chain(t,neg_member(z,unary(require_real_cut(state),x)));
}
static const ProofRecipe real_neg_lower_recipe={.library=true,.name="real negation lower approximations.v2",.arity=2,.equation=true,.derive=real_neg_lower_schema};
static Theorem real_neg_lower(Symbol z,Symbol x) {
  return proof_recipe_apply(&real_neg_lower_recipe,z,x,Y);
}

/* The real-facing forms discharge cut validity once, in the library, rather
 * than adding it to every local arithmetic hypothesis. */
static Theorem real_lower_upper_schema(Symbol x,Symbol a,Symbol b) {
  Symbol d=unary(require_real_cut(state),x);
  Symbol outside=and(unary(require_rational(state),b),unary(boolean.Not,real_lower(b,x)));
  Symbol g=and(real_lower(a,x),outside);
  return cut_upper(d,a,b,logic_from_truth(g,real_fact("real-cut-valid",x,x)),
                   logic_and_left(logic_assume(g)),logic_and_right(logic_assume(g)));
}
static const ProofRecipe real_lower_upper_recipe={.library=true,.name="real lower exterior bound.v1",.arity=3,.derive=real_lower_upper_schema};
static Theorem real_lower_upper(Symbol x,Symbol a,Symbol b,Theorem member,Theorem outside) {
  Theorem law=proof_recipe_apply(&real_lower_upper_recipe,x,a,b);
  return bool_implication_transitive(matched(bool_implications_conjoin(member,outside),get_thm(law)->x),law);
}
static Theorem real_lower_step_schema(Symbol x,Symbol e,Symbol unused) {
  (void)unused;
  Symbol g=term(require_rational_less(state),boolean.False,e);
  return real_use("cut-step-boundary",unary(require_real_cut(state),x),e,
    bool_implications_conjoin(logic_from_truth(g,real_fact("real-cut-valid",x,x)),logic_assume(g)));
}
static const ProofRecipe real_lower_step_recipe={.library=true,.name="real rational grid crossing.v1",.arity=2,.derive=real_lower_step_schema};
static Theorem real_lower_step(Symbol x,Symbol e,Theorem positive) {
  Theorem law=proof_recipe_apply(&real_lower_step_recipe,x,e,Y);
  return bool_implication_transitive(matched(positive,get_thm(law)->x),law);
}

/* Extensionality in the result type of an arithmetic operator. The two
 * subset proofs conclude the actual real equality in one rewrite. Closure,
 * zero normalization and representation injectivity belong to this template,
 * not to callers. Both addition and multiplication can use the same builder. */
static Theorem real_closed_zero_from_bounds_schema(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol value=term(op,a,b),cut=unary(require_real_cut(state),value);
  Symbol zero=boolean.False,c0=unary(require_rational_cut(state),zero);
  Theorem t=set_extensionality(cut,c0);
  t=real_chain(t,proof_congruence(equality_axioms.Eq,proof_refl(cut),proof_symm(real_cut_zero())));
  t=real_chain(t,real_exact("real-cut-injective",value,zero));
  return real_chain(t,proof_congruence(equality_axioms.Eq,real_closed_normalized(op,a,b),real_zero_normalized()));
}
static ProofRecipe real_closed_zero_recipe(Symbol op) {
  return (ProofRecipe){.library=true,.name="real closed operation zero extensionality.v1",.arity=2,.parameter=op,.equation=true,.derive_for=real_closed_zero_from_bounds_schema};
}
static Theorem real_closed_zero_from_bounds(Symbol op,Symbol a,Symbol b) {
  ProofRecipe r=real_closed_zero_recipe(op);return proof_recipe_apply(&r,a,b,Y);
}
static void real_inverse_interfaces(void) {
  proof_recipe_library_template(&real_lower_upper_recipe);
  proof_recipe_library_template(&real_lower_step_recipe);
  ProofRecipe r=real_closed_zero_recipe(require_real_add(state));
  proof_recipe_library_template(&r);
  /* These two membership interfaces are reusable by every real argument. */
  proof_recipe_library_template(&real_sum_lower_recipe);
  proof_recipe_library_template(&real_neg_lower_recipe);
}

static Theorem real_lower_rational_schema(Symbol x,Symbol a,Symbol unused) {
  (void)unused;Symbol g=real_lower(a,x);
  return cut_member_rational(unary(require_real_cut(state),x),a,
    logic_from_truth(g,real_fact("real-cut-valid",x,x)),logic_assume(g));
}
static const ProofRecipe real_lower_rational_recipe={.library=true,.name="real lower rational.v1",.arity=2,.derive=real_lower_rational_schema};
static Theorem real_lower_rational(Symbol x,Symbol a,Theorem member) {
  Theorem law=proof_recipe_apply(&real_lower_rational_recipe,x,a,Y);
  return bool_implication_transitive(matched(member,get_thm(law)->x),law);
}
static Theorem real_lower_downward_schema(Symbol x,Symbol a,Symbol b) {
  Symbol g=and(real_lower(a,x),and(unary(require_rational(state),b),term(require_rational_less(state),b,a)));
  return cut_lower(unary(require_real_cut(state),x),a,b,
    logic_from_truth(g,real_fact("real-cut-valid",x,x)),logic_extract(g,real_lower(a,x)),
    logic_extract(g,unary(require_rational(state),b)),logic_extract(g,term(require_rational_less(state),b,a)));
}
static const ProofRecipe real_lower_downward_recipe={.library=true,.name="real lower downward closure.v1",.arity=3,.derive=real_lower_downward_schema};
static Theorem real_lower_downward(Symbol x,Symbol a,Symbol b,Theorem member,Theorem rational,Theorem below) {
  Theorem law=proof_recipe_apply(&real_lower_downward_recipe,x,a,b);
  Theorem facts=bool_implications_conjoin(member,bool_implications_conjoin(rational,below));
  return bool_implication_transitive(matched(facts,get_thm(law)->x),law);
}
static Theorem real_lower_above_schema(Symbol x,Symbol a,Symbol unused) {
  (void)unused;Symbol g=real_lower(a,x);
  Theorem typed=logic_from_truth(g,real_fact("real-cut-valid",x,x));
  Theorem law=fol_all_eliminate(cut_property(typed,4),a);
  return logic_apply(law,matched(logic_assume(g),real_application(get_thm(law)->y,boolean.Impl).x));
}
static const ProofRecipe real_lower_above_recipe={.library=true,.name="real lower no greatest element.v1",.arity=2,.derive=real_lower_above_schema};
static Theorem real_lower_above(Symbol x,Symbol a,Theorem member) {
  Theorem law=proof_recipe_apply(&real_lower_above_recipe,x,a,Y);
  return bool_implication_transitive(matched(member,get_thm(law)->x),law);
}
/* Compare a closed arithmetic result to any real-normalized input. */
static Theorem real_closed_bounds_schema(Symbol op,Symbol a,Symbol b,Symbol c) {
  Symbol value=term(op,a,b),cut=require_real_cut(state);
  Theorem t=set_extensionality(unary(cut,value),unary(cut,c));
  t=real_chain(t,real_exact("real-cut-injective",value,c));
  return real_chain(t,proof_congruence(equality_axioms.Eq,real_closed_normalized(op,a,b),proof_refl(unary(require_to_real(state),c))));
}
static ProofRecipe real_closed_bounds_recipe(Symbol op) {
  return (ProofRecipe){.library=true,.name="real closed operation extensionality.v1",.arity=3,.parameter=op,.equation=true,.derive_for=real_closed_bounds_schema};
}
static Theorem real_closed_from_bounds(Symbol op,Symbol a,Symbol b,Symbol c) {
  ProofRecipe r=real_closed_bounds_recipe(op);return proof_recipe_apply(&r,a,b,c);
}
static void real_zero_interfaces(void) {
  proof_recipe_library_template(&real_lower_rational_recipe);
  proof_recipe_library_template(&real_lower_downward_recipe);
  proof_recipe_library_template(&real_lower_above_recipe);
  ProofRecipe r=real_closed_bounds_recipe(require_real_add(state));proof_recipe_library_template(&r);
  proof_recipe_library_template(&real_sum_lower_recipe);
}

/* Equality of two results of the same closed binary operation. Each argument
 * tuple is packed only for the generic lemma; the arithmetic proof keeps its
 * original result nodes throughout. */
static Theorem real_closed_equal_schema(Symbol op,Symbol left,Symbol right,Symbol unused) {
  (void)unused;
  Symbol a=unary(boolean.P0,left),b=unary(boolean.P1,left),c=unary(boolean.P0,right),d=unary(boolean.P1,right);
  Theorem t=real_exact("real-cut-injective",term(op,a,b),term(op,c,d));
  return real_chain(t,proof_congruence(equality_axioms.Eq,real_closed_normalized(op,a,b),real_closed_normalized(op,c,d)));
}
static ProofRecipe real_closed_equal_recipe(Symbol op) {
  return (ProofRecipe){.library=true,.name="real closed operation equality.v1",.arity=2,.parameter=op,.equation=true,.derive_for=real_closed_equal_schema};
}
static Theorem real_closed_equal(Symbol op,Symbol a,Symbol b,Symbol c,Symbol d) {
  ProofRecipe r=real_closed_equal_recipe(op);return proof_recipe_apply(&r,term(boolean.Pair,a,b),term(boolean.Pair,c,d),Y);
}
static void real_associative_interfaces(void) {
  ProofRecipe r=real_closed_equal_recipe(require_real_add(state));proof_recipe_library_template(&r);
  proof_recipe_library_template(&real_sum_lower_recipe);
}
