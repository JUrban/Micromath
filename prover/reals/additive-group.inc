/* Equational consequences of addition and additive inverses. No cut
 * membership or rational arithmetic is reopened in these recipes. */
static Theorem real_closed_normalized_schema(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  theory_require(op==require_real_add(state)||op==require_real_neg(state)||op==require_real_sub(state)||op==require_real_pos(state)||op==require_real_max(state)||op==require_real_min(state)||op==require_real_mul(state),"real operation normalization supported");
  const char *name=op==require_real_add(state)?"real-add-valid":op==require_real_neg(state)?"real-neg-valid":op==require_real_sub(state)?"real-sub-valid":op==require_real_pos(state)?"real-pos-valid":op==require_real_max(state)?"real-max-valid":op==require_real_min(state)?"real-min-valid":"real-mul-valid";
  Symbol value=(op==require_real_neg(state)||op==require_real_pos(state))?unary(op,a):term(op,a,b);
  Theorem typed=logic_from_truth(boolean.True,real_fact(name,a,b));
  return exact_truth(logic_close(real_use("real-normalize",value,value,typed)));
}
static Theorem real_closed_normalized(Symbol op,Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real closed operation normalized.v1",.arity=3,.parameter=op,.equation=true,.derive_for=real_closed_normalized_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem real_add_normalized_first(Symbol a,Symbol b) {
  Symbol op=require_real_add(state),cut=require_real_cut(state),over=require_real_sup_over(state),to=require_to_real(state);
  Theorem t=opened(op,unary(to,a),b);
  Theorem domain=proof_congruence(sets.CartProd,real_cut_normalized(a),proof_refl(unary(cut,b)));
  t=real_chain(t,proof_congruence(over,domain,proof_refl(rational_sum_body())));
  return real_chain(t,proof_symm(opened(op,a,b)));
}
static Theorem real_add_exchange(Symbol a,Symbol b,Symbol c) {
  Symbol add=require_real_add(state);
  Theorem t=real_exact("real-add-assoc",term(boolean.Pair,a,b),c);
  t=real_chain(t,proof_congruence(add,proof_refl(a),real_exact("real-add-comm",b,c)));
  return real_chain(t,proof_symm(real_exact("real-add-assoc",term(boolean.Pair,a,c),b)));
}
/* Given the exact equation a+b=0, derive -a=toReal(b). */
static Theorem real_inverse_from_sum(Symbol a,Symbol b,Theorem zero) {
  Symbol add=require_real_add(state),neg=require_real_neg(state),na=unary(neg,a);
  Theorem t=real_chain(real_exact("real-add-zero",na,na),real_closed_normalized(neg,a,a));
  t=proof_symm(t);
  t=real_chain(t,proof_congruence(add,proof_refl(na),proof_symm(zero)));
  t=real_chain(t,proof_symm(real_exact("real-add-assoc",term(boolean.Pair,na,a),b)));
  Theorem cancel=real_chain(real_exact("real-add-comm",na,a),real_exact("real-add-inverse",a,a));
  t=real_chain(t,proof_congruence(add,cancel,proof_refl(b)));
  t=real_chain(t,real_exact("real-add-comm",boolean.False,b));
  return real_chain(t,real_exact("real-add-zero",b,b));
}
static Theorem real_neg_add_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol add=require_real_add(state),neg=require_real_neg(state),na=unary(neg,a),nb=unary(neg,b),sum=term(add,a,b),v=term(add,na,nb);
  Theorem zero=proof_symm(real_exact("real-add-assoc",term(boolean.Pair,sum,na),nb));
  zero=real_chain(zero,proof_congruence(add,real_add_exchange(a,b,na),proof_refl(nb)));
  zero=real_chain(zero,proof_congruence(add,proof_congruence(add,real_exact("real-add-inverse",a,a),proof_refl(b)),proof_refl(nb)));
  Theorem unit=real_chain(real_exact("real-add-comm",boolean.False,b),real_exact("real-add-zero",b,b));
  zero=real_chain(zero,proof_congruence(add,unit,proof_refl(nb)));
  zero=real_chain(zero,real_add_normalized_first(b,nb));
  zero=real_chain(zero,real_exact("real-add-inverse",b,b));
  return real_chain(real_inverse_from_sum(sum,v,zero),real_closed_normalized(add,na,nb));
}
static Theorem real_neg_add(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real negation distributes over addition.v1",.arity=2,.equation=true,.derive=real_neg_add_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem real_neg_sub_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol add=require_real_add(state),sub=require_real_sub(state),neg=require_real_neg(state),na=unary(neg,a),nb=unary(neg,b);
  Theorem t=proof_diagonal_congruence(neg,opened(sub,a,b));
  t=real_chain(t,real_neg_add(a,nb));
  t=real_chain(t,proof_congruence(add,proof_refl(na),real_negation_involution(b)));
  t=real_chain(t,real_exact("real-add-comm",na,unary(require_to_real(state),b)));
  t=real_chain(t,real_add_normalized_first(b,na));
  return real_chain(t,proof_symm(opened(sub,b,a)));
}
static Theorem real_neg_sub(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real negation reverses subtraction.v1",.arity=2,.equation=true,.derive=real_neg_sub_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static void additive_group_prepare(void) {
  const char *deps[]={"real-add-inverse","real-add-assoc","real-add-comm","real-add-zero","real-add-valid","real-neg-valid","real-normalize","real-encode-cut","real-cut-encode","real-cut-valid","cut-neg-valid"};
  for(unsigned i=0;i<11;++i)require_real_theorem(state,real_challenge(deps[i]));
  Symbol ops[]={require_real_neg(state),require_to_real(state),require_real_cut(state),require_real_encode(state),require_real_add(state),require_real_sub(state),require_real_sum_lower_set(state),require_real_neg_lower_set(state)};
  for(unsigned i=0;i<4;++i)fol_prove_unary(ops[i]);
  for(unsigned i=0;i<8;++i)proof_recipes_add_constructor(ops[i]);
}
static Theorem negation_addition(void) {
  additive_group_prepare();return eq_introduce(real_neg_add(X,Y));
}

/* Four-term interchange and subtraction laws for subsequent ring algebra. */
static Theorem real_add_shuffle_schema(const Symbol *v) {
  Symbol add=require_real_add(state),a=v[0],b=v[1],c=v[2],d=v[3];
  Theorem t=proof_symm(real_exact("real-add-assoc",term(boolean.Pair,term(add,a,b),c),d));
  t=real_chain(t,proof_congruence(add,real_add_exchange(a,b,c),proof_refl(d)));
  return real_chain(t,real_exact("real-add-assoc",term(boolean.Pair,term(add,a,c),b),d));
}
static Theorem real_add_shuffle(Symbol a,Symbol b,Symbol c,Symbol d) {
  const ProofRecipe r={.library=true,.name="real addition four term interchange.v1",.arity=4,.equation=true,.derive_many=real_add_shuffle_schema};
  Symbol args[]={a,b,c,d};return proof_recipe_apply_many(&r,args);
}
static Theorem real_sub_sum_schema(const Symbol *v) {
  Symbol add=require_real_add(state),sub=require_real_sub(state),neg=require_real_neg(state),a=v[0],b=v[1],c=v[2],d=v[3];
  Theorem t=opened(sub,term(add,a,b),term(add,c,d));
  t=real_chain(t,proof_congruence(add,proof_refl(term(add,a,b)),real_neg_add(c,d)));
  t=real_chain(t,real_add_shuffle(a,b,unary(neg,c),unary(neg,d)));
  return real_chain(t,proof_congruence(add,proof_symm(opened(sub,a,c)),proof_symm(opened(sub,b,d))));
}
static Theorem real_sub_sum(Symbol a,Symbol b,Symbol c,Symbol d) {
  const ProofRecipe r={.library=true,.name="real difference of sums.v1",.arity=4,.equation=true,.derive_many=real_sub_sum_schema};
  Symbol args[]={a,b,c,d};return proof_recipe_apply_many(&r,args);
}
static Theorem real_sub_translate_schema(Symbol a,Symbol b,Symbol c) {
  Symbol add=require_real_add(state),sub=require_real_sub(state);
  Theorem t=real_sub_sum(a,c,b,c),zero=real_chain(opened(sub,c,c),real_exact("real-add-inverse",c,c));
  t=real_chain(t,proof_congruence(add,proof_refl(term(sub,a,b)),zero));
  t=real_chain(t,real_exact("real-add-zero",term(sub,a,b),Y));
  return real_chain(t,real_closed_normalized(sub,a,b));
}
static Theorem real_sub_translate(Symbol a,Symbol b,Symbol c) {
  const ProofRecipe r={.library=true,.name="real subtraction translation invariant.v1",.arity=3,.equation=true,.derive=real_sub_translate_schema};
  return proof_recipe_apply(&r,a,b,c);
}
/* Convert a+d=b+c into a-c=b-d, directly through kernel equations. */
static Theorem real_difference_from_balance(Symbol a,Symbol d,Symbol b,Symbol c,Theorem equation) {
  Symbol add=require_real_add(state),sub=require_real_sub(state);
  Theorem t=proof_symm(real_sub_translate(a,c,d));
  t=real_chain(t,proof_congruence(sub,equation,proof_refl(term(add,c,d))));
  t=real_chain(t,proof_congruence(sub,proof_refl(term(add,b,c)),real_exact("real-add-comm",c,d)));
  return real_chain(t,real_sub_translate(b,d,c));
}
static Theorem real_sub_add_tail_schema(Symbol a,Symbol c,Symbol d) {
  Symbol add=require_real_add(state),sub=require_real_sub(state),neg=require_real_neg(state),nc=unary(neg,c);
  Theorem cancel=real_chain(proof_congruence(add,opened(sub,a,c),proof_refl(c)),real_exact("real-add-assoc",term(boolean.Pair,a,nc),c));
  Theorem zero=real_chain(real_exact("real-add-comm",nc,c),real_exact("real-add-inverse",c,c));
  cancel=real_chain(cancel,proof_congruence(add,proof_refl(a),zero));
  cancel=real_chain(cancel,real_exact("real-add-zero",a,Y));
  Theorem t=proof_symm(real_exact("real-add-assoc",term(boolean.Pair,term(sub,a,c),c),d));
  t=real_chain(t,proof_congruence(add,cancel,proof_refl(d)));
  return real_chain(t,real_add_normalized_first(a,d));
}
static Theorem real_sub_add_tail(Symbol a,Symbol c,Symbol d) {
  const ProofRecipe r={.library=true,.name="real restore subtracted summand.v1",.arity=3,.equation=true,.derive=real_sub_add_tail_schema};
  return proof_recipe_apply(&r,a,c,d);
}
/* Convert a-c=b-d into a+d=b+c. No equality predicate is introduced. */
static Theorem real_balance_from_difference(Symbol a,Symbol c,Symbol b,Symbol d,Theorem equation) {
  Symbol add=require_real_add(state),sub=require_real_sub(state);
  Theorem t=proof_symm(real_sub_add_tail(a,c,d));
  t=real_chain(t,proof_congruence(add,equation,proof_refl(term(add,c,d))));
  t=real_chain(t,proof_congruence(add,proof_refl(term(sub,b,d)),real_exact("real-add-comm",c,d)));
  return real_chain(t,real_sub_add_tail(b,d,c));
}
static Theorem real_sub_sub_schema(const Symbol *v) {
  Symbol add=require_real_add(state),sub=require_real_sub(state),a=v[0],b=v[1],c=v[2],d=v[3];
  Theorem t=opened(sub,term(sub,a,b),term(sub,c,d));
  t=real_chain(t,proof_congruence(add,proof_refl(term(sub,a,b)),real_neg_sub(c,d)));
  return real_chain(t,proof_symm(real_sub_sum(a,d,b,c)));
}
static Theorem real_sub_sub(Symbol a,Symbol b,Symbol c,Symbol d) {
  const ProofRecipe r={.library=true,.name="real difference of differences.v1",.arity=4,.equation=true,.derive_many=real_sub_sub_schema};
  Symbol args[]={a,b,c,d};return proof_recipe_apply_many(&r,args);
}
