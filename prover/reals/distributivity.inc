/* Extend positive distributivity by additive-group algebra. Positive-part
 * decomposition supplies a balanced sum; applying the positive theorem and
 * cancelling proves the signed result without any further sign cases. */
static Theorem real_positive_balance_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol pos=require_real_pos(state),neg=require_real_neg(state),add=require_real_add(state);
  Symbol pa=unary(pos,a),pb=unary(pos,b),na=unary(pos,unary(neg,a)),nb=unary(pos,unary(neg,b));
  Symbol sum=term(add,a,b),ps=unary(pos,sum),ns=unary(pos,unary(neg,sum)),p=term(add,pa,pb),n=term(add,na,nb);
  Theorem first=real_chain(real_exact("real-positive-decomposition",sum,Y),real_closed_normalized(add,a,b));
  Theorem second=real_sub_sum(pa,pb,na,nb);
  second=real_chain(second,proof_congruence(add,real_exact("real-positive-decomposition",a,Y),real_exact("real-positive-decomposition",b,Y)));
  second=real_chain(second,real_add_normalized_first(a,unary(require_to_real(state),b)));
  second=real_chain(second,real_exact("real-add-comm",a,unary(require_to_real(state),b)));
  second=real_chain(second,real_add_normalized_first(b,a));second=real_chain(second,real_exact("real-add-comm",b,a));
  return real_balance_from_difference(ps,ns,p,n,real_chain(first,proof_symm(second)));
}
static Theorem real_positive_balance(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real positive parts balance addition.v1",.arity=3,.equation=true,.derive=real_positive_balance_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem positive_three_sum_schema(const Symbol *v) {
  Symbol c=v[0],a=v[1],b=v[2],d=v[3],pm=require_real_positive_mul(state),add=require_real_add(state),pos=require_real_pos(state);
  Symbol sum=term(add,unary(pos,b),unary(pos,d));
  Theorem input=proof_congruence(add,proof_refl(unary(pos,a)),proof_symm(positive_sum_fixed(b,d)));
  Theorem t=proof_congruence(pm,proof_refl(c),input);
  t=real_chain(t,real_exact("real-positive-distributive",term(boolean.Pair,a,sum),c));
  return real_chain(t,proof_congruence(add,proof_refl(term(pm,c,a)),real_exact("real-positive-distributive",term(boolean.Pair,b,d),c)));
}
static Theorem positive_three_sum(Symbol c,Symbol a,Symbol b,Symbol d) {
  const ProofRecipe r={.library=true,.name="real positive multiplication three summands.v1",.arity=4,.equation=true,.derive_many=positive_three_sum_schema};
  Symbol args[]={c,a,b,d};return proof_recipe_apply_many(&r,args);
}
static Theorem positive_multiplier_difference_schema(Symbol c,Symbol a,Symbol unused) {
  (void)unused;Symbol pos=require_real_pos(state),neg=require_real_neg(state),add=require_real_add(state),sub=require_real_sub(state),pm=require_real_positive_mul(state);
  Symbol pc=unary(pos,c),na=unary(neg,a);
  Theorem t=real_chain(real_exact("real-mul-comm",pc,a),nonnegative_multiplier_form(a,c));
  Theorem first=real_chain(positive_mul_positive_second(a,c),positive_mul_commutative(a,c));
  Theorem second=real_chain(positive_mul_positive_second(na,c),positive_mul_commutative(na,c));
  t=real_chain(t,proof_congruence(add,first,proof_diagonal_congruence(neg,second)));
  return real_chain(t,proof_symm(opened(sub,term(pm,c,a),term(pm,c,na))));
}
static Theorem positive_multiplier_difference(Symbol c,Symbol a) {
  const ProofRecipe r={.library=true,.name="real positive multiplier difference.v1",.arity=3,.equation=true,.derive=positive_multiplier_difference_schema};
  return proof_recipe_apply(&r,c,a,Y);
}
static Theorem nonnegative_multiplier_add_schema(Symbol c,Symbol a,Symbol b) {
  Symbol add=require_real_add(state),neg=require_real_neg(state),pos=require_real_pos(state),pm=require_real_positive_mul(state);
  Symbol sum=term(add,a,b),na=unary(neg,a),nb=unary(neg,b),ns=unary(neg,sum);
  Symbol fa=term(pm,c,a),fb=term(pm,c,b),fna=term(pm,c,na),fnb=term(pm,c,nb),fs=term(pm,c,sum),fns=term(pm,c,ns);
  Theorem balance=proof_congruence(pm,proof_refl(c),real_positive_balance(a,b));
  Theorem right=proof_congruence(pm,proof_refl(c),real_exact("real-add-comm",term(add,unary(pos,a),unary(pos,b)),unary(pos,ns)));
  right=real_chain(right,positive_three_sum(c,ns,a,b));right=real_chain(right,real_exact("real-add-comm",fns,term(add,fa,fb)));
  balance=real_chain(real_chain(proof_symm(positive_three_sum(c,sum,na,nb)),balance),right);
  Theorem t=real_difference_from_balance(fs,term(add,fna,fnb),term(add,fa,fb),fns,balance);
  t=real_chain(t,real_sub_sum(fa,fb,fna,fnb));
  t=real_chain(positive_multiplier_difference(c,sum),t);
  t=real_chain(t,proof_congruence(add,proof_symm(positive_multiplier_difference(c,a)),proof_symm(positive_multiplier_difference(c,b))));
  return t;
}
static const ProofRecipe nonnegative_multiplier_add_recipe={.library=true,.name="real nonnegative multiplier additive.v1",.arity=3,.equation=true,.derive=nonnegative_multiplier_add_schema};
static Theorem nonnegative_multiplier_add(Symbol c,Symbol a,Symbol b) {
  return proof_recipe_apply(&nonnegative_multiplier_add_recipe,c,a,b);
}
static Theorem signed_multiplier_difference_schema(Symbol c,Symbol a,Symbol unused) {
  (void)unused;Symbol mul=require_real_mul(state),pm=require_real_positive_mul(state),sub=require_real_sub(state),neg=require_real_neg(state);
  Symbol nc=unary(neg,c),na=unary(neg,a);
  Theorem t=proof_congruence(sub,positive_multiplier_difference(c,a),positive_multiplier_difference(nc,a));
  t=real_chain(t,real_sub_sub(term(pm,c,a),term(pm,c,na),term(pm,nc,a),term(pm,nc,na)));
  return real_chain(opened(mul,c,a),proof_symm(t));
}
static const ProofRecipe signed_multiplier_difference_recipe={.library=true,.name="real signed multiplier difference.v1",.arity=3,.equation=true,.derive=signed_multiplier_difference_schema};
static Theorem signed_multiplier_difference(Symbol c,Symbol a) {
  return proof_recipe_apply(&signed_multiplier_difference_recipe,c,a,Y);
}
static Theorem multiplication_distributive(void) {
  proof_profile_enter("signed distributivity: reusable preparation");
  multiplication_signs_prepare();
  const char *deps[]={"real-positive-distributive","real-positive-decomposition","real-sub-valid","real-neg-add"};
  for(unsigned i=0;i<4;++i)require_real_theorem(state,real_challenge(deps[i]));
  proof_profile_leave();
  Symbol mul=require_real_mul(state),add=require_real_add(state),sub=require_real_sub(state),pos=require_real_pos(state),neg=require_real_neg(state);
  Symbol ops[]={mul,add,sub,pos,neg,require_real_positive_mul(state),require_to_real(state)};FolFold folds[7];
  for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  proof_profile_enter("signed distributivity: algebraic lemmas");
  proof_recipe_library_template(&signed_multiplier_difference_recipe);
  proof_recipe_library_template(&nonnegative_multiplier_add_recipe);
  proof_profile_leave();
  proof_profile_enter("signed distributivity: final application");
  Symbol c=unary(boolean.P0,X),a=unary(boolean.P1,X),b=Y,nc=unary(neg,c),pc=unary(pos,c),pnc=unary(pos,nc);
  Theorem t=signed_multiplier_difference(c,term(add,a,b));
  t=real_chain(t,proof_congruence(sub,nonnegative_multiplier_add(c,a,b),nonnegative_multiplier_add(nc,a,b)));
  t=real_chain(t,real_sub_sum(term(mul,pc,a),term(mul,pc,b),term(mul,pnc,a),term(mul,pnc,b)));
  t=real_chain(t,proof_congruence(add,proof_symm(signed_multiplier_difference(c,a)),proof_symm(signed_multiplier_difference(c,b))));
  Theorem result=eq_introduce(t);
  proof_profile_leave();
  for(int i=6;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
