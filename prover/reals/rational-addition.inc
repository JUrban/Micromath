/* Rational compatibility is proved in the real interface. The raw cut
 * challenge below is an adapter for clients that still use cut arithmetic. */
static Theorem real_rational_lower_schema(Symbol z,Symbol a,Symbol unused) {
  (void)unused;
  Theorem t=proof_congruence(sets.In,proof_refl(z),decode_rational(a));
  return real_chain(t,cut_member(z,a));
}
static const ProofRecipe real_rational_lower_recipe={.library=true,.name="real rational lower membership.v1",.arity=2,.equation=true,.derive=real_rational_lower_schema};
static Theorem real_rational_lower(Symbol z,Symbol a) {
  return proof_recipe_apply(&real_rational_lower_recipe,z,a,Y);
}
static Theorem real_rational_sum_equal_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol add=require_real_add(state),to=require_to_rat(state),ratadd=require_rational_add(state);
  Symbol ta=unary(to,a),tb=unary(to,b),value=term(add,ta,tb),q=term(ratadd,a,b),tq=unary(to,q);
  Symbol cut=unary(require_real_cut(state),value);
  Theorem t=proof_congruence(equality_axioms.Eq,proof_refl(cut),proof_symm(decode_rational(q)));
  t=real_chain(t,real_exact("real-cut-injective",value,tq));
  Theorem normalized=exact_truth(logic_close(real_use("real-normalize",tq,tq,
    logic_from_truth(boolean.True,real_fact("real-rational",q,q)))));
  normalized=real_chain(normalized,rational_operation_normalized(state,ratadd,a,b));
  return real_chain(t,proof_congruence(equality_axioms.Eq,real_closed_normalized(add,ta,tb),normalized));
}
static const ProofRecipe real_rational_sum_equal_recipe={.library=true,.name="real rational sum extensionality.v1",.arity=2,.equation=true,.derive=real_rational_sum_equal_schema};
static Theorem real_rational_sum_member(Symbol z,void *data) {
  Symbol *args=data,a=args[0],b=args[1],cut=require_rational_cut(state),op=require_real_add(state);
  Symbol add=require_rational_add(state);
  Symbol ta=unary(require_to_rat(state),a),tb=unary(require_to_rat(state),b),sum=term(add,a,b);
  Symbol left=real_lower(z,term(op,ta,tb)),right=set_in(z,unary(cut,sum));
  SumWitness w=real_sum_lower_eliminate(z,ta,tb,logic_assume(left));
  Theorem ma=logic_rewrite(w.first,real_rational_lower(w.a,a)),mb=logic_rewrite(w.second,real_rational_lower(w.b,b));
  Theorem weak=rat_use("rat-less-le",w.b,b,logic_and_right(mb));
  Theorem bound=rat_use("rat-less-add",term(boolean.Pair,w.a,a),term(boolean.Pair,w.b,b),
    bool_implications_conjoin(logic_and_right(ma),weak));
  Theorem below=rat_use("rat-less-transitive",term(boolean.Pair,z,term(add,w.a,w.b)),sum,
    bool_implications_conjoin(w.below,bound));
  Theorem forward=logic_rewrite_reverse(bool_implications_conjoin(w.rational,below),cut_member(z,sum));

  Theorem parts=logic_rewrite(logic_assume(right),cut_member(z,sum));
  RationalSumApproximation w2=rational_sum_approximate(state,a,b,z,logic_and_right(parts));
  ma=logic_rewrite_reverse(bool_implications_conjoin(w2.rational_first,w2.first_bound),real_rational_lower(w2.first,a));
  mb=logic_rewrite_reverse(bool_implications_conjoin(w2.rational_second,w2.second_bound),real_rational_lower(w2.second,b));
  Theorem backward=real_sum_lower_introduce(z,ta,tb,w2.first,w2.second,logic_and_left(parts),ma,mb,w2.below);
  return bool_implies_antisymm(forward,backward);
}
static Theorem real_addition_rational(void) {
  const char *deps[]={"rat-less-add","rat-less-le","rat-less-transitive","rat-midpoint-between","rat-midpoint-closed","rat-less-translate","rat-sub-add","rat-add-closed","rat-add-comm"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_rational_theorem(state,rational_challenge(deps[i]));
  const char *rdeps[]={"real-cut-valid","real-cut-encode","real-cut-injective","real-add-valid","real-rational","real-normalize","cut-add-valid","rational-cut-valid","real-encode-rational"};
  for(unsigned i=0;i<sizeof(rdeps)/sizeof(*rdeps);++i)require_real_theorem(state,real_challenge(rdeps[i]));
  Symbol op=require_real_add(state),cut=require_real_cut(state),rc=require_rational_cut(state),to=require_to_rat(state),add=require_rational_add(state);
  Symbol ops[]={op,cut,rc,to,add,require_rational_less(state),require_rational_midpoint(state),require_rational_sub(state)};
  FolFold folds[8];for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  proof_profile_enter("real rational addition: interface preparation");
  proof_recipe_library_template(&real_sum_lower_recipe);
  proof_recipe_library_template(&real_rational_lower_recipe);
  proof_recipe_library_template(&real_rational_sum_equal_recipe);
  proof_profile_leave();
  proof_profile_enter("real rational addition: argument");
  Symbol args[]={X,Y},left=term(op,unary(to,X),unary(to,Y)),right=term(add,X,Y);
  Theorem t=set_equal_membership_fact(unary(cut,left),unary(rc,right),real_rational_sum_member,args);
  t=real_chain(t,proof_recipe_apply(&real_rational_sum_equal_recipe,X,Y,Y));
  proof_profile_leave();
  for(int i=7;i>=0;--i)fol_fold_end(folds+i);
  return t;
}
static Theorem real_cut_addition_rational(void) {
  Symbol raw=require_real_sum_lower_set(state),cut=require_real_cut(state),to=require_to_rat(state),add=require_rational_add(state);
  Symbol a=unary(to,X),b=unary(to,Y),sum=term(add,X,Y);
  Theorem law=real_exact("real-add-rational",X,Y);
  Theorem t=proof_symm(proof_congruence(raw,decode_rational(X),decode_rational(Y)));
  t=real_chain(t,proof_symm(decoded_sum(a,b)));
  t=real_chain(t,proof_diagonal_congruence(cut,law));
  t=real_chain(t,proof_diagonal_congruence(cut,proof_symm(rational_operation_normalized(state,add,X,Y))));
  return eq_introduce(real_chain(t,decode_rational(sum)));
}
