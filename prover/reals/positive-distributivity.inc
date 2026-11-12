/* Specialize the common lower-union distributivity argument. Both unions
 * occur definitionally in their suprema; no separate cut arithmetic is used.
 * Signed algebra then uses this unconditional law and positive parts. */
static Theorem positive_sum_fixed_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol pos=require_real_pos(state),add=require_real_add(state),le=require_real_le(state),zero=boolean.False;
  Symbol pa=unary(pos,a),pb=unary(pos,b),sum=term(add,pa,pb);
  Theorem first=logic_from_truth(boolean.True,positive_nonnegative(a));
  Theorem second=logic_from_truth(boolean.True,positive_nonnegative(b));
  Theorem order=real_sum_monotone(zero,pa,pb,first);
  Theorem start=real_chain(real_exact("real-add-comm",zero,pb),real_exact("real-add-zero",pb,pb));
  start=real_chain(start,real_closed_normalized(pos,b,b));
  order=logic_rewrite(order,proof_congruence(le,start,proof_refl(sum)));
  order=real_use("real-le-transitive",term(boolean.Pair,zero,pb),sum,bool_implications_conjoin(second,order));
  Theorem selected=positive_part_selected(sum,order);
  selected=equal_chain(selected,exact_under(boolean.True,real_closed_normalized(add,pa,pb)));
  return exact_truth(logic_close(selected));
}
static Theorem positive_sum_fixed(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real positive sum fixed by positive part.v1",.arity=3,.equation=true,.derive=positive_sum_fixed_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem positive_real_distributivity(void) {
  proof_profile_enter("positive real distributivity: preparation");
  positive_product_prepare();
  const char *deps[]={"cut-nonnegative-distributive","real-add-valid","real-add-comm","real-add-zero","real-pos-valid","real-le-transitive","real-min-absorption","real-le-min","real-max-comm"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_real_theorem(state,real_challenge(deps[i]));
  proof_profile_leave();
  Symbol pos=require_real_pos(state),add=require_real_add(state),pm=require_real_positive_mul(state),cut=require_real_cut(state),enc=require_real_encode(state),raw=require_real_product_lower_set(state),rawadd=require_real_sum_lower_set(state),le=require_real_le(state);
  Symbol ops[]={pos,add,pm,cut,enc,raw,rawadd,le,require_to_real(state),require_real(state)};FolFold folds[10];
  for(unsigned i=0;i<10;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=Y,pa=unary(pos,a),pb=unary(pos,b),sum=term(add,pa,pb);
  Symbol values[]={a,b,c},cuts[3];Theorem types[3],nonnegative[3];
  for(unsigned i=0;i<3;++i) {
    Symbol p=unary(pos,values[i]);cuts[i]=unary(cut,p);
    types[i]=logic_from_truth(boolean.True,real_fact("real-cut-valid",p,p));
    Theorem bridge=real_chain(comparison_cuts(le,boolean.False,p),proof_congruence(sets.Subset,real_cut_zero(),proof_refl(cuts[i])));
    nonnegative[i]=logic_from_truth(boolean.True,real_chain(positive_nonnegative(values[i]),bridge));
  }
  Theorem facts=bool_implications_conjoin(bool_implications_conjoin(types[0],bool_implications_conjoin(types[1],types[2])),bool_implications_conjoin(nonnegative[0],bool_implications_conjoin(nonnegative[1],nonnegative[2])));
  Theorem law=exact_truth(logic_close(real_use("cut-nonnegative-distributive",term(boolean.Pair,cuts[0],cuts[1]),cuts[2],facts)));
  Theorem sum_cut=real_chain(proof_diagonal_congruence(cut,positive_sum_fixed(a,b)),decoded_sum(pa,pb));
  Theorem left=real_chain(positive_product_definition(c,sum),proof_diagonal_congruence(enc,proof_congruence(raw,proof_refl(cuts[2]),sum_cut)));
  left=real_chain(left,proof_diagonal_congruence(enc,law));
  Theorem right=real_chain(addition_definition(term(pm,c,a),term(pm,c,b)),proof_diagonal_congruence(enc,proof_congruence(rawadd,positive_mul_decoded(c,a),positive_mul_decoded(c,b))));
  Theorem result=eq_introduce(real_chain(left,proof_symm(right)));
  for(int i=9;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
