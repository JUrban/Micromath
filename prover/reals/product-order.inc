/* Monotonicity is enough for multiplication to preserve min. The signed
 * product is a difference of two positive products; no distributivity or
 * case split on the sign of the compared operands is needed. */
static Theorem positive_product_order_schema(Symbol left,Symbol right,Symbol unused) {
  (void)unused;Symbol op=require_real_positive_mul(state),le=require_real_le(state);
  Symbol a=unary(boolean.P0,left),b=unary(boolean.P1,left),c=unary(boolean.P0,right),d=unary(boolean.P1,right);
  Theorem t=comparison_cuts(le,term(op,a,b),term(op,c,d));
  return real_chain(t,proof_congruence(sets.Subset,proof_symm(positive_product_observed(a,b)),proof_symm(positive_product_observed(c,d))));
}
static const ProofRecipe positive_product_order_recipe={.library=true,.name="real positive product order.v1",.arity=2,.equation=true,.derive=positive_product_order_schema};
static Theorem positive_mul_monotone_schema(Symbol a,Symbol b,Symbol c) {
  Symbol op=require_real_positive_mul(state),ac=term(op,a,c),bc=term(op,b,c),g=term(require_real_le(state),a,b);
  Symbol left=positive_region(ac),right=positive_region(bc),z=set_subset_witness(left,right),h=and(g,set_in(z,left));
  Theorem parts=logic_rewrite(logic_extract(h,set_in(z,left)),positive_product_lower(z,a,c));
  Theorem cases=logic_and_right(parts),rational=logic_and_left(parts),branches[2];
  ThmBody either=real_application(get_thm(cases)->y,boolean.Or);Symbol local=and(h,either.x);
  branches[0]=positive_product_negative_intro(z,b,c,logic_weaken(local,rational),logic_extract(local,either.x));
  local=and(h,either.y);ProductWitness w=product_witness(logic_extract(local,either.y));
  Theorem inclusion=positive_part_inclusion(a,b,logic_extract(local,g));
  inclusion=bool_implication_transitive(inclusion,set_subset_eliminate(w.a,positive_region(a),positive_region(b)));
  w.first=logic_apply(inclusion,w.first);
  branches[1]=positive_product_positive_intro(z,b,c,w,logic_weaken(local,rational),w.below);
  Theorem subset=set_subset_intro(left,right,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Theorem law=proof_recipe_apply(&positive_product_order_recipe,term(boolean.Pair,a,c),term(boolean.Pair,b,c),Y);
  return logic_rewrite_reverse(subset,law);
}
static Theorem positive_mul_monotone(Symbol a,Symbol b,Symbol c,Theorem order) {
  const ProofRecipe r={.library=true,.name="real positive product monotone.v1",.arity=3,.derive=positive_mul_monotone_schema};
  Theorem law=proof_recipe_apply(&r,a,b,c);
  return bool_implication_transitive(matched(order,get_thm(law)->x),law);
}
static Theorem nonnegative_multiplier_form_schema(Symbol x,Symbol c,Symbol unused) {
  (void)unused;Symbol pos=require_real_pos(state),neg=require_real_neg(state),add=require_real_add(state),sub=require_real_sub(state),mul=require_real_mul(state),pm=require_real_positive_mul(state);
  Symbol p=unary(pos,c),np=unary(neg,p),nx=unary(neg,x),a=term(pm,x,p),b=term(pm,nx,p);
  Theorem vanishes=negative_positive_part_zero(c);
  Theorem first=proof_congruence(add,proof_refl(a),positive_mul_vanishing(nx,np,vanishes));
  first=real_chain(first,real_exact("real-add-zero",a,a));first=real_chain(first,positive_mul_normalized(x,p));
  Theorem second=proof_congruence(add,positive_mul_vanishing(x,np,vanishes),proof_refl(b));
  second=real_chain(second,real_exact("real-add-comm",boolean.False,b));
  second=real_chain(second,real_exact("real-add-zero",b,b));second=real_chain(second,positive_mul_normalized(nx,p));
  Theorem t=real_chain(opened(mul,x,p),proof_congruence(sub,first,second));
  return real_chain(t,opened(sub,a,b));
}
static Theorem nonnegative_multiplier_form(Symbol x,Symbol c) {
  const ProofRecipe r={.library=true,.name="real nonnegative multiplier difference.v1",.arity=2,.equation=true,.derive=nonnegative_multiplier_form_schema};
  return proof_recipe_apply(&r,x,c,Y);
}
static Theorem nonnegative_multiplier_monotone_schema(Symbol a,Symbol b,Symbol c) {
  Symbol pm=require_real_positive_mul(state),pos=require_real_pos(state),neg=require_real_neg(state),le=require_real_le(state),add=require_real_add(state),g=term(le,a,b);
  Symbol p=unary(pos,c),na=unary(neg,a),nb=unary(neg,b),u=term(pm,a,p),v=term(pm,b,p),s=unary(neg,term(pm,na,p)),t=unary(neg,term(pm,nb,p));
  Theorem first=positive_mul_monotone(a,b,p,logic_assume(g));
  Theorem second=real_negation_order(a,b,logic_assume(g));
  second=positive_mul_monotone(nb,na,p,second);second=real_negation_order(term(pm,nb,p),term(pm,na,p),second);
  first=real_sum_monotone(u,v,s,first);second=real_sum_monotone(s,t,v,second);
  second=logic_rewrite(second,proof_congruence(le,real_exact("real-add-comm",s,v),real_exact("real-add-comm",t,v)));
  Theorem result=real_use("real-le-transitive",term(boolean.Pair,term(add,u,s),term(add,v,s)),term(add,v,t),bool_implications_conjoin(first,second));
  return logic_rewrite_reverse(result,proof_congruence(le,nonnegative_multiplier_form(a,c),nonnegative_multiplier_form(b,c)));
}
static Theorem nonnegative_multiplier_monotone(Symbol a,Symbol b,Symbol c,Theorem order) {
  const ProofRecipe r={.library=true,.name="real nonnegative multiplication monotone.v1",.arity=3,.derive=nonnegative_multiplier_monotone_schema};
  Theorem law=proof_recipe_apply(&r,a,b,c);return bool_implication_transitive(matched(order,get_thm(law)->x),law);
}
static Theorem positive_mul_normalized_first_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol raw=require_real_product_lower_set(state),to=require_to_real(state),cut=require_real_cut(state),pos=require_real_pos(state),enc=require_real_encode(state);
  Theorem input=proof_diagonal_congruence(cut,positive_part_normalized(a));
  Theorem t=real_chain(positive_product_definition(unary(to,a),b),proof_diagonal_congruence(enc,proof_congruence(raw,input,proof_refl(unary(cut,unary(pos,b))))));
  return real_chain(t,proof_symm(positive_product_definition(a,b)));
}
static Theorem positive_mul_normalized_first(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real positive product normalized first.v1",.arity=3,.equation=true,.derive=positive_mul_normalized_first_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem nonnegative_multiplier_normalized(Symbol a,Symbol c) {
  Symbol to=require_to_real(state),pm=require_real_positive_mul(state),neg=require_real_neg(state),add=require_real_add(state),p=unary(require_real_pos(state),c);
  Theorem second=proof_congruence(pm,real_neg_normalized(a),proof_refl(p));
  Theorem t=real_chain(nonnegative_multiplier_form(unary(to,a),c),proof_congruence(add,positive_mul_normalized_first(a,p),proof_diagonal_congruence(neg,second)));
  return real_chain(t,proof_symm(nonnegative_multiplier_form(a,c)));
}
static Theorem minimum_nonnegative_multiply(void) {
  positive_product_prepare();
  const char *deps[]={"real-le-min","real-mul-valid","real-min-comm","real-le-transitive","real-le-linear","real-max-comm","cut-union-valid","cut-add-valid","cut-neg-valid","real-add-comm","real-add-zero","real-neg-rational","real-min-absorption","real-encode-cut","real-cut-encode","real-neg-valid"};
  for(unsigned i=0;i<16;++i)require_real_theorem(state,real_challenge(deps[i]));
  Symbol min=require_real_min(state),mul=require_real_mul(state),pos=require_real_pos(state),le=require_real_le(state);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=Y,p=unary(pos,c),ap=term(mul,a,p),bp=term(mul,b,p);
  Symbol ops[]={require_real_neg(state),pos,require_to_real(state),require_real_cut(state),require_real_encode(state),require_dedekind_cut(state),min,mul,le,require_real_add(state),require_real_sub(state),require_real_positive_mul(state),require_real_product_lower_set(state),require_real_sum_lower_set(state),require_real_neg_lower_set(state),require_real_max(state)};
  for(unsigned i=0;i<6;++i)fol_prove_unary(ops[i]);
  FolFold folds[16];for(unsigned i=0;i<16;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem cases=logic_from_truth(boolean.True,real_fact("real-le-linear",a,b)),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol small=i?b:a,large=i?a:b,order=term(le,small,large),g=and(boolean.True,order),sp=term(mul,small,p),lp=term(mul,large,p);
    Theorem input=logic_extract(g,order),scaled=nonnegative_multiplier_monotone(small,large,c,input);
    Theorem left=logic_rewrite(scaled,real_exact("real-le-min",sp,lp));
    if(i)left=equal_chain(exact_under(g,real_exact("real-min-comm",ap,bp)),left);
    Theorem typed=logic_from_truth(g,real_fact("real-mul-valid",small,p));
    left=equal_chain(left,real_use("real-normalize",sp,sp,typed));
    Theorem selected=logic_rewrite(input,real_exact("real-le-min",small,large));
    if(i)selected=equal_chain(exact_under(g,real_exact("real-min-comm",a,b)),selected);
    Theorem right=fol_object_congruence(selected,term(mul,context.Bvar0,ctx_lift(p)));
    right=equal_chain(right,exact_under(g,nonnegative_multiplier_normalized(small,c)));
    branches[i]=equal_chain(left,logic_eq_symmetry(right));
  }
  Theorem result=logic_close(logic_or_cases(cases,branches[0],branches[1]));
  for(int i=15;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
