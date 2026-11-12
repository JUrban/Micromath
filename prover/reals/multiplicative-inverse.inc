/* Only the positive case crosses the cut encoding boundary. The remaining
 * cases reuse that theorem through normalization and sign equations. */
static Theorem nonnegative_product_form_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol mul=require_real_mul(state),le=require_real_le(state),zero=boolean.False;
  Symbol g=and(term(le,zero,a),term(le,zero,b));
  Theorem selected=real_binary_equality(mul,positive_part_selected(a,logic_and_left(logic_assume(g))),positive_part_selected(b,logic_and_right(logic_assume(g))));
  Theorem normalized=real_chain(multiplication_normalized_first(a,unary(require_to_real(state),b)),multiplication_normalized_second(a,b));
  selected=equal_chain(selected,exact_under(g,normalized));
  Theorem result=equal_chain(logic_eq_symmetry(selected),exact_under(g,multiplication_positive_parts(a,b)));
  return result;
}
static Theorem nonnegative_product_form(Symbol a,Symbol b,Theorem first,Theorem second) {
  const ProofRecipe r={.library=true,.name="real nonnegative product form.v1",.arity=2,.derive=nonnegative_product_form_schema};
  Theorem law=proof_recipe_apply(&r,a,b,Y),facts=bool_implications_conjoin(first,second);
  return bool_implication_transitive(matched(facts,get_thm(law)->x),law);
}
static Theorem positive_inverse_product_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol op=require_real_inv(state),cut=require_real_cut(state),raw=require_real_product_lower_set(state),enc=require_real_encode(state),less=require_real_less(state),zero=boolean.False,one=boolean.True;
  Symbol ix=unary(op,x),a=unary(cut,x),g=term(less,zero,x);
  Theorem positive=logic_assume(g),data=real_inverse_positive_data(x,positive);
  Theorem weak=real_strict_weak(zero,x,positive),iweak=real_strict_weak(zero,ix,logic_and_left(data));
  Theorem result=nonnegative_product_form(x,ix,weak,iweak);
  result=equal_chain(result,exact_under(g,positive_product_definition(x,ix)));
  Theorem left=equal_chain(unary_equality(cut,positive_part_selected(x,weak)),exact_under(g,real_cut_normalized(x)));
  Theorem right=equal_chain(unary_equality(cut,positive_part_selected(ix,iweak)),exact_under(g,real_cut_normalized(ix)));
  right=equal_chain(right,logic_and_right(data));
  result=equal_chain(result,unary_equality(enc,real_binary_equality(raw,left,right)));
  Theorem opening=real_chain(real_less_open(zero,x),proof_diagonal_congruence(boolean.Not,proof_congruence(sets.Subset,proof_refl(a),real_cut_zero())));
  Theorem typed=logic_from_truth(g,real_fact("real-cut-valid",x,x)),failed=logic_rewrite(positive,opening);
  Theorem identity=real_use("cut-positive-mul-inverse",a,a,bool_implications_conjoin(typed,failed));
  result=equal_chain(result,unary_equality(enc,identity));
  RationalCalculator *calculator=rational_calculator_begin(state);
  Theorem unit=real_chain(real_exact("real-encode-rational",one,one),rational_number_normalized(calculator,(RationalNumber){one,one}));
  rational_calculator_end(calculator);
  return equal_chain(result,exact_under(g,unit));
}
static Theorem positive_inverse_product(Symbol x,Theorem positive) {
  const ProofRecipe r={.library=true,.name="real positive multiplicative inverse.v1",.arity=3,.derive=positive_inverse_product_schema};
  Theorem law=proof_recipe_apply(&r,x,Y,Y);
  return bool_implication_transitive(matched(positive,get_thm(law)->x),law);
}
static Theorem multiplication_inverse(void) {
  multiplication_signs_prepare();inverse_sign_prepare();
  const char *deps[]={"cut-positive-mul-inverse","real-inverse-positive","real-encode-rational","real-mul-zero","real-mul-neg","real-le-antisymmetric"};
  for(unsigned i=0;i<6;++i)require_real_theorem(state,real_challenge(deps[i]));
  Symbol op=require_real_inv(state),mul=require_real_mul(state),to=require_to_real(state),neg=require_real_neg(state),less=require_real_less(state),zero=boolean.False,one=boolean.True;
  Symbol x=X,ix=unary(op,x),nx=unary(neg,x),tx=unary(to,x),zeroeq=eq_value(tx,zero),positive=term(less,zero,x);
  Symbol ops[]={op,mul,to,neg,less,require_real_le(state),require_real_cut(state),require_real_encode(state),require_real_positive_mul(state),require_real_pos(state),require_real_product_lower_set(state),require_real_inverse_lower_set(state),require_dedekind_cut(state)};FolFold folds[13];
  for(unsigned i=0;i<13;++i)fol_fold_begin(folds+i,ops[i]);
  Theorem branches[2],signs[2];Symbol g=and(boolean.True,zeroeq);
  Theorem value=equal_chain(exact_under(g,proof_symm(multiplication_normalized_first(x,ix))),fol_object_congruence(logic_extract(g,zeroeq),term(mul,context.Bvar0,ctx_lift(ix))));
  Theorem annihilate=real_chain(real_exact("real-mul-comm",zero,ix),real_exact("real-mul-zero",ix,ix));
  value=equal_chain(value,exact_under(g,annihilate));
  branches[0]=equal_chain(value,logic_eq_symmetry(selected_under(zeroeq,zero,one,logic_extract(g,zeroeq),true)));
  Symbol nonzero=and(boolean.True,unary(boolean.Not,zeroeq));g=and(nonzero,positive);
  signs[0]=positive_inverse_product(x,logic_extract(g,positive));
  g=and(nonzero,unary(boolean.Not,positive));
  Theorem isnegative=real_nonzero_nonpositive_negative(x,logic_extract(g,unary(boolean.Not,zeroeq)),logic_extract(g,unary(boolean.Not,positive)));
  Theorem posneg=logic_rewrite_reverse(isnegative,real_negative_sign(x));
  Theorem flipped=inverse_negative_positive(nx,posneg);
  Theorem normalized=real_chain(proof_diagonal_congruence(op,real_negation_involution(x)),inverse_normalized(x));
  flipped=equal_chain(exact_under(g,proof_symm(normalized)),flipped);
  value=fol_object_congruence(flipped,term(mul,ctx_lift(x),context.Bvar0));
  value=equal_chain(value,exact_under(g,multiplication_negative_second(x,unary(op,nx))));
  Theorem flipproduct=real_chain(proof_congruence(mul,real_negation_involution(x),proof_refl(unary(op,nx))),multiplication_normalized_first(x,unary(op,nx)));
  flipproduct=real_chain(proof_symm(flipproduct),multiplication_negative(nx,unary(op,nx)));
  value=equal_chain(value,exact_under(g,proof_diagonal_congruence(neg,flipproduct)));
  value=equal_chain(value,exact_under(g,real_negation_involution(term(mul,nx,unary(op,nx)))));
  value=equal_chain(value,exact_under(g,real_closed_normalized(mul,nx,unary(op,nx))));
  signs[1]=equal_chain(value,positive_inverse_product(nx,posneg));
  value=logic_or_cases(logic_from_truth(nonzero,proof_symm(bool_or_complement(positive))),signs[0],signs[1]);
  branches[1]=equal_chain(value,logic_eq_symmetry(selected_under(zeroeq,zero,one,logic_extract(nonzero,unary(boolean.Not,zeroeq)),false)));
  Theorem result=logic_close(logic_or_cases(logic_from_truth(boolean.True,proof_symm(bool_or_complement(zeroeq))),branches[0],branches[1]));
  for(int i=12;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
