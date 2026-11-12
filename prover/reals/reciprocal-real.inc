/* Reciprocal signs and involution reuse the raw cut laws and real order. */
static void inverse_sign_prepare(void) {
  const char *deps[]={"real-cut-valid","real-encode-cut","real-cut-encode","real-normalize-idempotent","real-normalize","real-neg-valid","real-neg-rational","cut-neg-valid","real-le-linear","real-le-antisymmetric","real-inv-valid","real-inverse-zero"};
  for(unsigned i=0;i<12;++i)require_real_theorem(state,real_challenge(deps[i]));
  Symbol ops[]={require_real_cut(state),require_to_real(state),require_real_neg(state),require_real_inv(state),require_real_encode(state),require_real_neg_lower_set(state),require_real_inverse_lower_set(state),require_dedekind_cut(state)};
  for(unsigned i=0;i<8;++i){fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);}
  proof_recipes_add_constructor(require_real_less(state));proof_recipes_add_constructor(require_real_le(state));
}
/* Assemble the old cut-validity premise from the natural strict-order
 * premise. Keep this bridge shared instead of splitting on cut order again. */
static Theorem positive_cut_validity_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol valid=require_dedekind_cut(state),zero=boolean.False,c0=unary(require_rational_cut(state),zero);
  Symbol failed=unary(boolean.Not,set_subset(a,c0)),g=and(unary(valid,a),failed);
  Theorem typed=logic_and_left(logic_assume(g));
  Theorem types=bool_implications_conjoin(logic_from_truth(g,real_fact("rational-cut-valid",zero,zero)),typed);
  Theorem cases=real_use("dedekind-cut-linear",c0,a,types),branches[2];
  Symbol inclusion=set_subset(c0,a),reverse=set_subset(a,c0),h=and(g,inclusion);
  branches[0]=logic_extract(h,inclusion);h=and(g,reverse);
  branches[1]=logic_contradiction(logic_extract(h,reverse),logic_extract(h,failed),inclusion);
  Theorem subset=logic_or_cases(cases,branches[0],branches[1]);
  Symbol equal=eq_value(c0,a);h=and(g,equal);
  Theorem change=fol_object_congruence(logic_extract(h,equal),term(sets.Subset,context.Bvar0,ctx_lift(c0)));
  Theorem reflected=logic_eq_rewrite(logic_from_truth(h,proof_equation(set_subset_reflexive(c0))),change);
  Theorem impossible=logic_contradiction(reflected,logic_extract(h,failed),boolean.False);
  Theorem negate=real_chain(proof_expand(boolean.Impl,equal,boolean.False),bool_or_false(unary(boolean.Not,equal)));
  Theorem distinct=logic_rewrite(logic_curry(impossible),negate);
  return bool_implications_conjoin(typed,bool_implications_conjoin(subset,distinct));
}
static Theorem positive_cut_validity(Symbol a,Theorem typed,Theorem failed) {
  const ProofRecipe r={.library=true,.name="real positive cut validity premises.v1",.arity=3,.derive=positive_cut_validity_schema};
  Theorem law=proof_recipe_apply(&r,a,Y,Y),premise=bool_implications_conjoin(typed,failed);
  return bool_implication_transitive(matched(premise,get_thm(law)->x),law);
}
static Theorem real_inverse_positive_data_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  inverse_sign_prepare();
  const char *deps[]={"rational-cut-valid","dedekind-cut-linear","cut-positive-inv-valid","cut-positive-inv-positive"};
  for(unsigned i=0;i<4;++i)require_real_theorem(state,real_challenge(deps[i]));
  const ProofRecipe member_recipe={.library=true,.name="real positive cut member.v1",.arity=3,.derive=cut_positive_member_schema};
  proof_recipe_library_template(&member_recipe);
  Symbol cut=require_real_cut(state),raw=require_real_inverse_lower_set(state),op=require_real_inv(state),less=require_real_less(state),zero=boolean.False;
  Symbol a=unary(cut,x),b=unary(raw,a),ix=unary(op,x),g=term(less,zero,x);
  Symbol ops[]={cut,raw,op,less,require_real_le(state),require_real_encode(state),require_to_real(state),require_dedekind_cut(state),require_rational_cut(state),require_real_neg(state)};FolFold folds[10];
  for(unsigned i=0;i<10;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem typed=logic_from_truth(g,real_fact("real-cut-valid",x,x));
  Theorem opening=real_chain(real_less_open(zero,x),proof_diagonal_congruence(boolean.Not,proof_congruence(sets.Subset,proof_refl(a),real_cut_zero())));
  Theorem failed=logic_rewrite(logic_assume(g),opening);
  Theorem positive_member=cut_positive_member(a,typed,failed);Symbol p=real_application(get_thm(logic_and_left(positive_member))->y,sets.In).x;
  Theorem vb=real_use("cut-positive-inv-valid",a,a,positive_cut_validity(a,typed,failed));
  Theorem def=inverse_definition(x);ThmBody outer=real_application(get_thm(def)->f,conditional.Ite),items=real_application(outer.y,boolean.Pair);
  ThmBody inner=real_application(items.y,conditional.Ite),values=real_application(inner.y,boolean.Pair);
  Theorem selected=equal_chain(exact_under(g,def),selected_under(outer.x,items.x,items.y,real_positive_nonzero(x,logic_assume(g)),false));
  selected=equal_chain(selected,selected_under(inner.x,values.x,values.y,logic_assume(g),true));
  Theorem decoded=equal_chain(unary_equality(cut,selected),real_use("real-cut-encode",b,b,vb));
  Theorem positive=real_use("cut-positive-inv-positive",a,p,bool_implications_conjoin(typed,positive_member));
  Symbol c0=unary(require_rational_cut(state),zero);
  Theorem change=fol_object_congruence(logic_eq_symmetry(decoded),unary(boolean.Not,term(sets.Subset,context.Bvar0,ctx_lift(c0))));
  positive=logic_eq_rewrite(positive,change);
  opening=real_chain(real_less_open(zero,ix),proof_diagonal_congruence(boolean.Not,proof_congruence(sets.Subset,proof_refl(unary(cut,ix)),real_cut_zero())));
  positive=logic_rewrite_reverse(matched(positive,get_thm(opening)->f),opening);
  Theorem result=bool_implications_conjoin(positive,decoded);
  for(int i=9;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem real_inverse_positive_data(Symbol x,Theorem positive) {
  const ProofRecipe r={.library=true,.name="real positive reciprocal data.v1",.arity=3,.derive=real_inverse_positive_data_schema};
  Theorem law=proof_recipe_apply(&r,x,Y,Y);
  return bool_implication_transitive(matched(positive,get_thm(law)->x),law);
}
static Theorem inverse_positive(void) {
  inverse_sign_prepare();return proof_equation(logic_and_left(real_inverse_positive_data(X,logic_assume(term(require_real_less(state),boolean.False,X)))));
}
static Theorem inverse_normalized_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol to=require_to_real(state),cut=require_real_cut(state),raw=require_real_inverse_lower_set(state),enc=require_real_encode(state),neg=require_real_neg(state),less=require_real_less(state),zero=boolean.False;
  Symbol tx=unary(to,x);Theorem def=inverse_definition(tx);
  Theorem condition=proof_congruence(equality_axioms.Eq,real_exact("real-normalize-idempotent",x,x),proof_refl(zero));
  Theorem sign=proof_congruence(less,proof_symm(real_zero_normalized()),proof_refl(tx));
  sign=real_chain(sign,real_compare_normalized(less,zero,x));
  Theorem positive=proof_diagonal_congruence(enc,proof_diagonal_congruence(raw,real_cut_normalized(x)));
  Theorem negative=proof_diagonal_congruence(neg,proof_diagonal_congruence(enc,proof_diagonal_congruence(raw,proof_diagonal_congruence(cut,real_neg_normalized(x)))));
  Theorem t=real_chain(def,ite_rewrite(condition,proof_refl(zero),ite_rewrite(sign,positive,negative)));
  return real_chain(t,proof_symm(inverse_definition(x)));
}
static Theorem inverse_normalized(Symbol x) {
  const ProofRecipe r={.library=true,.name="real inverse ignores normalization.v1",.arity=3,.equation=true,.derive=inverse_normalized_schema};
  return proof_recipe_apply(&r,x,Y,Y);
}
static Theorem inverse_selected(Symbol x,bool positive,Theorem nonzero,Theorem sign) {
  Symbol g=get_thm(nonzero)->x;Theorem def=inverse_definition(x);
  ThmBody outer=real_application(get_thm(def)->f,conditional.Ite),items=real_application(outer.y,boolean.Pair),inner=real_application(items.y,conditional.Ite),values=real_application(inner.y,boolean.Pair);
  Theorem t=equal_chain(exact_under(g,def),selected_under(outer.x,items.x,items.y,nonzero,false));
  return equal_chain(t,selected_under(inner.x,values.x,values.y,sign,positive));
}
static Theorem inverse_negative_positive_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol less=require_real_less(state),le=require_real_le(state),neg=require_real_neg(state),cut=require_real_cut(state),raw=require_real_inverse_lower_set(state),enc=require_real_encode(state),zero=boolean.False;
  Symbol nx=unary(neg,x),g=term(less,zero,x);Theorem positive=logic_assume(g);
  Theorem negative=logic_rewrite_reverse(positive,real_negative_reverse_sign(x));
  Theorem weak=real_strict_weak(zero,x,positive);
  Theorem deny=proof_diagonal_congruence(boolean.Not,opened(less,x,zero));
  deny=real_chain(deny,proof_equation_symm(proof_instantiate(boolean.involution,term(le,zero,x),Y)));
  Theorem notpositive=logic_rewrite_reverse(weak,deny);
  notpositive=logic_rewrite_reverse(notpositive,proof_diagonal_congruence(boolean.Not,real_negative_sign(x)));
  Theorem left=inverse_selected(nx,false,real_negative_nonzero(nx,negative),notpositive);
  Theorem change=real_chain(proof_diagonal_congruence(cut,real_negation_involution(x)),real_cut_normalized(x));
  change=proof_diagonal_congruence(neg,proof_diagonal_congruence(enc,proof_diagonal_congruence(raw,change)));
  left=equal_chain(left,exact_under(g,change));
  Theorem right=inverse_selected(x,true,real_positive_nonzero(x,positive),positive);
  return equal_chain(left,logic_eq_symmetry(unary_equality(neg,right)));
}
static Theorem inverse_negative_positive(Symbol x,Theorem positive) {
  const ProofRecipe r={.library=true,.name="real inverse negative of positive.v1",.arity=3,.derive=inverse_negative_positive_schema};
  Theorem law=proof_recipe_apply(&r,x,Y,Y);
  return bool_implication_transitive(matched(positive,get_thm(law)->x),law);
}
static Theorem inverse_positive_involution_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol op=require_real_inv(state),cut=require_real_cut(state),raw=require_real_inverse_lower_set(state),less=require_real_less(state),zero=boolean.False;
  Symbol ix=unary(op,x),iix=unary(op,ix),a=unary(cut,x),g=term(less,zero,x);
  Theorem first=real_inverse_positive_data(x,logic_assume(g)),second=real_inverse_positive_data(ix,logic_and_left(first));
  Theorem decoded=equal_chain(logic_and_right(second),unary_equality(raw,logic_and_right(first)));
  Theorem opening=real_chain(real_less_open(zero,x),proof_diagonal_congruence(boolean.Not,proof_congruence(sets.Subset,proof_refl(a),real_cut_zero())));
  Theorem typed=logic_from_truth(g,real_fact("real-cut-valid",x,x));
  Theorem member=cut_positive_member(a,typed,logic_rewrite(logic_assume(g),opening));
  Symbol p=real_application(get_thm(logic_and_left(member))->y,sets.In).x;
  Theorem involution=real_use("cut-positive-inv-involution",a,p,bool_implications_conjoin(typed,member));
  decoded=equal_chain(decoded,involution);
  Theorem injective=real_exact("real-cut-injective",iix,x);
  decoded=logic_rewrite(matched(decoded,get_thm(injective)->out),injective);
  Theorem fixed=real_use("real-normalize",iix,iix,logic_from_truth(g,real_fact("real-inv-valid",ix,ix)));
  return equal_chain(logic_eq_symmetry(fixed),decoded);
}
static Theorem inverse_positive_involution(Symbol x,Theorem positive) {
  const ProofRecipe r={.library=true,.name="real positive inverse involution.v1",.arity=3,.derive=inverse_positive_involution_schema};
  Theorem law=proof_recipe_apply(&r,x,Y,Y);
  return bool_implication_transitive(matched(positive,get_thm(law)->x),law);
}
static Theorem inverse_involution(void) {
  inverse_sign_prepare();
  const char *deps[]={"cut-positive-inv-involution","real-cut-injective","real-inverse-positive"};
  for(unsigned i=0;i<3;++i)require_real_theorem(state,real_challenge(deps[i]));
  Symbol op=require_real_inv(state),to=require_to_real(state),neg=require_real_neg(state),less=require_real_less(state),le=require_real_le(state),zero=boolean.False;
  Symbol x=X,tx=unary(to,x),nx=unary(neg,x),zeroeq=eq_value(tx,zero),positive=term(less,zero,x);
  Symbol ops[]={op,to,neg,less,le,require_real_cut(state),require_real_encode(state),require_real_inverse_lower_set(state),require_real_neg_lower_set(state),require_dedekind_cut(state)};FolFold folds[10];
  for(unsigned i=0;i<10;++i)fol_fold_begin(folds+i,ops[i]);
  Theorem branches[2],signs[2];Symbol g=and(boolean.True,zeroeq);
  Theorem value=equal_chain(exact_under(g,proof_symm(inverse_normalized(x))),unary_equality(op,logic_extract(g,zeroeq)));
  value=equal_chain(value,exact_under(g,real_exact("real-inverse-zero",X,Y)));
  branches[0]=equal_chain(unary_equality(op,value),exact_under(g,real_exact("real-inverse-zero",X,Y)));
  branches[0]=equal_chain(branches[0],logic_eq_symmetry(logic_extract(g,zeroeq)));
  Symbol nonzero=and(boolean.True,unary(boolean.Not,zeroeq));g=and(nonzero,positive);
  signs[0]=inverse_positive_involution(x,logic_extract(g,positive));
  g=and(nonzero,unary(boolean.Not,positive));
  Theorem isnegative=real_nonzero_nonpositive_negative(x,logic_extract(g,unary(boolean.Not,zeroeq)),logic_extract(g,unary(boolean.Not,positive)));
  Theorem posneg=logic_rewrite_reverse(isnegative,real_negative_sign(x));
  Theorem flipped=inverse_negative_positive(nx,posneg);
  Theorem normalized=real_chain(proof_diagonal_congruence(op,real_negation_involution(x)),inverse_normalized(x));
  flipped=equal_chain(exact_under(g,proof_symm(normalized)),flipped);
  Theorem result=unary_equality(op,flipped),data=real_inverse_positive_data(nx,posneg);
  Symbol b=unary(op,nx);
  result=equal_chain(result,inverse_negative_positive(b,logic_and_left(data)));
  result=equal_chain(result,unary_equality(neg,inverse_positive_involution(nx,posneg)));
  normalized=real_chain(real_neg_normalized(nx),real_negation_involution(x));
  signs[1]=equal_chain(result,exact_under(g,normalized));
  branches[1]=logic_or_cases(logic_from_truth(nonzero,proof_symm(bool_or_complement(positive))),signs[0],signs[1]);
  result=logic_close(logic_or_cases(logic_from_truth(boolean.True,proof_symm(bool_or_complement(zeroeq))),branches[0],branches[1]));
  for(int i=9;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
