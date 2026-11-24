/* Ordered multiplication interfaces. The positive-part theorem is reused;
 * strictness follows from cancellation by a positive inverse. */
static Theorem ordered_product_schema(Symbol a,Symbol b,Symbol c) {
  Symbol le=require_real_le(state),mul=require_real_mul(state),g=and(term(le,a,b),term(le,boolean.False,c));
  FolFold fold;fol_fold_begin(&fold,mul);
  Theorem result=nonnegative_multiplier_monotone(a,b,c,logic_and_left(logic_assume(g)));
  Theorem selected=positive_part_selected(c,logic_and_right(logic_assume(g))),changes[2];Symbol points[]={a,b};
  for(unsigned i=0;i<2;++i){
    changes[i]=fol_object_congruence(selected,term(mul,ctx_lift(points[i]),context.Bvar0));
    changes[i]=equal_chain(changes[i],exact_under(g,multiplication_normalized_second(points[i],c)));
  }
  result=logic_eq_rewrite(result,real_binary_equality(le,changes[0],changes[1]));
  fol_fold_end(&fold);return result;
}
static Theorem ordered_product(Symbol a,Symbol b,Symbol c,Theorem order,Theorem nonnegative) {
  const ProofRecipe r={.library=true,.name="real ordered multiplication by nonnegative value.v1",.arity=3,.derive=ordered_product_schema};
  Theorem law=proof_recipe_apply(&r,a,b,c);
  return bool_implication_transitive(matched(bool_implications_conjoin(order,nonnegative),get_thm(law)->x),law);
}
static Theorem positive_product_cancel(Symbol a,Symbol c,Theorem positive) {
  Symbol mul=require_real_mul(state),inv=unary(require_real_inv(state),c),g=get_thm(positive)->x;
  Theorem result=exact_under(g,real_exact("real-mul-assoc",term(boolean.Pair,a,c),inv));
  Theorem unit=positive_inverse_product(c,positive);
  result=equal_chain(result,fol_object_congruence(unit,term(mul,ctx_lift(a),context.Bvar0)));
  return equal_chain(result,exact_under(g,real_exact("real-mul-one",a,a)));
}
static Theorem strict_product_schema(Symbol a,Symbol b,Symbol c) {
  Symbol less=require_real_less(state),le=require_real_le(state),mul=require_real_mul(state),inv=unary(require_real_inv(state),c);
  Symbol ac=term(mul,a,c),bc=term(mul,b,c),g=and(term(less,a,b),term(less,boolean.False,c)),reverse=term(le,bc,ac),h=and(g,reverse);
  FolFold folds[3];Symbol ops[]={mul,le,less};
  for(unsigned i=0;i<3;++i)fol_fold_begin(folds+i,ops[i]);
  Theorem positive=logic_extract(h,term(less,boolean.False,c));
  Theorem inverse=real_use("real-inverse-positive",c,c,positive);
  Theorem result=ordered_product(bc,ac,inv,logic_extract(h,reverse),real_strict_weak(boolean.False,inv,inverse));
  Theorem changes[2]={positive_product_cancel(b,c,positive),positive_product_cancel(a,c,positive)};
  result=logic_eq_rewrite(result,real_binary_equality(le,changes[0],changes[1]));
  result=logic_rewrite(result,real_compare_normalized(le,b,a));
  Theorem denied=logic_rewrite(logic_extract(h,term(less,a,b)),opened(less,a,b));
  Theorem impossible=logic_contradiction(result,denied,boolean.False);
  Theorem negate=real_chain(proof_expand(boolean.Impl,reverse,boolean.False),bool_or_false(unary(boolean.Not,reverse)));
  result=logic_rewrite(logic_curry(impossible),negate);
  result=logic_rewrite_reverse(result,opened(less,ac,bc));
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
Theorem real_order_multiply(DefinitionState *s,Symbol a,Symbol b,Symbol c,Theorem order,Theorem nonnegative) {
  DefinitionState *prior=state;state=s;Theorem t=ordered_product(a,b,c,order,nonnegative);state=prior;return t;
}
Theorem real_strict_multiply(DefinitionState *s,Symbol a,Symbol b,Symbol c,Theorem order,Theorem positive) {
  DefinitionState *prior=state;state=s;
  const ProofRecipe r={.library=true,.name="real ordered multiplication by positive value.v1",.arity=3,.derive=strict_product_schema};
  Theorem law=proof_recipe_apply(&r,a,b,c),t=bool_implication_transitive(matched(bool_implications_conjoin(order,positive),get_thm(law)->x),law);
  state=prior;return t;
}
Theorem real_positive_product_cancel(DefinitionState *s,Symbol a,Symbol c,Theorem positive) {
  DefinitionState *prior=state;state=s;Theorem t=positive_product_cancel(a,c,positive);state=prior;return t;
}
/* Prepare before a client's local unfolding boundaries are installed. */
void real_ordered_product_prepare(DefinitionState *s) {
  DefinitionState *prior=state;state=s;
  const char *deps[]={"real-min-mul-nonnegative","real-mul-assoc","real-mul-one","real-mul-zero","real-mul-comm","real-inverse-positive","real-mul-inverse","real-mul-valid","real-inv-valid"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_real_theorem(s,real_challenge(deps[i]));
  Symbol lt=require_real_less(s),g=and(term(lt,X,Y),term(lt,boolean.False,boolean.True));
  real_strict_multiply(s,X,Y,boolean.True,logic_and_left(logic_assume(g)),logic_and_right(logic_assume(g)));
  state=prior;
}

Theorem real_positive_inverse_product(DefinitionState *s,Symbol c,Theorem positive) {
  DefinitionState *prior=state;state=s;
  Theorem t=positive_inverse_product(c,positive);state=prior;return t;
}
