/* An absolute mesh controlled by a positive anchor also gives a relative
 * approximation at any larger boundary point. No fraction representation
 * is inspected here. */
static Theorem less_right_subtract_schema(Symbol a,Symbol b,Symbol c) {
  Symbol less=require_rational_less(state),add=require_rational_add(state),sub=require_rational_sub(state);
  Theorem t=proof_symm(rational_exact("rat-less-translate",term(boolean.Pair,a,term(sub,b,c)),c));
  t=rational_chain(t,proof_congruence(less,proof_refl(term(add,a,c)),rational_exact("rat-sub-add",b,c)));
  return rational_chain(t,rational_comparison_normalize_second(state,less,term(add,a,c),b));
}
static Theorem less_right_subtract(Symbol a,Symbol b,Symbol c) {
  const ProofRecipe r={.library=true,.name="rational strict right subtraction transfer.v1",.arity=3,.equation=true,.derive=less_right_subtract_schema};
  return proof_recipe_apply(&r,a,b,c);
}
static Theorem relative_gap(void) {
  const char *deps[]={"rat-midpoint-between","rat-positive-product","rat-positive-scale","rat-less-le-transitive","rat-less-transitive","rat-inv-positive","rat-mul-inv","rat-mul-assoc","rat-distributive","rat-mul-one","rat-add-zero","rat-less-translate","rat-sub-add","rat-mul-comm"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_rational_theorem(state,rational_challenge(deps[i]));
  Symbol a=un(boolean.P0,X),z=un(boolean.P1,X),r=Y,zero=boolean.False,one=boolean.True;
  Symbol less=require_rational_less(state),le=require_rational_le(state),sub=require_rational_sub(state),add=require_rational_add(state),mul=require_rational_mul(state),inv=require_rational_inv(state),mid=require_rational_midpoint(state);
  Symbol e=term(mid,zero,a),d=term(sub,one,z),delta=term(mul,d,e),p=term(sub,r,delta),ir=un(inv,r);
  Symbol g=and(term(less,zero,a),and(and(term(le,zero,z),term(less,z,one)),term(le,a,r)));
  Theorem pa=logic_extract(g,term(less,zero,a)),zr=logic_extract(g,term(less,z,one)),ar=logic_extract(g,term(le,a,r));
  Theorem midpoint=use(rational_template_rule("rat-midpoint-between",zero,a),pa);
  Theorem er=use(rational_template_rule("rat-less-le-transitive",term(boolean.Pair,e,a),r),bool_implications_conjoin(logic_and_right(midpoint),ar));
  Theorem pr=use(rational_template_rule("rat-less-le-transitive",term(boolean.Pair,zero,a),r),bool_implications_conjoin(pa,ar));
  Theorem zeroadd=rational_chain(rational_exact("rat-add-comm",zero,z),rational_exact("rat-add-zero",z,z));
  Theorem gap=less_right_subtract(zero,one,z);
  gap=rational_chain(gap,proof_congruence(less,zeroadd,proof_refl(one)));
  gap=rational_chain(gap,rational_comparison_normalize_first(state,less,z,one));
  Theorem pd=rational_order_rewrite(zr,proof_symm(gap));
  Theorem positive=use(rational_template_rule("rat-positive-product",d,e),bool_implications_conjoin(pd,logic_and_left(midpoint)));
  Theorem bound=scale_positive(e,r,d,er,pd);
  bound=rational_order_rewrite(bound,proof_congruence(less,rational_exact("rat-mul-comm",e,d),rational_exact("rat-mul-comm",r,d)));
  Theorem product=rational_sub_product(one,z,r);
  Theorem unit=rational_chain(rational_exact("rat-mul-comm",one,r),rational_exact("rat-mul-one",r,r));
  product=rational_chain(product,proof_congruence(sub,unit,proof_refl(term(mul,z,r))));
  /* Totalization in the first subtraction argument is harmless, but make
   * that boundary explicit rather than expanding the arithmetic body. */
  Theorem normalized=opened(sub,un(require_to_rat(state),r),term(mul,z,r));
  normalized=rational_chain(normalized,rational_totalize_first(add,r,un(require_rational_neg(state),term(mul,z,r))));
  normalized=rational_chain(normalized,proof_symm(opened(sub,r,term(mul,z,r))));
  product=rational_chain(product,normalized);
  bound=rational_order_rewrite(bound,proof_congruence(less,proof_refl(delta),product));
  bound=rational_order_rewrite(bound,less_right_subtract(delta,r,term(mul,z,r)));
  bound=rational_order_rewrite(bound,proof_congruence(less,rational_exact("rat-add-comm",delta,term(mul,z,r)),proof_refl(r)));
  bound=rational_order_rewrite(bound,proof_symm(less_right_subtract(term(mul,z,r),r,delta)));
  Theorem nonnegative=rational_scale_nonnegative(state,zero,z,r,logic_extract(g,term(le,zero,z)),use(rational_template_rule("rat-less-le",zero,r),pr));
  Theorem zero_product=rational_chain(rational_exact("rat-mul-comm",zero,r),rational_exact("rat-mul-zero",r,r));
  nonnegative=rational_order_rewrite(nonnegative,proof_congruence(le,zero_product,proof_refl(term(mul,z,r))));
  Theorem pp=use(rational_template_rule("rat-le-less-transitive",term(boolean.Pair,zero,term(mul,z,r)),p),bool_implications_conjoin(nonnegative,bound));
  Theorem pi=use(rational_template_rule("rat-inv-positive",r,r),pr);
  bound=scale_positive(term(mul,z,r),p,ir,bound,pi);
  Theorem cancel=use(rational_template_rule("rat-mul-inv",r,r),positive_nonzero(r,pr));
  cancel=rational_guarded_chain(guarded_exact(g,rational_exact("rat-mul-assoc",term(boolean.Pair,z,r),ir)),folded_binary_argument(mul,cancel,z,true));
  cancel=rational_guarded_chain(cancel,guarded_exact(g,rational_exact("rat-mul-one",z,z)));
  Theorem change=folded_binary_argument(less,cancel,term(mul,p,ir),false);
  bound=logic_eq_rewrite(matched(bound,app(get_thm(change)->y,equality_axioms.Eq).x),change);
  bound=rational_order_rewrite(bound,rational_comparison_normalize_first(state,less,z,term(mul,p,ir)));
  return proof_equation(bool_implications_conjoin(positive,bool_implications_conjoin(pr,bool_implications_conjoin(pp,bound))));
}
