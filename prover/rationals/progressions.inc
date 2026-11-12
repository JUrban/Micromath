/* Natural-indexed rational progressions. These bridge successor induction
 * to ordered-field arithmetic, without expanding fraction coordinates. */
static Theorem rational_natural_successor(void) {
  fol_prove_unary(require_natural(state));
  Symbol n=X,add=require_rational_add(state),g=un(require_natural(state),n),one=boolean.True;
  Theorem number=logic_assume(g),integer=rational_natural_integer(number);
  Theorem one_integer=logic_from_truth(g,rational_integer_constant(one));
  Theorem inputs=rational_binary_congruence(add,rational_integer_identity(integer),rational_integer_identity(one_integer));
  Theorem right=rational_guarded_chain(logic_eq_symmetry(inputs),guarded_exact(g,rational_exact("rat-add-integer",n,one)));
  return proof_equation(rational_guarded_chain(arithmetic_natural_successor_add(state,number),logic_eq_symmetry(right)));
}
static Theorem rational_progression_successor(void) {
  Symbol a=un(boolean.P0,X),e=un(boolean.P1,X),n=Y,add=require_rational_add(state),mul=require_rational_mul(state),one=boolean.True;
  Symbol g=un(require_natural(state),n),en=term(mul,e,n);
  Theorem successor=use(rational_template_rule("rat-natural-successor",n,n),logic_assume(g));
  Theorem result=folded_binary_argument(add,folded_binary_argument(mul,successor,e,true),a,true);
  Theorem distributed=rational_exact("rat-distributive",term(boolean.Pair,e,n),one);
  distributed=rational_chain(distributed,proof_congruence(add,proof_refl(en),rational_exact("rat-mul-one",e,e)));
  distributed=rational_chain(distributed,rational_order_totalized_second(add,en,e,"rat-add-comm"));
  result=rational_guarded_chain(result,guarded_exact(g,proof_congruence(add,proof_refl(a),distributed)));
  return proof_equation(rational_guarded_chain(result,guarded_exact(g,proof_symm(rational_exact("rat-add-assoc",term(boolean.Pair,a,en),e)))));
}
static Theorem rational_divide_cancel_schema(Symbol a,Symbol e,Symbol unused) {
  (void)unused;Symbol div=require_rational_div(state),mul=require_rational_mul(state),inv=require_rational_inv(state),ie=un(inv,e);
  Symbol g=term(require_rational_less(state),boolean.False,e);
  Theorem nonzero=positive_nonzero(e,logic_assume(g));
  Theorem unit=use(rational_template_rule("rat-mul-inv",e,e),nonzero);
  unit=rational_guarded_chain(guarded_exact(g,rational_exact("rat-mul-comm",ie,e)),unit);
  Theorem t=proof_congruence(mul,opened(div,a,e),proof_refl(e));
  t=rational_chain(t,rational_exact("rat-mul-assoc",term(boolean.Pair,a,ie),e));
  Theorem result=rational_guarded_chain(guarded_exact(g,t),folded_binary_argument(mul,unit,a,true));
  return rational_guarded_chain(result,guarded_exact(g,rational_exact("rat-mul-one",a,a)));
}
static Theorem rational_progression_bound(void) {
  const char *deps[]={"rat-natural-bound","rat-less-scale","rat-mul-assoc","rat-mul-inv","rat-less-translate","rat-sub-add","rat-add-comm","rat-sub-closed"};
  for(unsigned i=0;i<8;++i)require_rational_theorem(state,rational_challenge(deps[i]));
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),e=Y,less=require_rational_less(state),add=require_rational_add(state),mul=require_rational_mul(state);
  Symbol sub=require_rational_sub(state),div=require_rational_div(state),delta=term(sub,b,a),q=term(div,delta,e),g=term(less,boolean.False,e);
  const ProofRecipe cancel={.library=true,.name="rational positive divisor cancellation.v1",.arity=3,.derive=rational_divide_cancel_schema};
  proof_recipe_library_template(&cancel);
  Theorem natural=logic_from_truth(g,rational_template_fact("rat-natural-bound",q,q));
  Symbol n=app(get_thm(logic_and_left(natural))->y,require_natural(state)).x;
  Theorem below=scale_positive(q,n,e,logic_and_right(natural),logic_assume(g));
  Theorem quotient=use(proof_recipe_apply(&cancel,delta,e,Y),logic_assume(g));
  quotient=rational_guarded_chain(quotient,guarded_exact(g,rational_closed_identity("rat-sub-closed",sub,b,a)));
  Theorem change=folded_binary_argument(less,quotient,term(mul,n,e),false);
  below=logic_eq_rewrite(matched(below,app(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem translated=proof_symm(rational_exact("rat-less-translate",term(boolean.Pair,delta,term(mul,n,e)),a));
  below=rational_order_rewrite(below,translated);
  Theorem left=rational_exact("rat-sub-add",b,a);
  Theorem right=rational_exact("rat-add-comm",term(mul,n,e),a);
  right=rational_chain(right,proof_congruence(add,proof_refl(a),rational_exact("rat-mul-comm",n,e)));
  Theorem ends=proof_congruence(less,left,right);
  ends=rational_chain(ends,rational_comparison_normalize_first(state,less,b,term(add,a,term(mul,e,n))));
  below=rational_order_rewrite(below,ends);
  Symbol statement=definition_require(state,&rational_challenge("rat-progression-bound")->recipe);
  ThmBody target=app(get_thm(opened(statement,X,Y))->f,boolean.Impl);
  Symbol ops[]={add,mul,sub,div,require_natural(state),less,require_to_rat(state),require_rational_numerator(state),require_to_nat(state),require_successor(state)};FolFold folds[10];
  for(unsigned i=0;i<10;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem result=fol_exists_intro(target.y,n,bool_implications_conjoin(logic_and_left(natural),below));
  for(int i=9;i>=0;--i)fol_fold_end(folds+i);
  return proof_equation(result);
}
