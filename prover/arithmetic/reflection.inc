/* Reflection in an integer endpoint, independent of graphs and topology. */
static Theorem difference_lower_order(Symbol n,Symbol k) {
  Symbol add=require_integer_add(state),sub=require_integer_sub(state),less=require_integer_less(state),d=term(sub,n,k);
  Theorem t=proof_symm(less_translate_at(d,boolean.False,k));
  t=group_chain(t,proof_congruence(less,group_equal(term(add,d,k),un(to_int,n)),group_equal(term(add,boolean.False,k),un(to_int,k))));
  return group_chain(t,less_normalized(n,k));
}
static Theorem difference_upper_order(Symbol n,Symbol k) {
  Symbol add=require_integer_add(state),sub=require_integer_sub(state),minus=require_integer_neg(state),less=require_integer_less(state),d=term(sub,n,k),nn=un(minus,n);
  Theorem t=proof_symm(less_translate_at(n,d,nn));
  t=group_chain(t,proof_congruence(less,group_equal(term(add,n,nn),boolean.False),group_equal(term(add,d,nn),un(minus,k))));
  t=group_chain(t,proof_congruence(less,proof_symm(exact_arithmetic("int-neg-zero",X,Y)),proof_refl(un(minus,k))));
  return group_chain(t,less_negate_at(boolean.False,k));
}
static Theorem natural_difference_bounds_derive(Symbol n,Symbol k,Symbol unused) {
  (void)unused;Symbol less=require_integer_less(state),sub=require_integer_sub(state),d=term(sub,n,k);
  Symbol guard=and(un(nat,n),and(un(nat,k),neg(term(less,n,k))));
  Theorem nk=logic_extract(guard,un(nat,k)),bound=logic_extract(guard,neg(term(less,n,k)));
  bound=logic_rewrite_reverse(bound,proof_diagonal_congruence(boolean.Not,difference_lower_order(n,k)));
  Theorem law=arith_law("int-nonnegative-natural",d,d);ThmBody h=app(get_thm(law)->f,boolean.Impl);
  Theorem natural=bool_implication_transitive(fol_align_conclusion(bound,h.x),proof_as_application(law,boolean.Impl,h.x,h.y));
  natural=logic_rewrite(natural,proof_diagonal_congruence(nat,known_integer_normalized(d)));
  Theorem zero=natural_zero_less(nk,false);
  Theorem denied=logic_eq_argument(boolean.Not,zero,boolean.False,false);
  Theorem upper=logic_eq_rewrite(logic_from_truth(guard,bool_evaluate(neg(boolean.False))),logic_eq_symmetry(denied));
  upper=logic_rewrite_reverse(upper,proof_diagonal_congruence(boolean.Not,difference_upper_order(n,k)));
  /* Preserve the public named subtraction even if its defining addition
   * was assembled before the unary normalizer acquired its canonical node. */
  FolFold subScope;fol_unfold_begin(&subScope,sub);
  Theorem result=fol_align_conclusion(bool_implications_conjoin(natural,upper),and(un(nat,d),neg(term(less,n,d))));
  fol_fold_end(&subScope);return result;
}
Theorem arithmetic_natural_difference_bounds(DefinitionState *definitions,Symbol n,Symbol k) {
  arithmetic_prepare(definitions);
  static const ProofRecipe r={.library=true,.name="natural difference bounds.v1",.arity=2,.derive=natural_difference_bounds_derive};
  return proof_recipe_apply(&r,n,k,Y);
}
static Theorem reflection_twice_derive(Symbol n,Symbol k,Symbol unused) {
  (void)unused;Symbol sub=require_integer_sub(state);
  return group_equal(term(sub,n,term(sub,n,k)),un(to_int,k));
}
Theorem arithmetic_reflection_twice(DefinitionState *definitions,Symbol n,Symbol k) {
  arithmetic_prepare(definitions);
  static const ProofRecipe r={.library=true,.name="integer reflection involution.v1",.arity=2,.equation=true,.derive=reflection_twice_derive};
  return proof_recipe_apply(&r,n,k,Y);
}
/* The two reflected endpoints of a unit step differ by one. */
static Theorem reflection_step_derive(Symbol n,Symbol k,Symbol unused) {
  (void)unused;Symbol sub=require_integer_sub(state),add=require_integer_add(state),one=boolean.True;
  return group_equal(term(add,term(sub,n,term(add,k,one)),one),term(sub,n,k));
}
Theorem arithmetic_reflection_step(DefinitionState *definitions,Symbol n,Symbol k) {
  arithmetic_prepare(definitions);
  static const ProofRecipe r={.library=true,.name="integer reflection unit step.v1",.arity=2,.equation=true,.derive=reflection_step_derive};
  return proof_recipe_apply(&r,n,k,Y);
}

/* Undo a translation without imposing integer hypotheses on its inputs. */
static Theorem translation_cancel_derive(Symbol n,Symbol k,Symbol unused) {
  (void)unused;
  return group_equal(term(require_integer_sub(state),term(require_integer_add(state),n,k),n),un(to_int,k));
}
Theorem arithmetic_translation_cancel(DefinitionState *definitions,Symbol n,Symbol k) {
  arithmetic_prepare(definitions);
  static const ProofRecipe r={.library=true,.name="integer translation cancellation.v1",.arity=2,.equation=true,.derive=translation_cancel_derive};
  return proof_recipe_apply(&r,n,k,Y);
}

/* Restore an endpoint after subtracting the chosen starting point. */
static Theorem difference_restore_derive(Symbol n,Symbol k,Symbol unused) {
  (void)unused;
  return group_equal(term(require_integer_add(state),k,term(require_integer_sub(state),n,k)),un(to_int,n));
}
Theorem arithmetic_difference_restore(DefinitionState *definitions,Symbol n,Symbol k) {
  arithmetic_prepare(definitions);
  static const ProofRecipe r={.library=true,.name="integer difference endpoint restoration.v1",.arity=2,.equation=true,.derive=difference_restore_derive};
  return proof_recipe_apply(&r,n,k,Y);
}
