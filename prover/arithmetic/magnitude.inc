/* Magnitude facts for clients of the integer library. The representation is
 * opened only here; later clients use the retained branch and nonzero laws. */
static Theorem absolute_sign_build(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol absolute=require_integer_abs(state),minus=require_integer_neg(state);
  Symbol i=un(to_int,x),condition=un(nat,i),negative=un(minus,x);
  Theorem yes=logic_eq_transitive(operation_branch(absolute,x,true),
    logic_eq_symmetry(selected(condition,condition,i,negative,true)));
  Theorem no=logic_eq_transitive(operation_branch(absolute,x,false),logic_eq_symmetry(operation_branch(minus,x,false)));
  no=logic_eq_transitive(no,logic_eq_symmetry(selected(neg(condition),condition,i,negative,false)));
  return positive_exact(both_cases(condition,yes,no));
}
static Theorem absolute_nonzero_case(Symbol x,Symbol guard,Symbol condition,bool yes) {
  Symbol absolute=require_integer_abs(state),minus=require_integer_neg(state),a=un(absolute,x);
  Symbol branch=and(guard,yes?condition:neg(condition)),zero=eq_value(a,boolean.False),local=and(branch,zero);
  Theorem equal=logic_weaken(local,operation_branch(absolute,x,yes));
  if(!yes) equal=logic_eq_transitive(equal,logic_eq_symmetry(logic_weaken(local,operation_branch(minus,x,false))));
  equal=logic_eq_transitive(logic_eq_symmetry(equal),logic_extract(local,zero));
  if(!yes) {
    equal=named_congruence(minus,equal);
    equal=logic_eq_transitive(equal,guarded_exact(local,exact_arithmetic("int-neg-zero",x,x)));
    equal=logic_eq_transitive(guarded_exact(local,proof_symm(exact_arithmetic("int-neg-involution",x,x))),equal);
  }
  Theorem identity=bool_implication_transitive(logic_extract(local,un(integer,x)),normalize_case(to_int,integer,x,true));
  equal=logic_eq_transitive(logic_eq_symmetry(identity),equal);
  Theorem contradiction=logic_contradiction(equal,logic_extract(local,neg(eq_value(x,boolean.False))),boolean.False);
  Theorem result=logic_curry(contradiction);
  Theorem notzero=proof_trans(opened(boolean.Impl,zero,boolean.False),bool_or_false(neg(zero)));
  return logic_rewrite(result,notzero);
}
static Theorem absolute_nonzero_build(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol guard=and(un(integer,x),neg(eq_value(x,boolean.False))),condition=un(nat,un(to_int,x));
  Theorem yes=absolute_nonzero_case(x,guard,condition,true),no=absolute_nonzero_case(x,guard,condition,false);
  return arithmetic_cases(guard,condition,yes,no);
}
Theorem arithmetic_absolute_sign(DefinitionState *definitions,Symbol x) {
  arithmetic_prepare(definitions);
  const ProofRecipe recipe={.library=true,.name="integer absolute sign.v1",.arity=1,.equation=true,.derive=absolute_sign_build};
  proof_recipe_library_template(&recipe);
  return proof_recipe_apply(&recipe,x,Y,Y);
}
Theorem arithmetic_absolute_nonzero(DefinitionState *definitions,Theorem integer_fact,Theorem nonzero) {
  arithmetic_prepare(definitions);
  Symbol x=app(get_thm(integer_fact)->y,integer).x;
  const ProofRecipe recipe={.library=true,.name="integer absolute nonzero.v1",.arity=1,.derive=absolute_nonzero_build};
  proof_recipe_library_template(&recipe);
  Theorem facts=bool_implications_conjoin(integer_fact,nonzero),law=proof_recipe_apply(&recipe,x,Y,Y);
  if(get_thm(facts)->y!=get_thm(law)->x)
    facts=logic_rewrite(facts,fol_equal(get_thm(facts)->y,get_thm(law)->x));
  return bool_implication_transitive(facts,law);
}
/* x * (natural(toInt x) ? y : -y) = abs(x) * y. Moving the
 * condition through multiplication keeps the sign calculation equational. */
static Theorem signed_product_build(Symbol x,Symbol y,Symbol unused) {
  (void)unused;
  Symbol mul=require_integer_mul(state),minus=require_integer_neg(state),i=un(to_int,x),c=un(nat,i);
  Symbol nx=un(minus,x),ny=un(minus,y),selected=ite(c,y,ny);
  Theorem left=proof_congruence(mul,proof_symm(ite_diagonal(c,x)),proof_refl(selected));
  left=proof_trans(left,named_binary_ite(mul,c,x,x,y,ny));
  Theorem positive=proof_symm(normalized_argument(mul,x,y,false));
  Theorem negative=proof_trans(product_negative_right(x,y),proof_symm(exact_arithmetic("int-mul-neg-left",x,y)));
  left=proof_trans(left,ite_rewrite(proof_refl(c),positive,negative));
  Theorem right=proof_congruence(mul,arithmetic_absolute_sign(state,x),proof_symm(ite_diagonal(c,y)));
  right=proof_trans(right,named_binary_ite(mul,c,i,nx,y,y));
  return proof_trans(left,proof_symm(right));
}
Theorem arithmetic_signed_product(DefinitionState *definitions,Symbol x,Symbol y) {
  arithmetic_prepare(definitions);
  const ProofRecipe recipe={.library=true,.name="integer signed product magnitude.v1",.arity=2,.equation=true,.derive=signed_product_build};
  proof_recipe_library_template(&recipe);
  return proof_recipe_apply(&recipe,x,y,Y);
}
