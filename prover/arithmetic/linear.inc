/* Integer linear arithmetic. No division operation is needed for cuts: the
 * caller proves a concrete upper threshold strictly above the integer bound. */
static Symbol il_le(Symbol a,Symbol b) { return term(require_integer_le(state),a,b); }
static Symbol il_lt(Symbol a,Symbol b) { return term(require_integer_less(state),a,b); }
static Theorem il_chain(Theorem a,Theorem b) {
  if (get_thm(a)->f!=get_thm(b)->out) a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}
static Theorem il_rewrite(Theorem a,Theorem eq) {
  if (get_thm(a)->y!=get_thm(eq)->out) a=logic_rewrite(a,fol_equal(get_thm(a)->y,get_thm(eq)->out));
  return logic_rewrite(a,eq);
}
static Theorem il_rule(Theorem truth,Symbol premise,Symbol conclusion) {
  truth=align(truth,term(boolean.Impl,premise,conclusion));
  return proof_as_application(truth,boolean.Impl,premise,conclusion);
}
static Theorem il_apply(Theorem law,Theorem fact) {
  fact=logic_rewrite(fact,fol_equal(get_thm(fact)->y,get_thm(law)->x));
  return bool_implication_transitive(fact,law);
}
static Theorem il_le_open(Symbol a,Symbol b) { return opened(require_integer_le(state),a,b); }
static Theorem il_le_normalized(Symbol a,Symbol b) {
  Theorem t=il_le_open(un(to_int,a),un(to_int,b));
  t=il_chain(t,proof_diagonal_congruence(boolean.Not,less_normalized(b,a)));
  return il_chain(t,proof_symm(il_le_open(a,b)));
}
static Theorem il_le_normalized_right(Symbol a,Symbol b) {
  Theorem t=proof_symm(il_le_normalized(a,un(to_int,b)));
  t=il_chain(t,proof_congruence(require_integer_le(state),proof_refl(un(to_int,a)),exact_arithmetic("to-int-idempotent",b,b)));
  return il_chain(t,il_le_normalized(a,b));
}
static Theorem il_le_chain(Theorem a,Theorem b) {
  ThmBody x=app(get_thm(a)->y,require_integer_le(state)),y=app(get_thm(b)->y,require_integer_le(state));
  theory_require(x.y==y.x,"integer order chain middle");
  a=il_rewrite(a,il_le_open(x.x,x.y));b=il_rewrite(b,il_le_open(y.x,y.y));
  Theorem t=less_chain(b,a,true);
  return il_rewrite(t,proof_symm(il_le_open(x.x,y.y)));
}
static Theorem il_translate(Symbol a,Symbol b,Symbol c) {
  Symbol add=require_integer_add(state),ac=term(add,a,c),bc=term(add,b,c);
  Theorem t=il_le_open(ac,bc);
  t=il_chain(t,proof_diagonal_congruence(boolean.Not,less_translate_at(b,a,c)));
  return il_chain(t,proof_symm(il_le_open(a,b)));
}
static Theorem il_add_derive(const Symbol *v) {
  Symbol a=v[0],b=v[1],c=v[2],d=v[3],add=require_integer_add(state);
  Symbol guard=and(il_le(a,b),il_le(c,d));
  Theorem first=logic_rewrite_reverse(logic_extract(guard,il_le(a,b)),il_translate(a,b,c));
  Theorem second=logic_rewrite_reverse(logic_extract(guard,il_le(c,d)),il_translate(c,d,b));
  second=logic_rewrite(second,proof_congruence(require_integer_le(state),sum_commute(c,b),sum_commute(d,b)));
  Theorem result=il_le_chain(first,second);
  return il_rule(proof_equation(result),guard,il_le(term(add,a,c),term(add,b,d)));
}
static Theorem il_scale_derive(Symbol a,Symbol b,Symbol n) {
  Symbol guard=and(il_le(a,b),un(nat,n)),mul=require_integer_mul(state);
  Theorem comparison=il_rewrite(logic_extract(guard,il_le(a,b)),il_le_open(a,b));
  Theorem t=natural_mul_monotone_at(a,b,logic_extract(guard,un(nat,n)),comparison);
  return il_rewrite(t,proof_symm(il_le_open(term(mul,a,n),term(mul,b,n))));
}
/* A positive normalized integer is successor(p) for a natural p. Therefore
 * it is >=1. This is the only discrete step, shared by strict premises/cuts. */
static Theorem il_positive_one(Symbol z) {
  Symbol add=require_integer_add(state),next=require_integer_successor(state),succ=require_successor(state);
  Symbol g=il_lt(boolean.False,z),i=un(to_int,z),p=set_bigunion(i);
  Theorem positive=il_rule(arith_law("int-positive-natural",z,z),g,and(un(nat,i),neg(eq_value(i,boolean.False))));
  Theorem predecessor=il_rule(set_law("nat-predecessor",i,i),get_thm(positive)->y,and(un(nat,p),eq_value(un(succ,p),i)));
  predecessor=il_apply(predecessor,positive);
  Theorem number=logic_and_left(predecessor),representation=logic_and_right(predecessor);
  Theorem nonnegative=natural_zero_less(number,false);
  nonnegative=logic_eq_argument(boolean.Not,nonnegative,boolean.False,false);
  nonnegative=logic_eq_transitive(nonnegative,guarded_exact(g,bool_evaluate(neg(boolean.False))));
  Theorem t=logic_eq_rewrite(logic_from_truth(g,proof_refl(boolean.True)),logic_eq_symmetry(nonnegative));
  t=il_rewrite(t,proof_symm(il_le_open(boolean.False,p)));
  t=logic_rewrite_reverse(t,il_translate(boolean.False,p,boolean.True));
  NumeralProver *numbers=numeral_prover_begin(state);
  Theorem zero=il_chain(exact_arithmetic("int-add-zero-left",boolean.True,boolean.True),numeral_prove_to_int(numbers,boolean.True));
  numeral_prover_end(numbers);
  Theorem one=proof_symm(arithmetic_successor_zero(state)); /* true = ordSucc(0) */
  Theorem sum=proof_congruence(add,proof_refl(p),one);
  sum=il_chain(sum,sum_one(p));
  Theorem succ_at=natural_unary_branch(next,number);
  Theorem endpoint=logic_eq_transitive(guarded_exact(g,sum),succ_at);
  endpoint=logic_eq_transitive(endpoint,representation);
  Theorem comparison=binary_congruence(require_integer_le(state),guarded_exact(g,zero),endpoint);
  t=logic_eq_rewrite(t,comparison);
  return il_rewrite(t,il_le_normalized_right(boolean.True,z));
}
static Theorem il_discrete_derive(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol add=require_integer_add(state),minus=require_integer_neg(state),le=require_integer_le(state);
  Symbol g=il_lt(a,b),diff=term(add,b,un(minus,a));
  Theorem positive=il_rewrite(logic_assume(g),difference_comparison(a,b));
  Theorem t=il_apply(il_positive_one(diff),positive);
  t=logic_rewrite_reverse(t,il_translate(boolean.True,diff,a));
  Theorem left=sum_commute(boolean.True,a),right=group_equal(term(add,diff,a),un(to_int,b));
  t=logic_rewrite(t,proof_congruence(le,left,right));
  /* intLe normalizes its inputs; keep its public name. */
  return il_rewrite(t,il_le_normalized_right(term(add,a,boolean.True),b));
}
static Theorem il_cut_derive(const Symbol *v) {
  Symbol e=v[0],d=v[1],q=v[2],b=v[3],mul=require_integer_mul(state),add=require_integer_add(state);
  Symbol ed=term(mul,e,d),next=term(add,q,boolean.True),threshold=term(mul,next,d);
  Symbol target=il_le(e,q),guard=and(and(il_le(ed,b),un(nat,d)),il_lt(b,threshold)),local=and(guard,neg(target));
  Theorem denied=logic_extract(local,neg(target));
  Theorem unfold=proof_diagonal_congruence(boolean.Not,il_le_open(e,q));
  unfold=il_chain(unfold,proof_equation_symm(proof_instantiate(boolean.involution,il_lt(q,e),Y)));
  Theorem strict=logic_rewrite(denied,unfold);
  Theorem discrete=il_apply(integer_less_discrete(state,q,e),strict);
  Theorem scaled=il_apply(integer_le_scale(state,next,e,d),bool_implications_conjoin(discrete,logic_extract(local,un(nat,d))));
  Theorem bound=il_le_chain(scaled,logic_extract(local,il_le(ed,b)));
  bound=il_rewrite(bound,il_le_open(threshold,b));
  Theorem contradiction=logic_contradiction(logic_extract(local,il_lt(b,threshold)),bound,boolean.False);
  Theorem result=logic_curry(contradiction);
  Theorem end=il_chain(opened(boolean.Impl,neg(target),boolean.False),bool_or_false(neg(neg(target))));
  end=il_chain(end,proof_equation_symm(proof_instantiate(boolean.involution,target,Y)));
  return logic_rewrite(result,end);
}
static Theorem il_eq_order_derive(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol p=eq_value(un(to_int,a),un(to_int,b)),q=and(il_le(a,b),il_le(b,a));
  Theorem first=il_rule(arith_law("int-le-antisymmetric",a,b),and(neg(il_lt(a,b)),neg(il_lt(b,a))),p);
  first=il_apply(first,bool_implications_conjoin(il_rewrite(logic_extract(q,il_le(b,a)),il_le_open(b,a)),il_rewrite(logic_extract(q,il_le(a,b)),il_le_open(a,b))));
  Symbol le=require_integer_le(state),ib=un(to_int,b);
  Theorem equal=logic_assume(p);
  Theorem refl=il_chain(il_le_open(ib,ib),proof_symm(align(arith_law("int-less-irreflexive",ib,ib),neg(il_lt(ib,ib)))));
  Theorem from=logic_from_truth(p,proof_symm(refl));
  from=logic_eq_rewrite(from,logic_eq_symmetry(binary_congruence(le,equal,guarded_exact(p,proof_refl(ib)))));
  from=il_rewrite(from,il_le_normalized(a,b));
  Theorem reverse=logic_eq_rewrite(logic_from_truth(p,proof_symm(refl)),binary_congruence(le,guarded_exact(p,proof_refl(ib)),logic_eq_symmetry(equal)));
  reverse=il_rewrite(reverse,il_le_normalized(b,a));
  Theorem both=bool_implications_conjoin(from,reverse);
  return bool_implies_antisymm(both,first);
}
Theorem integer_equation(DefinitionState *s,const char *name,Symbol a,Symbol b) { arithmetic_prepare(s);return exact_arithmetic(name,a,b); }
Theorem integer_open(DefinitionState *s,Symbol f,Symbol a,Symbol b) { arithmetic_prepare(s);return opened(f,a,b); }
Theorem integer_normalized(DefinitionState *s,Symbol v) { arithmetic_prepare(s);return known_integer_normalized(v); }
Theorem integer_additive_equation(DefinitionState *s,Symbol a,Symbol b) {
  arithmetic_prepare(s);
  ScratchMark mark=theory_scratch_mark();
  return theory_scratch_return(mark,group_equal(a,b));
}
Theorem integer_le_translate(DefinitionState *s,Symbol a,Symbol b,Symbol c) {
  arithmetic_prepare(s);
  static const ProofRecipe r={.library=true,.name="integer le translation.v1",.arity=3,.equation=true,.derive=il_translate};
  return proof_recipe_apply(&r,a,b,c);
}
Theorem integer_le_add(DefinitionState *s,Symbol a,Symbol b,Symbol c,Symbol d) {
  arithmetic_prepare(s);static const ProofRecipe r={.name="integer le add.v1",.arity=4,.derive_many=il_add_derive};Symbol args[]={a,b,c,d};return proof_recipe_apply_many(&r,args);
}
Theorem integer_le_scale(DefinitionState *s,Symbol a,Symbol b,Symbol n) {
  arithmetic_prepare(s);static const ProofRecipe r={.name="integer le scale.v1",.arity=3,.derive=il_scale_derive};return proof_recipe_apply(&r,a,b,n);
}
Theorem integer_less_discrete(DefinitionState *s,Symbol a,Symbol b) {
  arithmetic_prepare(s);static const ProofRecipe r={.name="integer strict discrete.v1",.arity=2,.derive=il_discrete_derive};return proof_recipe_apply(&r,a,b,Y);
}
Theorem integer_round_cut(DefinitionState *s,Symbol e,Symbol d,Symbol q,Symbol b) {
  arithmetic_prepare(s);static const ProofRecipe r={.name="integer rounding cut.v1",.arity=4,.derive_many=il_cut_derive};Symbol args[]={e,d,q,b};return proof_recipe_apply_many(&r,args);
}
Theorem integer_eq_order(DefinitionState *s,Symbol a,Symbol b) {
  arithmetic_prepare(s);static const ProofRecipe r={.name="integer equality order.v1",.arity=2,.equation=true,.derive=il_eq_order_derive};return proof_recipe_apply(&r,a,b,Y);
}
Theorem integer_numeral_less(DefinitionState *s,NumeralProver *p,Symbol a,Symbol b) {
  arithmetic_prepare(s);Symbol minus=require_integer_neg(s),less=require_integer_less(s);
  /* Add -a to both sides. The resulting difference is a positive natural. */
  Theorem na=numeral_prove_signed_mul(p,un(minus,boolean.True),a);Symbol negative=get_thm(na)->f;
  Theorem left=numeral_prove_signed_add(p,a,negative),right=numeral_prove_signed_add(p,b,negative);
  theory_require(get_thm(left)->f==boolean.False,"signed comparison inverse");
  Theorem positive=numeral_prove_less(p,boolean.False,get_thm(right)->f);
  Theorem endpoints=proof_congruence(less,left,right);
  Theorem translated=proof_trans(positive,proof_symm(endpoints));
  return proof_trans(translated,less_translate_at(a,b,negative));
}

static Theorem il_less_le_derive(Symbol a,Symbol b,Symbol c) {
  Symbol target=il_lt(a,c),guard=and(il_lt(a,b),il_le(b,c)),local=and(guard,neg(target));
  Theorem ca=il_rewrite(logic_extract(local,neg(target)),proof_symm(il_le_open(c,a)));
  Theorem ba=il_le_chain(logic_extract(local,il_le(b,c)),ca);
  Theorem denied=il_rewrite(ba,il_le_open(b,a));
  Theorem impossible=logic_contradiction(logic_extract(local,il_lt(a,b)),denied,boolean.False);
  Theorem end=il_chain(opened(boolean.Impl,neg(target),boolean.False),bool_or_false(neg(neg(target))));
  end=il_chain(end,proof_equation_symm(proof_instantiate(boolean.involution,target,Y)));
  return logic_rewrite(logic_curry(impossible),end);
}
static Theorem il_discrete_equal_derive(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol add=require_integer_add(state),less=require_integer_less(state);
  Symbol next=term(add,a,boolean.True),guard=il_le(next,b);
  /* 0<1 translated by a gives a<a+1. Normalize the first argument only;
   * integer addition and comparison already normalize arbitrary inputs. */
  Theorem positive=il_chain(arith_law("int-less-zero-one",boolean.False,boolean.True),
    proof_congruence(less,proof_refl(boolean.False),arithmetic_successor_zero(state)));
  positive=il_chain(positive,proof_symm(less_translate_at(boolean.False,boolean.True,a)));
  positive=il_chain(positive,proof_congruence(less,
    exact_arithmetic("int-add-zero-left",a,a),sum_commute(boolean.True,a)));
  positive=il_chain(positive,normalized_argument(less,a,next,false));
  Theorem facts=bool_implications_conjoin(logic_from_truth(guard,positive),logic_assume(guard));
  Theorem reverse=il_apply(il_less_le_derive(a,next,b),facts);
  return bool_implies_antisymm(integer_less_discrete(state,a,b),reverse);
}
Theorem integer_less_discrete_equal(DefinitionState *s,Symbol a,Symbol b) {
  arithmetic_prepare(s);
  static const ProofRecipe r={.name="integer strict discrete equality.v1",.arity=2,.equation=true,.derive=il_discrete_equal_derive};
  Theorem t=proof_recipe_apply(&r,a,b,Y);
  /* The template's bare less(X,Y) may specialize via its definition.
   * Restore the public comparison once, before a caller caches the law. */
  return il_chain(fol_equal(il_lt(a,b),get_thm(t)->out),t);
}
Theorem integer_numeral_product_above(DefinitionState *s,NumeralProver *p,Symbol bound,Symbol a,Symbol b,Symbol lower_b) {
  arithmetic_prepare(s);ScratchMark mark=theory_scratch_mark();Symbol mul=require_integer_mul(s),le=require_integer_le(s);
  Theorem order=proof_trans(numeral_prove_leq(p,lower_b,b),proof_symm(il_le_open(lower_b,b)));
  Theorem facts=bool_implications_conjoin(logic_from_truth(boolean.True,order),logic_from_truth(boolean.True,numeral_prove_natural(p,a)));
  Theorem scaled=il_apply(integer_le_scale(s,lower_b,b,a),facts);
  Theorem product=numeral_prove_signed_mul(p,a,lower_b);Symbol lower=get_thm(product)->f;
  Theorem first=il_chain(exact_arithmetic("int-mul-comm",lower_b,a),product);
  scaled=il_rewrite(scaled,proof_congruence(le,first,exact_arithmetic("int-mul-comm",b,a)));
  Theorem strict=logic_from_truth(boolean.True,integer_numeral_less(s,p,bound,lower));
  const ProofRecipe recipe={.name="integer strict nonstrict chain.v1",.arity=3,.derive=il_less_le_derive};
  proof_recipe_library_template(&recipe);
  Theorem result=il_apply(proof_recipe_apply(&recipe,bound,lower,term(mul,a,b)),bool_implications_conjoin(strict,scaled));
  return theory_scratch_return(mark,logic_close(result));
}

static Theorem il_add_cancel_derive(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol add=require_integer_add(state),neg=require_integer_neg(state);
  return group_equal(term(add,term(add,a,un(neg,b)),b),un(to_int,a));
}
Theorem integer_add_cancel(DefinitionState *s,Symbol a,Symbol b) {
  arithmetic_prepare(s);static const ProofRecipe r={.name="integer additive residual cancellation.v1",.arity=2,.equation=true,.derive=il_add_cancel_derive};
  return proof_recipe_apply(&r,a,b,Y);
}
