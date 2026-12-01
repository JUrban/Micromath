/* Positive-part algebra. Sign cases are confined to these shared lemmas;
 * the lattice laws below use exact kernel equalities. */
static Theorem positive_exact(Theorem truth) {
  truth=proof_equation(truth);
  ThmBody h=app(get_thm(truth)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(truth,equality_axioms.Eq,h.x,h.y));
}
static Theorem positive_normalized_derive(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  prepare_set_theory("nat-zero");
  ArithmeticFolds folds; arithmetic_folds_begin(&folds,to_nat); arithmetic_folds_end(&folds);
  Symbol n=un(nat,x),i=un(integer,x),g=and(neg(n),i),h=and(neg(n),neg(i));
  Theorem yes=bool_implication_transitive(int_natural_at(x),normalize_case(to_int,integer,x,true));
  yes=named_congruence(to_nat,yes);
  Theorem first=bool_implication_transitive(logic_extract(g,i),normalize_case(to_int,integer,x,true));
  first=named_congruence(to_nat,first);
  Theorem second=bool_implication_transitive(logic_extract(h,neg(i)),normalize_case(to_int,integer,x,false));
  second=named_congruence(to_nat,second);
  second=logic_eq_transitive(second,guarded_exact(h,normal_zero(to_nat)));
  Theorem prem=logic_extract(h,neg(n)),law=normalize_case(to_nat,nat,x,false);
  second=logic_eq_transitive(second,logic_eq_symmetry(bool_implication_transitive(prem,law)));
  return positive_exact(both_cases(n,yes,arithmetic_cases(neg(n),i,first,second)));
}
static Theorem positive_normalized(Symbol x) {
  static const ProofRecipe r={.library=true,.name="positive part normalized input.v1",.arity=1,.equation=true,.derive=positive_normalized_derive};
  Theorem result=proof_recipe_apply(&r,x,Y,Y);
  /* This recipe may have been built before toInt acquired its unary law.
   * Expose the current canonical endpoints to both exact and guarded callers. */
  Symbol left=un(to_nat,un(to_int,x)),right=un(to_nat,x);
  if(get_thm(result)->out!=left)
    result=proof_trans(fol_equal(left,get_thm(result)->out),result);
  if(get_thm(result)->f!=right)
    result=proof_trans(result,fol_equal(get_thm(result)->f,right));
  return result;
}
/* P(-n)=0 for natural n, including n=0. No comparison is involved. */
static Theorem natural_negative_part_derive(Symbol n,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol minus=require_integer_neg(state);
  Symbol guard=un(nat,n),c=eq_value(n,boolean.False),yes=and(guard,c),no=and(guard,neg(c));
  Theorem zero=named_congruence(minus,logic_extract(yes,c));
  zero=logic_eq_transitive(zero,guarded_exact(yes,exact_arithmetic("int-neg-zero",X,Y)));
  zero=named_congruence(to_nat,zero);
  zero=logic_eq_transitive(zero,guarded_exact(yes,normal_zero(to_nat)));
  Theorem number=logic_extract(no,guard),nonzero=logic_extract(no,neg(c));
  Theorem representation=natural_unary_branch(minus,number);
  representation=logic_eq_transitive(representation,negative_positive(number,nonzero));
  Theorem disjoint=arith_law("negative-nat-disjoint",n,n);
  disjoint=proof_as_application(disjoint,boolean.Impl,no,neg(un(nat,set_singleton(n))));
  Theorem normalized=bool_implication_transitive(disjoint,normalize_case(to_nat,nat,set_singleton(n),false));
  Theorem other=logic_eq_transitive(named_congruence(to_nat,representation),normalized);
  return arithmetic_cases(guard,c,zero,other);
}
static Theorem natural_negative_part(Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x;
  static const ProofRecipe r={.library=true,.name="natural negative positive part.v1",.arity=3,.derive=natural_negative_part_derive};
  Theorem law=proof_recipe_apply(&r,n,Y,Y);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(number,law);
}
/* Under natural(N(x)) / its negation, P(x)=N(x) / 0. */
static Theorem positive_branch(Symbol x,Theorem condition,bool negative) {
  Theorem result=bool_implication_transitive(condition,normalize_case(to_nat,nat,un(to_int,x),!negative));
  return logic_eq_transitive(guarded_exact(get_thm(condition)->x,proof_symm(positive_normalized(x))),result);
}
/* The negative representation has a natural additive inverse. */
static Theorem negative_opposite_natural_derive(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol minus=require_integer_neg(state);
  return logic_eq_rewrite(logic_and_left(negative_parts(x)),logic_eq_symmetry(named_congruence(nat,operation_branch(minus,x,false))));
}
static Theorem negative_opposite_natural(Symbol x) {
  static const ProofRecipe r={.library=true,.name="negative integer opposite natural.v1",.arity=3,.derive=negative_opposite_natural_derive};
  return proof_recipe_apply(&r,x,Y,Y);
}
/* P(x) - P(-x) = N(x), directly from the two integer representations. */
static Theorem positive_decomposition_derive(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  positive_normalized(x);
  Symbol minus=require_integer_neg(state),sub=require_integer_sub(state),i=un(to_int,x),nx=un(minus,x),c=un(nat,i);
  Theorem first=positive_branch(x,logic_assume(c),false);
  Theorem other=natural_negative_part(logic_assume(c));
  Theorem normalize=proof_diagonal_congruence(to_nat,normalized_unary(minus,x));
  other=logic_eq_transitive(guarded_exact(c,proof_symm(normalize)),other);
  first=binary_congruence(sub,first,other);
  first=logic_eq_transitive(first,guarded_exact(c,group_equal(term(sub,i,boolean.False),i)));
  Theorem number=negative_opposite_natural(x);
  other=bool_implication_transitive(number,normalize_case(to_nat,nat,nx,true));
  Theorem last=binary_congruence(sub,positive_branch(x,logic_assume(neg(c)),true),other);
  last=logic_eq_transitive(last,guarded_exact(neg(c),group_equal(term(sub,boolean.False,nx),i)));
  return positive_exact(both_cases(c,first,last));
}
static Theorem positive_decomposition(Symbol x) {
  static const ProofRecipe r={.library=true,.name="positive part decomposition.v1",.arity=1,.equation=true,.derive=positive_decomposition_derive};
  return proof_recipe_apply(&r,x,Y,Y);
}
static Theorem positive_negative_derive(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol sub=require_integer_sub(state),p=un(to_nat,x),n=un(to_nat,un(require_integer_neg(state),x));
  Theorem t=group_equal(n,term(sub,p,term(sub,p,n)));
  return proof_trans(t,proof_congruence(sub,proof_refl(p),positive_decomposition(x)));
}
static Theorem positive_negative(Symbol x) {
  static const ProofRecipe r={.library=true,.name="positive part of negation.v1",.arity=1,.equation=true,.derive=positive_negative_derive};
  return proof_recipe_apply(&r,x,Y,Y);
}
/* Normalize additive expressions below P as well as above it. */
static Theorem positive_group_normal_body(Symbol value);
static Theorem positive_group_normal(Symbol value) {
  Theorem t=positive_group_normal_body(value);
  /* Saved definitions may contain explicit unary applications where current
   * term construction uses the operation itself. Preserve the input node. */
  if(get_thm(t)->out!=value)
    t=proof_trans(fol_equal(value,get_thm(t)->out),t);
  return t;
}
static Theorem positive_group_normal_body(Symbol value) {
  ThmBody h;Symbol add=require_integer_add(state),minus=require_integer_neg(state),sub=require_integer_sub(state);
  if (group_head(value,to_nat,&h)) {
    Theorem inside=positive_group_normal(h.x),t=proof_congruence(to_nat,inside,inside);
    Symbol a=get_thm(inside)->f;ThmBody n;
    if (group_head(a,to_int,&n)) t=group_chain(t,positive_normalized(n.x));
    else if (a==boolean.False) t=group_chain(t,normal_zero(to_nat));
    else if (group_head(a,to_nat,&n)) t=group_chain(t,exact_arithmetic("to-nat-idempotent",n.x,n.x));
    return t;
  }
  if (group_head(value,add,&h) || group_head(value,sub,&h) || group_head(value,minus,&h) || group_head(value,to_int,&h)) {
    Theorem a=positive_group_normal(h.x),b=h.x==h.y?a:positive_group_normal(h.y);
    Theorem t=proof_congruence(h.f,a,b);
    return group_chain(t,group_normal(get_thm(t)->f));
  }
  return proof_refl(value);
}
/* Specialize the fixed-point theorem instead of redoing ite selection at
 * each compound natural expression. */
static Theorem positive_fixed_derive(Symbol n,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  return normalize_case(to_nat,nat,n,true);
}
static Theorem positive_fixed(Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x;
  static const ProofRecipe r={.library=true,.name="positive part fixes naturals.v1",.arity=3,.derive=positive_fixed_derive};
  Theorem law=proof_recipe_apply(&r,n,Y,Y);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(number,law);
}
/* Naturals are closed under addition. This one induction is independent of
 * order; it is the only closure fact needed for positive-part addition. */
static Theorem natural_sum_step(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol add=require_integer_add(state),next=require_integer_successor(state),a=un(to_nat,X);
  Theorem endpoint=argument_second(add,logic_eq_symmetry(natural_unary_branch(next,number)),a);
  endpoint=logic_eq_transitive(endpoint,guarded_exact(get_thm(number)->x,addition_translation("int-add-succ-right",a,n)));
  endpoint=logic_eq_transitive(endpoint,natural_unary_branch(next,hypothesis));
  return logic_eq_rewrite(successor_number(hypothesis),logic_eq_symmetry(named_congruence(nat,endpoint)));
}
static Theorem natural_sum_derive(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol add=require_integer_add(state),p=un(to_nat,X);
  prepare_arithmetic("int-add-succ-right");
  Theorem number=align(arith_law("to-nat-closed",X,X),un(nat,p));
  Theorem zero=proof_trans(exact_arithmetic("int-add-zero-right",p,p),known_integer_normalized(p));
  Theorem base=proof_trans(number,proof_diagonal_congruence(nat,proof_symm(zero)));
  Symbol predicate=un(nat,term(add,ctx_lift(p),context.Bvar0));
  Theorem all=natural_induction(predicate,base,natural_sum_step,add);
  Theorem at=induction_case_at(all,Y,logic_assume(un(nat,Y)),add);
  at=proof_instantiate(at,a,b);
  Symbol guard=and(un(nat,a),un(nat,b));
  Theorem result=bool_implication_transitive(logic_extract(guard,un(nat,b)),at);
  Theorem normalized=positive_fixed(logic_extract(guard,un(nat,a)));
  /* Induction evaluation can expose toNat; align explicitly even when
   * a caller has folded it, rather than depending on ambient fold scopes. */
  if(get_thm(result)->y!=un(nat,term(add,un(to_nat,a),b))) {
    Theorem unfolded=proof_diagonal_congruence(nat,proof_congruence(add,opened(to_nat,a,a),proof_refl(b)));
    result=logic_rewrite(result,fol_equal(get_thm(result)->y,get_thm(unfolded)->f));
    result=logic_rewrite_reverse(result,unfolded);
  }
  return logic_eq_rewrite(result,named_congruence(nat,argument_first(add,normalized,b)));
}
static Theorem natural_sum(Theorem first,Theorem second) {
  Symbol a=app(get_thm(first)->y,nat).x,b=app(get_thm(second)->y,nat).x;
  static const ProofRecipe r={.library=true,.name="natural addition closure.v2",.arity=3,.derive=natural_sum_derive};
  Theorem law=proof_recipe_apply(&r,a,b,Y);
  first=logic_rewrite(first,fol_equal(get_thm(first)->y,un(nat,a)));
  second=logic_rewrite(second,fol_equal(get_thm(second)->y,un(nat,b)));
  return bool_implication_transitive(bool_implications_conjoin(first,second),law);
}
/* P(x + P(y)) = P(x) + P(y - P(-x)), used for associativity of min.
 * A nonnegative x needs no split on y: x+P(y) is already natural.
 * For negative x, the y>=0 branch is an additive identity; only the
 * negative/negative branch needs closure of natural sums. */
static Theorem positive_add_derive(Symbol x,Symbol y,Symbol unused) {
  (void)unused;
  Symbol add=require_integer_add(state),sub=require_integer_sub(state),minus=require_integer_neg(state);
  Symbol ix=un(to_int,x),iy=un(to_int,y),py=un(to_nat,y),nx=un(minus,x),ny=un(minus,y);
  Symbol p=un(nat,ix),q=un(nat,iy);
  /* Nonnegative x: both sides reduce to N(x)+P(y). */
  Theorem cx=logic_assume(p),xpositive=positive_branch(x,cx,false);
  Theorem ynatural=logic_from_truth(p,align(arith_law("to-nat-closed",y,y),un(nat,py)));
  Theorem sum=natural_sum(cx,ynatural);
  Theorem left=positive_fixed(sum);
  Theorem normalize=normalized_argument(add,x,py,false);
  left=logic_eq_transitive(guarded_exact(p,proof_symm(proof_congruence(to_nat,normalize,normalize))),left);
  Theorem opposite=natural_negative_part(cx);
  normalize=normalized_unary(minus,x);
  opposite=logic_eq_transitive(guarded_exact(p,proof_symm(proof_congruence(to_nat,normalize,normalize))),opposite);
  Theorem right=argument_second(sub,opposite,y);
  normalize=difference_as_sum(y,boolean.False);
  normalize=proof_trans(normalize,proof_congruence(add,proof_refl(y),exact_arithmetic("int-neg-zero",X,Y)));
  normalize=proof_trans(normalize,exact_arithmetic("int-add-zero-right",y,y));
  right=logic_eq_transitive(right,guarded_exact(p,normalize));
  right=named_congruence(to_nat,right);
  right=logic_eq_transitive(right,guarded_exact(p,positive_normalized(y)));
  right=binary_congruence(add,xpositive,right);
  Theorem yes=logic_eq_transitive(left,logic_eq_symmetry(right));

  /* Negative x: share the reduction of the RHS to P(x+y). */
  Symbol negative=neg(p);
  Theorem xzero=positive_branch(x,logic_assume(negative),true);
  Theorem xn=negative_opposite_natural(x);
  opposite=positive_fixed(xn);
  right=argument_second(sub,opposite,y);
  normalize=difference_as_sum(y,nx);
  normalize=proof_trans(normalize,proof_congruence(add,proof_refl(y),exact_arithmetic("int-neg-involution",x,x)));
  normalize=proof_trans(normalize,normalized_argument(add,y,x,true));
  normalize=proof_trans(normalize,sum_commute(y,x));
  right=logic_eq_transitive(right,guarded_exact(negative,normalize));
  right=binary_congruence(add,xzero,named_congruence(to_nat,right));
  right=logic_eq_transitive(right,guarded_exact(negative,group_zero(un(to_nat,term(add,x,y)),true)));

  /* Nonnegative y: the LHS is P(x+y) too. */
  Symbol guard=and(negative,q);
  Theorem ypositive=positive_branch(y,logic_extract(guard,q),false);
  left=named_congruence(to_nat,argument_second(add,ypositive,x));
  normalize=normalized_argument(add,x,y,true);
  left=logic_eq_transitive(left,guarded_exact(guard,proof_congruence(to_nat,normalize,normalize)));
  Theorem mixed=logic_eq_transitive(left,logic_eq_symmetry(logic_weaken(guard,right)));

  /* Negative y: both sides vanish by natural addition closure. */
  guard=and(negative,neg(q));
  Theorem yzero=positive_branch(y,logic_extract(guard,neg(q)),true);
  left=named_congruence(to_nat,argument_second(add,yzero,x));
  normalize=exact_arithmetic("int-add-zero-right",x,x);
  normalize=proof_trans(proof_congruence(to_nat,normalize,normalize),positive_normalized(x));
  left=logic_eq_transitive(left,guarded_exact(guard,normalize));
  left=logic_eq_transitive(left,logic_weaken(guard,xzero));
  Theorem yn=negative_opposite_natural(y);
  sum=natural_sum(logic_weaken(guard,xn),logic_weaken(guard,yn));
  Theorem zero=natural_negative_part(sum);
  normalize=negated_sum(nx,ny);
  normalize=proof_trans(normalize,proof_congruence(add,exact_arithmetic("int-neg-involution",x,x),exact_arithmetic("int-neg-involution",y,y)));
  normalize=proof_trans(normalize,normalized_argument(add,x,iy,false));
  normalize=proof_symm(proof_trans(normalize,normalized_argument(add,x,y,true)));
  zero=logic_eq_transitive(guarded_exact(guard,proof_congruence(to_nat,normalize,normalize)),zero);
  right=logic_eq_transitive(logic_weaken(guard,right),zero);
  Theorem no=logic_eq_transitive(left,logic_eq_symmetry(right));
  return positive_exact(both_cases(p,yes,arithmetic_cases(negative,q,mixed,no)));
}
static Theorem positive_add(Symbol x,Symbol y) {
  static const ProofRecipe r={.library=true,.name="positive part addition.v1",.arity=2,.equation=true,.derive=positive_add_derive};
  return proof_recipe_apply(&r,x,y,Y);
}
/* All lattice algebra below is unconditional. */
static Theorem lattice_expand(Symbol value) {
  ThmBody h;
  if (group_head(value,require_integer_min(state),&h) || group_head(value,require_integer_max(state),&h)) {
    Theorem t=opened(h.f,h.x,h.y);
    if (get_thm(t)->f==value) {
      /* A bare named operation may share its defining expression. Descend
       * through that expression once instead of reopening the same alias. */
      ThmBody body=*get_thm(theory_node(value).definition);
      Theorem a=lattice_expand(body.x),b=body.x==body.y?a:lattice_expand(body.y);
      t=proof_congruence(body.f,a,b);
      return group_chain(group_chain(proof_refl(value),t),positive_group_normal(get_thm(t)->f));
    }
    return group_chain(t,lattice_expand(get_thm(t)->f));
  }
  if (group_head(value,to_nat,&h) || group_head(value,to_int,&h) ||
      group_head(value,require_integer_add(state),&h) || group_head(value,require_integer_sub(state),&h) ||
      group_head(value,require_integer_neg(state),&h)) {
    Theorem a=lattice_expand(h.x),b=h.x==h.y?a:lattice_expand(h.y);
    Theorem t=proof_congruence(h.f,a,b);
    return group_chain(group_chain(proof_refl(value),t),positive_group_normal(get_thm(t)->f));
  }
  return proof_refl(value);
}
static Theorem positive_exact_normal(Theorem law) {
  ThmBody h=*get_thm(law);
  Theorem left=positive_group_normal(h.out),right=positive_group_normal(h.f);
  return proof_trans(proof_symm(left),proof_trans(law,right));
}
static Theorem lattice_reduce(Symbol value,size_t count,const Theorem *rules) {
  Theorem t=lattice_expand(value);
  for (unsigned i=0;i<16;++i) {
    Symbol before=get_thm(t)->f;
    Theorem step=simplify(before,count,rules);
    step=proof_trans(step,positive_group_normal(get_thm(step)->f));
    if (get_thm(step)->out==get_thm(step)->f) return t;
    t=proof_trans(t,step);
  }
  theory_require(false,"lattice algebra simplification cycle");return 0;
}
static Theorem lattice_equal(Symbol left,Symbol right,size_t count,const Theorem *rules) {
  Theorem a=lattice_reduce(left,count,rules),b=lattice_reduce(right,count,rules);
  return proof_trans(a,proof_symm(b));
}
static Theorem positive_annihilate(Symbol x) {
  Symbol p=un(to_nat,x),sub=require_integer_sub(state);
  Theorem t=positive_negative(p);
  t=proof_trans(t,proof_congruence(sub,exact_arithmetic("to-nat-idempotent",x,x),known_integer_normalized(p)));
  return proof_trans(t,group_equal(term(sub,p,p),boolean.False));
}
static Theorem minimum_commutative(void) {
  Symbol min=require_integer_min(state),sub=require_integer_sub(state),neg=require_integer_neg(state);
  Symbol x=un(to_int,X),y=un(to_int,Y),difference=term(sub,x,y);
  Theorem reverse=group_equal(term(sub,y,x),un(neg,difference));
  Theorem parts=group_chain(proof_diagonal_congruence(to_nat,reverse),positive_negative(difference));
  Symbol expanded=term(sub,y,get_thm(parts)->f),canonical=term(sub,x,un(to_nat,difference));
  Theorem second=group_chain(opened(min,Y,X),proof_congruence(sub,proof_refl(y),parts));
  second=group_chain(second,group_equal(expanded,canonical));
  return eq_introduce(group_chain(opened(min,X,Y),proof_symm(second)));
}
static Theorem minimum_associative(void) {
  Symbol min=require_integer_min(state),sub=require_integer_sub(state),a=boolean.P0,b=boolean.P1,c=Y;
  Symbol u=term(sub,a,b),v=term(sub,b,c);
  Theorem rules[]={positive_exact_normal(positive_add(u,v)),positive_exact_normal(positive_negative(u))};
  return eq_introduce(lattice_equal(term(min,term(min,a,b),c),term(min,a,term(min,b,c)),2,rules));
}
static Theorem minimum_absorption(void) {
  Symbol min=require_integer_min(state),max=require_integer_max(state),sub=require_integer_sub(state);
  Theorem rule=positive_exact_normal(positive_annihilate(term(sub,Y,X)));
  return eq_introduce(lattice_equal(term(min,X,term(max,X,Y)),un(to_int,X),1,&rule));
}
static Theorem minimum_idempotent(void) {
  return eq_introduce(lattice_equal(term(require_integer_min(state),X,X),un(to_int,X),0,NULL));
}
static Theorem minimum_translate(void) {
  Symbol min=require_integer_min(state),add=require_integer_add(state),a=boolean.P0,b=boolean.P1,c=Y;
  return eq_introduce(lattice_equal(term(min,term(add,a,c),term(add,b,c)),term(add,term(min,a,b),c),0,NULL));
}
/* Min selects an endpoint, proved from P's definition rather than order. */
static Theorem minimum_natural_gate(Symbol a,Symbol b) {
  Symbol sub=require_integer_sub(state),d=term(sub,a,b),i=un(to_int,d),c=un(nat,i);
  Theorem gate=proof_trans(proof_symm(positive_normalized(d)),opened(to_nat,i,i));
  gate=proof_trans(gate,ite_rewrite(proof_refl(c),known_integer_normalized(d),proof_refl(boolean.False)));
  Theorem t=lattice_equal(term(require_integer_min(state),a,b),term(sub,a,un(to_nat,d)),0,NULL);
  t=proof_trans(t,proof_congruence(sub,proof_refl(a),gate));
  t=proof_trans(t,proof_congruence(sub,proof_symm(ite_diagonal(c,a)),proof_refl(ite(c,d,boolean.False))));
  t=proof_trans(t,named_binary_ite(sub,c,a,a,d,boolean.False));
  return proof_trans(t,ite_rewrite(proof_refl(c),group_equal(term(sub,a,d),un(to_int,b)),group_equal(term(sub,a,boolean.False),un(to_int,a))));
}
static Theorem minimum_total_derive(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol m=term(require_integer_min(state),a,b),ea=eq_value(m,un(to_int,a)),eb=eq_value(m,un(to_int,b));
  Theorem gate=minimum_natural_gate(a,b);ThmBody h=app(get_thm(gate)->f,conditional.Ite),v=app(h.y,boolean.Pair);
  Theorem first=logic_eq_transitive(guarded_exact(h.x,gate),selected(h.x,h.x,v.x,v.y,true));
  Theorem second=logic_eq_transitive(guarded_exact(neg(h.x),gate),selected(neg(h.x),h.x,v.x,v.y,false));
  return proof_as_application(both_cases(h.x,logic_or_intro(first,ea,true),logic_or_intro(second,eb,false)),boolean.Or,ea,eb);
}
static Theorem minimum_total(Symbol a,Symbol b) {
  static const ProofRecipe r={.library=true,.name="integer minimum endpoint totality.v1",.arity=3,.derive=minimum_total_derive};
  return proof_recipe_apply(&r,a,b,Y);
}
/* Natural multiplication closure follows its recursion, without order. */
static Theorem natural_product_step(Symbol n,Theorem number,Theorem hypothesis) {
  (void)n;Symbol p=un(to_nat,X);
  Theorem first=logic_from_truth(get_thm(number)->x,align(arith_law("to-nat-closed",X,X),un(nat,p)));
  Theorem sum=natural_sum(hypothesis,first);
  return logic_eq_rewrite(sum,logic_eq_symmetry(named_congruence(nat,signed_mul_natural_step(p,number))));
}
static Theorem natural_product_derive(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol mul=require_integer_mul(state),p=un(to_nat,X);
  prepare_arithmetic("int-mul-succ-right");
  Theorem zero=exact_arithmetic("int-mul-zero",p,p);
  Theorem base=proof_trans(nat_zero(),proof_diagonal_congruence(nat,proof_symm(zero)));
  Symbol predicate=un(nat,term(mul,ctx_lift(p),context.Bvar0));
  Theorem all=natural_induction(predicate,base,natural_product_step,mul);
  Theorem at=induction_case_at(all,Y,logic_assume(un(nat,Y)),mul);
  return proof_instantiate(at,a,b);
}
static Theorem natural_product(Theorem first,Theorem second) {
  Symbol a=app(get_thm(first)->y,nat).x,b=app(get_thm(second)->y,nat).x,mul=require_integer_mul(state);
  static const ProofRecipe r={.library=true,.name="natural multiplication closure.v1",.arity=3,.derive=natural_product_derive};
  Theorem law=proof_recipe_apply(&r,a,b,Y);
  first=logic_rewrite(first,fol_equal(get_thm(first)->y,un(nat,a)));
  second=logic_rewrite(second,fol_equal(get_thm(second)->y,un(nat,b)));
  Theorem result=bool_implication_transitive(second,law);
  Theorem normalized=positive_fixed(first);
  /* Induction evaluation can expose toNat; align explicitly even when
   * a caller has folded it, rather than depending on ambient fold scopes. */
  if(get_thm(result)->y!=un(nat,term(mul,un(to_nat,a),b))) {
    Theorem unfolded=proof_diagonal_congruence(nat,proof_congruence(mul,opened(to_nat,a,a),proof_refl(b)));
    result=logic_rewrite(result,fol_equal(get_thm(result)->y,get_thm(unfolded)->f));
    result=logic_rewrite_reverse(result,unfolded);
  }
  return logic_eq_rewrite(result,named_congruence(nat,argument_first(mul,normalized,b)));
}
/* P(x * P(y)) = P(x) * P(y). Only the sign of x is split, using the
 * integer representation; multiplication/order lemmas are not prerequisites. */
static Theorem positive_product_derive(Symbol x,Symbol y,Symbol unused) {
  (void)unused;
  positive_normalized(x);
  Symbol mul=require_integer_mul(state),minus=require_integer_neg(state),n=un(to_nat,y),i=un(to_int,x),c=un(nat,i),product=term(mul,x,n);
  Theorem natural=align(arith_law("to-nat-closed",y,y),un(nat,n));
  Theorem number=natural_product(logic_assume(c),logic_from_truth(c,natural));
  Theorem normal=normalized_argument(mul,x,n,false);
  number=logic_rewrite(number,proof_congruence(nat,normal,normal));
  Theorem first=bool_implication_transitive(number,normalize_case(to_nat,nat,product,true));
  Theorem rhs=argument_first(mul,positive_branch(x,logic_assume(c),false),n);
  rhs=logic_eq_transitive(rhs,guarded_exact(c,normal));
  first=logic_eq_transitive(first,logic_eq_symmetry(rhs));
  Theorem opposite=negative_opposite_natural(x);
  Theorem natural_opposite=natural_product(opposite,logic_from_truth(neg(c),natural));
  Theorem negative=natural_negative_part(natural_opposite);
  Theorem sign=exact_arithmetic("int-mul-neg-left",x,n),fold=proof_symm(opened(mul,x,n));
  sign=proof_trans(sign,simplify(get_thm(sign)->f,1,&fold));
  sign=proof_congruence(minus,sign,sign);
  sign=proof_trans(sign,exact_arithmetic("int-neg-involution",product,product));
  sign=proof_trans(sign,known_integer_normalized(product));
  Theorem second=logic_eq_transitive(guarded_exact(neg(c),proof_symm(proof_congruence(to_nat,sign,sign))),negative);
  rhs=argument_first(mul,positive_branch(x,logic_assume(neg(c)),true),n);
  rhs=logic_eq_transitive(rhs,guarded_exact(neg(c),exact_arithmetic("int-mul-zero-left",n,n)));
  second=logic_eq_transitive(second,logic_eq_symmetry(rhs));
  return positive_exact(both_cases(c,first,second));
}
static Theorem positive_product(Symbol x,Symbol y) {
  static const ProofRecipe r={.library=true,.name="positive part natural scaling.v1",.arity=2,.equation=true,.derive=positive_product_derive};
  return proof_recipe_apply(&r,x,y,Y);
}
/* (a-b)n = an-bn, a reusable exact ring equation. */
static Theorem product_difference_derive(Symbol a,Symbol b,Symbol n) {
  Symbol mul=require_integer_mul(state),sub=require_integer_sub(state),minus=require_integer_neg(state),add=require_integer_add(state);
  Theorem difference=group_equal(term(sub,a,b),term(add,a,un(minus,b)));
  Theorem t=proof_congruence(mul,difference,proof_refl(n));
  t=proof_trans(t,exact_arithmetic("int-mul-add-left",term(boolean.Pair,a,un(minus,b)),n));
  Theorem sign=exact_arithmetic("int-mul-neg-left",b,n),fold=proof_symm(opened(mul,b,n));
  sign=proof_trans(sign,simplify(get_thm(sign)->f,1,&fold));
  t=proof_trans(t,proof_congruence(add,proof_refl(term(mul,a,n)),sign));
  return proof_trans(t,group_equal(get_thm(t)->f,term(sub,term(mul,a,n),term(mul,b,n))));
}
static Theorem product_difference(Symbol a,Symbol b,Symbol n) {
  static const ProofRecipe r={.library=true,.name="integer multiplication over difference.v1",.arity=3,.equation=true,.derive=product_difference_derive};
  return proof_recipe_apply(&r,a,b,n);
}
static Theorem minimum_product_derive(Symbol a,Symbol b,Symbol c) {
  proof_profile_enter("integer minimum scaling preparation");
  Symbol min=require_integer_min(state),mul=require_integer_mul(state),sub=require_integer_sub(state),n=un(to_nat,c),d=term(sub,a,b),ma=term(mul,a,n),mb=term(mul,b,n);
  Theorem t=lattice_equal(term(min,ma,mb),term(sub,ma,un(to_nat,term(sub,ma,mb))),0,NULL);
  Theorem difference=proof_symm(product_difference(a,b,n));
  Theorem clipped=proof_congruence(to_nat,difference,difference);
  clipped=proof_trans(clipped,positive_product(d,c));
  t=proof_trans(t,proof_congruence(sub,proof_refl(ma),clipped));
  t=proof_trans(t,proof_symm(product_difference(a,un(to_nat,d),n)));
  Theorem value=lattice_equal(term(sub,a,un(to_nat,d)),term(min,a,b),0,NULL);
  Theorem result=proof_trans(t,proof_congruence(mul,value,proof_refl(n)));
  proof_profile_leave();return result;
}
static Theorem minimum_product(Symbol a,Symbol b,Symbol c) {
  static const ProofRecipe r={.library=true,.name="minimum natural scaling.v1",.arity=3,.equation=true,.derive=minimum_product_derive};
  /* Rational transfer also uses this law after the bounded recipe cache fills. */
  proof_recipe_library_template(&r);
  return proof_recipe_apply(&r,a,b,c);
}
static Theorem maximum_zero_positive(Symbol x) {
  Theorem rule=positive_exact_normal(positive_negative(x));
  return lattice_equal(term(require_integer_max(state),boolean.False,x),un(to_nat,x),1,&rule);
}
