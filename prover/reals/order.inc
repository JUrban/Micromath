/* Real sign algebra keeps decoding and normalization at named boundaries. */
static Theorem real_cut_normalized_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol cut=require_real_cut(state),a=unary(cut,x);
  Theorem t=proof_diagonal_congruence(cut,proof_symm(real_exact("real-encode-cut",x,x)));
  Theorem decoded=real_use("real-cut-encode",a,a,logic_from_truth(boolean.True,real_fact("real-cut-valid",x,x)));
  return real_chain(t,exact_truth(logic_close(decoded)));
}
static Theorem real_cut_normalized(Symbol x) {
  const ProofRecipe r={.library=true,.name="real cut ignores normalization.v1",.arity=3,.equation=true,.derive=real_cut_normalized_schema};
  return proof_recipe_apply(&r,x,Y,Y);
}
static Theorem real_compare_normalized_schema(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol to=require_to_real(state),le=require_real_le(state);
  Symbol u=op==le?a:b,v=op==le?b:a;
  Theorem t=comparison_cuts(le,unary(to,u),unary(to,v));
  t=real_chain(t,proof_congruence(sets.Subset,real_cut_normalized(u),real_cut_normalized(v)));
  t=real_chain(t,proof_symm(comparison_cuts(le,u,v)));
  if(op==le)return t;
  t=real_chain(opened(op,unary(to,a),unary(to,b)),proof_diagonal_congruence(boolean.Not,t));
  return real_chain(t,proof_symm(opened(op,a,b)));
}
static Theorem real_compare_normalized(Symbol op,Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real comparison ignores normalization.v1",.arity=3,.parameter=op,.equation=true,.derive_for=real_compare_normalized_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem real_neg_normalized(Symbol x) {
  Symbol enc=require_real_encode(state),raw=require_real_neg_lower_set(state),to=require_to_real(state);
  Theorem t=negation_definition(unary(to,x));
  t=real_chain(t,proof_diagonal_congruence(enc,proof_diagonal_congruence(raw,real_cut_normalized(x))));
  return real_chain(t,proof_symm(negation_definition(x)));
}
static Theorem real_neg_order_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol le=require_real_le(state),neg=require_real_neg(state),na=unary(neg,a),nb=unary(neg,b);
  Symbol g=term(le,na,nb);
  Theorem forward=real_negation_order(na,nb,logic_assume(g));
  Theorem ends=proof_congruence(le,real_negation_involution(b),real_negation_involution(a));
  ends=real_chain(ends,real_compare_normalized(le,b,a));
  forward=logic_rewrite(matched(forward,get_thm(ends)->out),ends);
  Theorem backward=real_negation_order(b,a,logic_assume(term(le,b,a)));
  return bool_implies_antisymm(forward,backward);
}
static Theorem real_neg_order(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real negation order duality.v1",.arity=3,.equation=true,.derive=real_neg_order_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem real_negative_sign(Symbol x) {
  Symbol less=require_real_less(state),neg=require_real_neg(state),zero=boolean.False;
  Theorem t=proof_congruence(less,proof_symm(real_neg_zero()),proof_refl(unary(neg,x)));
  t=real_chain(t,opened(less,unary(neg,zero),unary(neg,x)));
  t=real_chain(t,proof_diagonal_congruence(boolean.Not,real_neg_order(x,zero)));
  return real_chain(t,proof_symm(opened(less,x,zero)));
}
/* The zero cut is shared by sign and reciprocal proofs. */
static Theorem real_cut_zero(void) {
  Symbol cut=require_real_cut(state);RationalCalculator *c=rational_calculator_begin(state);
  Theorem t=proof_diagonal_congruence(cut,proof_symm(rational_number_normalized(c,(RationalNumber){boolean.False,boolean.True})));
  t=real_chain(t,decode_rational(boolean.False));rational_calculator_end(c);return t;
}
static Theorem real_nonzero_derive(Symbol x,bool negative) {
 Symbol less=require_real_less(state),to=require_to_real(state),cut=require_real_cut(state),zero=boolean.False;
  Symbol g=term(less,negative?x:zero,negative?zero:x),equal=eq_value(unary(to,x),zero),h=and(g,equal),a=unary(cut,x),c0=unary(cut,zero);
  Theorem change=equal_chain(exact_under(h,proof_symm(real_cut_normalized(x))),unary_equality(cut,logic_extract(h,equal)));
  Theorem subset=logic_from_truth(h,proof_equation(set_subset_reflexive(c0)));
  subset=logic_eq_rewrite(subset,fol_object_congruence(logic_eq_symmetry(change),negative?term(sets.Subset,ctx_lift(c0),context.Bvar0):term(sets.Subset,context.Bvar0,ctx_lift(c0))));
  Theorem denied=logic_rewrite(logic_extract(h,g),real_less_open(negative?x:zero,negative?zero:x));
  Symbol inclusion=negative?set_subset(c0,a):set_subset(a,c0);
  Theorem impossible=logic_contradiction(matched(subset,inclusion),matched(denied,unary(boolean.Not,inclusion)),boolean.False);
  Theorem negate=real_chain(proof_expand(boolean.Impl,equal,boolean.False),bool_or_false(unary(boolean.Not,equal)));
  return logic_rewrite(logic_curry(impossible),negate);
}
static Theorem real_positive_nonzero_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;return real_nonzero_derive(x,false);
}
static Theorem real_negative_nonzero_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;return real_nonzero_derive(x,true);
}
static Theorem real_negative_nonzero(Symbol x,Theorem negative) {
  const ProofRecipe r={.library=true,.name="real negative is nonzero.v1",.arity=3,.derive=real_negative_nonzero_schema};
  Theorem law=proof_recipe_apply(&r,x,Y,Y);
  return bool_implication_transitive(matched(negative,get_thm(law)->x),law);
}
static Theorem real_positive_nonzero(Symbol x,Theorem positive) {
  const ProofRecipe r={.library=true,.name="real positive is nonzero.v1",.arity=3,.derive=real_positive_nonzero_schema};
  Theorem law=proof_recipe_apply(&r,x,Y,Y);
  return bool_implication_transitive(matched(positive,get_thm(law)->x),law);
}
static Theorem real_strict_weak_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol less=require_real_less(state),le=require_real_le(state),g=term(less,a,b),ab=term(le,a,b),ba=term(le,b,a);
  Theorem cases=logic_from_truth(g,real_fact("real-le-linear",a,b));Symbol h=and(g,ba);
  Theorem denied=logic_rewrite(logic_extract(h,g),opened(less,a,b));
  return logic_or_cases(cases,logic_extract(and(g,ab),ab),logic_contradiction(logic_extract(h,ba),denied,ab));
}
static Theorem real_strict_weak(Symbol a,Symbol b,Theorem strict) {
  const ProofRecipe r={.library=true,.name="real strict implies weak order.v1",.arity=3,.derive=real_strict_weak_schema};
  Theorem law=proof_recipe_apply(&r,a,b,Y);
  return bool_implication_transitive(matched(strict,get_thm(law)->x),law);
}
static Theorem real_negative_reverse_sign(Symbol x) {
  Symbol less=require_real_less(state),neg=require_real_neg(state),zero=boolean.False;
  Theorem t=proof_congruence(less,proof_refl(unary(neg,x)),proof_symm(real_neg_zero()));
  t=real_chain(t,opened(less,unary(neg,x),unary(neg,zero)));
  t=real_chain(t,proof_diagonal_congruence(boolean.Not,real_neg_order(zero,x)));
  return real_chain(t,proof_symm(opened(less,zero,x)));
}

static Theorem positive_part_normalized(Symbol a) {
  Symbol pos=require_real_pos(state),max=require_real_max(state),to=require_to_real(state);
  Theorem t=opened(pos,unary(to,a),unary(to,a));
  t=real_chain(t,real_exact("real-max-comm",unary(to,a),boolean.False));
  t=real_chain(t,lattice_normalized_second(max,boolean.False,a));
  t=real_chain(t,real_exact("real-max-comm",boolean.False,a));
  return real_chain(t,proof_symm(opened(pos,a,a)));
}
static Theorem positive_part_inclusion_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol pos=require_real_pos(state),le=require_real_le(state),g=term(le,a,b),z=boolean.False;
  Symbol pa=unary(pos,a),pb=unary(pos,b);
  Theorem cases=logic_from_truth(g,real_fact("real-le-linear",b,z)),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=and(g,term(le,i?z:b,i?b:z));
    Theorem bo=logic_extract(h,term(le,i?z:b,i?b:z));
    Theorem be=real_maximum_selected(i?z:b,i?b:z,bo);
    if(i)be=equal_chain(exact_under(h,real_exact("real-max-comm",b,z)),be);
    be=equal_chain(exact_under(h,opened(pos,b,b)),be);
    if(!i) {
      Theorem ao=real_use("real-le-transitive",term(boolean.Pair,a,b),z,bool_implications_conjoin(logic_extract(h,g),bo));
      Theorem ae=equal_chain(exact_under(h,opened(pos,a,a)),real_maximum_selected(a,z,ao));
      Theorem eq=equal_chain(ae,logic_eq_symmetry(be));
      Theorem refl=real_exact("real-le-min",pa,pa);
      Theorem yes=real_exact("real-min-idempotent",pa,pa);
      Theorem order=logic_rewrite_reverse(exact_under(h,yes),refl);
      branches[i]=logic_eq_rewrite(order,fol_object_congruence(eq,term(le,ctx_lift(pa),context.Bvar0)));
    } else {
      Theorem ac=logic_from_truth(h,real_fact("real-le-linear",a,z)),ends[2];
      for(unsigned j=0;j<2;++j) {
        Symbol k=and(h,term(le,j?z:a,j?a:z));
        Theorem ao=logic_extract(k,term(le,j?z:a,j?a:z));
        Theorem ae=real_maximum_selected(j?z:a,j?a:z,ao);
        if(j)ae=equal_chain(exact_under(k,real_exact("real-max-comm",a,z)),ae);
        ae=equal_chain(exact_under(k,opened(pos,a,a)),ae);
        Theorem values=logic_weaken(k,j?logic_extract(h,g):bo);
        values=logic_rewrite_reverse(values,real_compare_normalized(le,j?a:z,b));
        Theorem left=fol_object_congruence(ae,term(le,context.Bvar0,ctx_lift(unary(require_to_real(state),b))));
        values=logic_eq_rewrite(values,logic_eq_symmetry(left));
        Theorem right=fol_object_congruence(logic_weaken(k,be),term(le,ctx_lift(pa),context.Bvar0));
        ends[j]=logic_eq_rewrite(values,logic_eq_symmetry(right));
      }
      branches[i]=logic_or_cases(ac,ends[0],ends[1]);
    }
  }
  Theorem result=logic_or_cases(cases,branches[0],branches[1]);
  return logic_rewrite(result,comparison_cuts(le,pa,pb));
}
static Theorem positive_part_inclusion(Symbol a,Symbol b,Theorem order) {
  const ProofRecipe r={.library=true,.name="real positive part monotone.v2",.arity=2,.derive=positive_part_inclusion_schema};
  Theorem law=proof_recipe_apply(&r,a,b,Y);
  return bool_implication_transitive(matched(order,get_thm(law)->x),law);
}

/* Shared sign exclusion, used by inverse involution and the product law. */
static Theorem real_nonzero_nonpositive_negative_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol less=require_real_less(state),le=require_real_le(state),zero=boolean.False;
  Symbol zeroeq=eq_value(unary(require_to_real(state),x),zero),positive=term(less,zero,x),negative=term(less,x,zero);
  Symbol g=and(unary(boolean.Not,zeroeq),unary(boolean.Not,positive)),h=and(g,unary(boolean.Not,negative));
  Theorem forward=proof_diagonal_congruence(boolean.Not,opened(less,zero,x));
  forward=real_chain(forward,proof_equation_symm(proof_instantiate(boolean.involution,term(le,x,zero),Y)));
  Theorem backward=proof_diagonal_congruence(boolean.Not,opened(less,x,zero));
  backward=real_chain(backward,proof_equation_symm(proof_instantiate(boolean.involution,term(le,zero,x),Y)));
  Theorem equal=logic_rewrite(bool_implications_conjoin(logic_rewrite(logic_extract(h,unary(boolean.Not,positive)),forward),logic_rewrite(logic_extract(h,unary(boolean.Not,negative)),backward)),real_exact("real-le-antisymmetric",x,zero));
  equal=equal_chain(equal,exact_under(h,real_zero_normalized()));
  return classical(g,negative,matched(equal,zeroeq),logic_extract(h,unary(boolean.Not,zeroeq)));
}
static Theorem real_nonzero_nonpositive_negative(Symbol x,Theorem nonzero,Theorem nonpositive) {
  const ProofRecipe r={.library=true,.name="real nonzero nonpositive is negative.v1",.arity=3,.derive=real_nonzero_nonpositive_negative_schema};
  Theorem law=proof_recipe_apply(&r,x,Y,Y),facts=bool_implications_conjoin(nonzero,nonpositive);
  return bool_implication_transitive(matched(facts,get_thm(law)->x),law);
}
