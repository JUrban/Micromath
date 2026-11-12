/* Order and involution suffice for positive-part decomposition; it does not
 * depend on the still separate additive-inverse theorem. */
static Theorem real_negation_order_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol le=require_real_le(state),cut=require_real_cut(state),neg=require_real_neg(state),g=term(le,a,b);
  Symbol ca=unary(cut,a),cb=unary(cut,b);
  Theorem subset=logic_rewrite(logic_assume(g),comparison_cuts(le,a,b));
  Theorem result=neg_antitone(ca,cb,matched(subset,set_subset(ca,cb)));
  Theorem target=comparison_cuts(le,unary(neg,b),unary(neg,a));
  target=real_chain(target,proof_congruence(sets.Subset,decoded_neg(b),decoded_neg(a)));
  return logic_rewrite_reverse(matched(result,get_thm(target)->f),target);
}
static Theorem real_negation_order(Symbol a,Symbol b,Theorem order) {
  const ProofRecipe r={.library=true,.name="real negation reverses order.v1",.arity=3,.derive=real_negation_order_schema};
  Theorem law=proof_recipe_apply(&r,a,b,Y);
  return bool_implication_transitive(matched(order,get_thm(law)->x),law);
}
static Theorem real_negation_involution_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  const char *deps[]={"real-cut-valid","real-cut-encode","cut-neg-valid","real-encode-cut"};
  for(unsigned i=0;i<4;++i)require_real_theorem(state,real_challenge(deps[i]));
  Symbol neg=require_real_neg(state),cut=require_real_cut(state),raw=require_real_neg_lower_set(state),enc=require_real_encode(state);
  Symbol ca=unary(cut,a),na=unary(neg,a);
  Theorem t=negation_definition(na);
  t=real_chain(t,proof_diagonal_congruence(enc,proof_diagonal_congruence(raw,decoded_neg(a))));
  Theorem law=neg_involution(ca,logic_from_truth(boolean.True,real_fact("real-cut-valid",a,a)));
  t=real_chain(t,proof_diagonal_congruence(enc,exact_truth(logic_close(law))));
  return real_chain(t,real_exact("real-encode-cut",a,a));
}
static Theorem real_negation_involution(Symbol a) {
  const ProofRecipe r={.library=true,.name="real negation involution.v1",.arity=3,.equation=true,.derive=real_negation_involution_schema};
  return proof_recipe_apply(&r,a,Y,Y);
}
static Theorem real_cut_normalized(Symbol a);
/* Selection and lattice laws use order and negation, without decoding max. */
static Theorem real_minimum_selected(Symbol a,Symbol b,Theorem order) {
  Theorem law=real_exact("real-le-min",a,b);
  return logic_rewrite(matched(order,get_thm(law)->out),law);
}
static Theorem real_maximum_selected(Symbol a,Symbol b,Theorem order) {
  return logic_rewrite(matched(order,term(require_real_le(state),a,b)),opened(require_real_le(state),a,b));
}
static Theorem lattice_normalized_second_schema(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol to=require_to_real(state),neg=require_real_neg(state),min=require_real_min(state);
  Theorem t=opened(op,a,unary(to,b));
  if(op==min) {
    t=real_chain(t,proof_diagonal_congruence(neg,proof_congruence(require_real_max(state),proof_refl(unary(neg,a)),real_neg_normalized(b))));
  } else {
    Theorem args=proof_congruence(sets.Upair,proof_refl(unary(to,a)),real_exact("real-normalize-idempotent",b,b));
    t=real_chain(t,proof_diagonal_congruence(require_real_sup(state),args));
  }
  return real_chain(t,proof_symm(opened(op,a,b)));
}
static Theorem lattice_normalized_second(Symbol op,Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real lattice ignores second normalization.v2",.arity=3,.parameter=op,.equation=true,.derive_for=lattice_normalized_second_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem lattice_absorption(bool join) {
  Symbol min=require_real_min(state),max=require_real_max(state),op=join?max:min,other=join?min:max,le=require_real_le(state);
  const char *deps[]={"real-min-comm","real-max-comm","real-min-idempotent","real-max-idempotent","real-le-min","real-le-linear"};
  for(unsigned i=0;i<6;++i)require_real_theorem(state,real_challenge(deps[i]));
  Symbol ops[]={min,max,require_real_neg(state),require_to_real(state),require_real_cut(state),require_real_encode(state)};FolFold folds[6];
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem cases=logic_from_truth(boolean.True,real_fact("real-le-linear",X,Y)),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol a=i?Y:X,b=i?X:Y,g=and(boolean.True,term(le,a,b)),v=join?a:b;
    Theorem order=logic_extract(g,term(le,a,b));
    Theorem inner=join?real_minimum_selected(a,b,order):real_maximum_selected(a,b,order);
    if(i)inner=equal_chain(exact_under(g,real_exact(join?"real-min-comm":"real-max-comm",X,Y)),inner);
    Theorem t=fol_object_congruence(inner,term(op,ctx_lift(X),context.Bvar0));
    t=equal_chain(t,exact_under(g,lattice_normalized_second(op,X,v)));
    if(v==X)t=equal_chain(t,exact_under(g,real_exact(join?"real-max-idempotent":"real-min-idempotent",X,X)));
    else {
      Theorem end=join?real_maximum_selected(a,b,order):real_minimum_selected(a,b,order);
      if(i)end=equal_chain(exact_under(g,real_exact(join?"real-max-comm":"real-min-comm",X,Y)),end);
      t=equal_chain(t,end);
    }
    branches[i]=matched(t,eq_value(term(op,X,term(other,X,Y)),unary(require_to_real(state),X)));
  }
  Theorem result=logic_close(logic_or_cases(cases,branches[0],branches[1]));
  for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem positive_decomposition(void) {
  /* Prepare negation and order before splitting the sign of the input. */
  const char *deps[]={"real-cut-valid","real-cut-encode","cut-neg-valid","real-encode-cut","real-max-comm","real-le-linear","real-neg-valid","real-add-comm","real-add-zero","real-normalize-idempotent","real-neg-rational","real-le-min"};
  for(unsigned i=0;i<12;++i)require_real_theorem(state,real_challenge(deps[i]));
  const char *ratdeps[]={"rat-neg-involution","rat-neg-closed","to-rat-identity"};
  for(unsigned i=0;i<3;++i)require_rational_theorem(state,rational_challenge(ratdeps[i]));
  rational_comparison_negative_swap(state,require_rational_less(state),X,Y);
  Symbol pos=require_real_pos(state),neg=require_real_neg(state),max=require_real_max(state),add=require_real_add(state),sub=require_real_sub(state),le=require_real_le(state),to=require_to_real(state),enc=require_real_encode(state),cut=require_real_cut(state),raw=require_real_neg_lower_set(state),zero=boolean.False;
  Symbol ops[]={pos,neg,max,add,sub,le,to,enc,cut,raw,require_dedekind_cut(state),require_rational(state),require_rational_set(state),require_rational_neg(state),require_rational_less(state)};FolFold folds[15];
  for(unsigned i=0;i<15;++i){if(i<2 || (i>=6 && i!=14))fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol x=X,nx=unary(neg,x),tx=unary(to,x),orders[]={term(le,zero,x),term(le,x,zero)};
  Theorem zero_normal=real_zero_normalized(),negzero=real_neg_zero(),involution=real_negation_involution(x);
  Theorem nx_normal=exact_truth(logic_close(real_use("real-normalize",nx,nx,logic_from_truth(boolean.True,real_fact("real-neg-valid",x,x)))));
  Theorem branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol g=and(boolean.True,orders[i]);Theorem order=logic_extract(g,orders[i]);
    Theorem px=real_maximum_selected(i?x:zero,i?zero:x,order);
    if(!i)px=equal_chain(exact_under(g,real_exact("real-max-comm",x,zero)),px);
    else px=equal_chain(px,exact_under(g,zero_normal));
    px=equal_chain(exact_under(g,opened(pos,x,x)),px);
    Theorem reverse=real_negation_order(i?x:zero,i?zero:x,order);
    Theorem reorder=i?proof_congruence(le,negzero,proof_refl(nx)):proof_congruence(le,proof_refl(nx),negzero);
    reverse=logic_rewrite(matched(reverse,get_thm(reorder)->out),reorder);
    Theorem pn=real_maximum_selected(i?zero:nx,i?nx:zero,reverse);
    if(i){pn=equal_chain(exact_under(g,real_exact("real-max-comm",nx,zero)),pn);pn=equal_chain(pn,exact_under(g,nx_normal));}
    else pn=equal_chain(pn,exact_under(g,zero_normal));
    pn=equal_chain(exact_under(g,opened(pos,nx,nx)),pn);
    Theorem result=real_binary_equality(sub,px,pn),end;
    if(!i) {
      end=real_chain(opened(sub,tx,zero),proof_congruence(add,proof_refl(tx),negzero));
      end=real_chain(end,real_exact("real-add-zero",tx,tx));
      end=real_chain(end,real_exact("real-normalize-idempotent",x,x));
    } else {
      end=real_chain(opened(sub,zero,nx),proof_congruence(add,proof_refl(zero),involution));
      end=real_chain(end,real_exact("real-add-comm",zero,tx));
      end=real_chain(end,real_exact("real-add-zero",tx,tx));
      end=real_chain(end,real_exact("real-normalize-idempotent",x,x));
    }
    branches[i]=equal_chain(result,exact_under(g,end));
  }
  Theorem result=logic_close(logic_or_cases(logic_from_truth(boolean.True,real_fact("real-le-linear",zero,x)),branches[0],branches[1]));
  for(int i=14;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

static Theorem positive_nonnegative_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol min=require_real_min(state),pos=require_real_pos(state),zero=boolean.False;
  Theorem t=proof_congruence(min,proof_refl(zero),opened(pos,x,x));
  t=real_chain(t,proof_congruence(min,proof_refl(zero),real_exact("real-max-comm",x,zero)));
  t=real_chain(t,real_exact("real-min-absorption",zero,x));
  return real_chain(proof_equation(eq_introduce(t)),proof_symm(real_exact("real-le-min",zero,unary(pos,x))));
}
static Theorem positive_nonnegative(Symbol x) {
  const ProofRecipe r={.library=true,.name="real positive part nonnegative.v1",.arity=3,.derive=positive_nonnegative_schema};
  return proof_equation(proof_recipe_apply(&r,x,Y,Y));
}

static Theorem negative_positive_part_zero(Symbol x) {
  Symbol pos=require_real_pos(state),neg=require_real_neg(state),le=require_real_le(state),p=unary(pos,x),np=unary(neg,p),zero=boolean.False;
  Theorem order=real_negation_order(zero,p,logic_from_truth(boolean.True,positive_nonnegative(x)));
  order=logic_rewrite(order,proof_congruence(le,proof_refl(np),real_neg_zero()));
  Theorem selected=exact_truth(logic_close(real_maximum_selected(np,zero,order)));
  return real_chain(real_chain(opened(pos,np,np),selected),real_zero_normalized());
}
