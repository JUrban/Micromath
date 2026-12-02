/* Small exact group lemmas for arithmetic recursions. These only instantiate
 * the established group laws; no equational simplification is trusted. */
static Theorem sum_commute(Symbol a,Symbol b) {
  Symbol op=require_integer_add(state);
  Theorem law=exact_arithmetic("int-add-comm",a,b);
  if (get_thm(law)->out!=term(op,a,b)) law=proof_trans(opened(op,a,b),law);
  theory_require(get_thm(law)->f==term(op,b,a),"commuted sum endpoint");
  return law;
}
static Theorem negated_sum(Symbol a,Symbol b) {
  Symbol add=require_integer_add(state),minus=require_integer_neg(state);
  Theorem law=exact_arithmetic("int-neg-add",a,b);
  if (get_thm(law)->out!=un(minus,term(add,a,b))) {
    Theorem opened_sum=opened(add,a,b);
    law=proof_trans(proof_congruence(minus,opened_sum,opened_sum),law);
  }
  Symbol expected=term(add,un(minus,a),un(minus,b));
  if (get_thm(law)->f!=expected) law=proof_trans(law,fol_equal(get_thm(law)->f,expected));
  return law;
}
static Theorem sum_associate(Symbol a,Symbol b,Symbol c) {
  return exact_arithmetic("int-add-assoc",term(boolean.Pair,a,b),c);
}
static Theorem sum_shuffle_derive(const Symbol *v) {
  Symbol op=require_integer_add(state),a=v[0],b=v[1],c=v[2],d=v[3];
  Theorem result=sum_associate(a,b,term(op,c,d));
  Theorem middle=proof_symm(sum_associate(b,c,d));
  middle=proof_trans(middle,proof_congruence(op,sum_commute(b,c),proof_refl(d)));
  middle=proof_trans(middle,sum_associate(c,b,d));
  result=proof_trans(result,proof_congruence(op,proof_refl(a),middle));
  return proof_trans(result,proof_symm(sum_associate(a,c,term(op,b,d))));
}
static Theorem sum_shuffle(Symbol a,Symbol b,Symbol c,Symbol d) {
  const ProofRecipe r={.library=true,.name="arithmetic four summand exchange.v1",.arity=4,.equation=true,.derive_many=sum_shuffle_derive};
  const Symbol args[]={a,b,c,d};
  return proof_recipe_apply_many(&r,args);
}
static Theorem sum_cancel_derive(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol minus=require_integer_neg(state);
  Theorem result=proof_symm(sum_associate(un(minus,a),a,b));
  Theorem inverse=proof_trans(sum_commute(un(minus,a),a),exact_arithmetic("int-add-neg",a,a));
  result=proof_trans(result,proof_congruence(op,inverse,proof_refl(b)));
  return proof_trans(result,exact_arithmetic("int-add-zero-left",b,b));
}
static Theorem sum_cancel(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="arithmetic cancel leading additive inverse.v1",.arity=2,.equation=true,.parameter=require_integer_add(state),.derive_for=sum_cancel_derive};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem negate_sum(void) {
  Symbol op=require_integer_add(state),minus=require_integer_neg(state);
  Symbol sum=term(op,X,Y),candidate=term(op,un(minus,X),un(minus,Y));
  Theorem zero=sum_shuffle(X,Y,un(minus,X),un(minus,Y));
  zero=proof_trans(zero,proof_congruence(op,exact_arithmetic("int-add-neg",X,X),exact_arithmetic("int-add-neg",Y,Y)));
  zero=proof_trans(zero,exact_arithmetic("int-add-zero-left",boolean.False,boolean.False));
  zero=proof_trans(zero,normal_zero(to_int));
  Theorem cancelled=proof_trans(sum_cancel(sum,candidate),known_integer_normalized(candidate));
  Theorem result=proof_congruence(op,proof_refl(un(minus,sum)),zero);
  result=proof_trans(result,exact_arithmetic("int-add-zero-right",un(minus,sum),un(minus,sum)));
  result=proof_trans(result,known_integer_normalized(un(minus,sum)));
  return eq_introduce(proof_trans(proof_symm(result),cancelled));
}

static Theorem named_binary_ite_derive(Symbol op,Symbol c,Symbol ab,Symbol de) {
  Symbol a=un(boolean.P0,ab),b=un(boolean.P1,ab),d=un(boolean.P0,de),e=un(boolean.P1,de);
  Symbol first=term(boolean.Pair,a,d),second=term(boolean.Pair,b,e);
  Symbol pair=term(boolean.Pair,ite(c,a,b),ite(c,d,e));
  Symbol body=term(op,un(boolean.P0,context.Bvar0),un(boolean.P1,context.Bvar0));
  ArithmeticFolds scope; arithmetic_folds_begin(&scope,op);
  Theorem result=proof_symm(fol_value(pair,body));
  Theorem paired=ite_congruence(boolean.Pair,c,a,b,d,e);
  result=proof_trans(result,proof_congruence(context.Let,paired,proof_refl(body)));
  result=proof_trans(result,ctx_let_ite(c,first,second,body));
  result=proof_trans(result,ite_rewrite(proof_refl(c),fol_value(first,body),fol_value(second,body)));
  arithmetic_folds_end(&scope);
  return result;
}
static Theorem named_binary_ite(Symbol op,Symbol c,Symbol a,Symbol b,Symbol d,Symbol e) {
  const ProofRecipe r={.library=true,.name="arithmetic binary ite transport.v1",.arity=3,.equation=true,.parameter=op,.derive_for=named_binary_ite_derive};
  return proof_recipe_apply(&r,c,term(boolean.Pair,a,b),term(boolean.Pair,d,e));
}

static Theorem group_chain(Theorem a,Theorem b);
static Theorem sum_one_derive(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol next=require_integer_successor(state),add=require_integer_add(state);
  Theorem one=natural_unary_branch(next,logic_from_truth(boolean.True,nat_zero()));
  one=logic_close(one);
  one=eq_eliminate(proof_as_application(one,equality_axioms.Eq,un(next,boolean.False),un(require_successor(state),boolean.False)));
  Theorem result=proof_congruence(add,proof_refl(x),proof_symm(one));
  result=group_chain(result,addition_translation("int-add-succ-right",x,boolean.False));
  Theorem zero=exact_arithmetic("int-add-zero-right",x,x);
  result=group_chain(result,proof_congruence(next,zero,zero));
  return group_chain(result,normalized_unary(next,x));
}

static Theorem sum_one(Symbol x) {
  static const ProofRecipe recipe={.library=true,.name="integer addition successor.v1",
    .arity=1,.equation=true,.derive=sum_one_derive};
  return proof_recipe_apply(&recipe,x,Y,Y);
}

/* The successor bridge is schematic: no numeral is evaluated here. */
static Theorem natural_successor_add_derive(Symbol n,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Theorem number=logic_assume(un(nat,n));
  Theorem one=arithmetic_successor_zero(state);
  Theorem t=proof_congruence(require_integer_add(state),proof_refl(n),proof_symm(one));
  t=proof_trans(t,sum_one(n));
  Symbol next=require_integer_successor(state);
  Theorem natural=natural_unary_branch(next,number);
  Symbol output=app(get_thm(natural)->y,equality_axioms.Eq).x;
  if(get_thm(t)->f!=output){
    /* A cold arithmetic setup can retain the body of integer successor
     * on one side and its diagonal application on the other. */
    FolFold raw;fol_unfold_begin(&raw,next);
    t=proof_trans(t,fol_equal(get_thm(t)->f,output));
    fol_fold_end(&raw);
  }
  return logic_eq_transitive(logic_eq_symmetry(natural),
    guarded_exact(get_thm(number)->x,proof_symm(t)));
}
static Theorem natural_successor_add_build(void *unused) {
  (void)unused;return natural_successor_add_derive(X,Y,Y);
}
Theorem arithmetic_natural_successor_add(DefinitionState *definitions,Theorem number) {
  arithmetic_prepare(definitions);
  Symbol n=app(get_thm(number)->y,nat).x,next=require_successor(state),add=require_integer_add(state);
  Symbol rhs=eq_value(un(next,X),term(add,X,boolean.True));
  const char *key="lemma.natural.successor-add-one.v1";
  Theorem law=lemma_find(key,NULL);
  if(!law)law=lemma_require(key,
    (ThmBody){boolean.True,boolean.Impl,un(nat,X),rhs},natural_successor_add_build,NULL);
  law=proof_equation(law);
  Symbol formula=term(boolean.Impl,un(nat,X),rhs);
  if(get_thm(law)->f!=formula) {
    /* Loaded unary applications can predate canonical argument elision.
     * Check and prove their equality; the metadata name is not evidence. */
    ArithmeticFolds folds;arithmetic_folds_begin(&folds,add);
    law=proof_trans(law,fol_equal(get_thm(law)->f,formula));
    arithmetic_folds_end(&folds);
  }
  law=proof_template_instantiate(law,n,Y);
  rhs=eq_value(un(next,n),term(add,n,boolean.True));
  formula=term(boolean.Impl,un(nat,n),rhs);
  if(get_thm(law)->f!=formula) {
    ArithmeticFolds folds;arithmetic_folds_begin(&folds,add);
    FolFold raw,rawNatural;
    fol_unfold_begin(&raw,next);
    fol_unfold_begin(&rawNatural,nat);
    law=proof_trans(law,fol_equal(get_thm(law)->f,formula));
    fol_fold_end(&rawNatural);
    fol_fold_end(&raw);
    arithmetic_folds_end(&folds);
  }
  return bool_implication_transitive(number,proof_as_application(law,boolean.Impl,un(nat,n),rhs));
}

static Theorem natural_add_two_build(void *unused){
  (void)unused;
  Symbol one=boolean.True,z=boolean.False,succ=require_successor(state),add=require_integer_add(state);
  Symbol g=un(nat,X);
  Theorem natural=logic_assume(g);
  Theorem step=logic_from_truth(g,set_law("nat-successor",X,Y));
  Theorem next=logic_apply(step,fol_align_conclusion(natural,app(get_thm(step)->y,boolean.Impl).x));
  next=fol_align_conclusion(next,un(nat,un(succ,X)));
  Theorem first=arithmetic_natural_successor_add(state,natural);
  Theorem second=arithmetic_natural_successor_add(state,next);
  FolFold folded;fol_fold_begin(&folded,add);
  Theorem pair=fol_object_congruence(first,term(add,context.Bvar0,ctx_lift(one)));
  Theorem result=logic_eq_transitive(second,pair);
  result=logic_eq_transitive(result,guarded_exact(g,sum_associate(X,one,one)));

  Theorem zero=logic_from_truth(g,nat_zero()),zeroStep=logic_from_truth(g,set_law("nat-successor",z,Y));
  Theorem oneNatural=logic_apply(zeroStep,fol_align_conclusion(zero,app(get_thm(zeroStep)->y,boolean.Impl).x));
  Theorem numeral=arithmetic_successor_zero(state);
  Theorem normalized=proof_diagonal_congruence(nat,numeral);
  oneNatural=fol_rewrite(fol_align_conclusion(oneNatural,get_thm(normalized)->out),normalized);
  Theorem doubleOne=arithmetic_natural_successor_add(state,oneNatural);
  Theorem two=logic_eq_transitive(logic_eq_symmetry(doubleOne),guarded_exact(g,arithmetic_successor_one(state)));
  result=logic_eq_transitive(result,fol_object_congruence(two,term(add,ctx_lift(X),context.Bvar0)));
  result=logic_eq_transitive(result,guarded_exact(g,sum_commute(X,sets.Two)));
  fol_fold_end(&folded);
  return result;
}

Theorem arithmetic_natural_add_two(DefinitionState *definitions,Theorem number){
  arithmetic_prepare(definitions);
  ScratchMark mark=theory_scratch_mark();
  Symbol n=app(get_thm(number)->y,nat).x,g=get_thm(number)->x;
  Symbol add=require_integer_add(state),s=require_successor(state);
  fol_prove_unary(s);
  Symbol equality=eq_value(un(s,un(s,X)),term(add,sets.Two,X));
  const char *key="lemma.natural.two-successors-add.v1";
  Theorem law=lemma_find(key,NULL);
  if(!law)law=lemma_require(key,(ThmBody){boolean.True,boolean.Impl,un(nat,X),equality},natural_add_two_build,NULL);
  law=proof_equation(law);
  Symbol formula=term(boolean.Impl,un(nat,X),equality);
  if(get_thm(law)->f!=formula){
    ArithmeticFolds folds;arithmetic_folds_begin(&folds,add);
    FolFold raw;fol_unfold_begin(&raw,s);
    law=proof_trans(law,fol_equal(get_thm(law)->f,formula));
    fol_fold_end(&raw);
    arithmetic_folds_end(&folds);
  }
  law=proof_equation(proof_template_instantiate(law,n,Y));
  Symbol antecedent=app(get_thm(law)->f,boolean.Impl).x;
  Theorem result=logic_apply(logic_from_truth(g,law),fol_align_conclusion(number,antecedent));
  return theory_scratch_return(mark,result);
}


static Theorem sum_negative_cancel_derive(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol add=op,minus=require_integer_neg(state);
  Theorem result=proof_congruence(add,negated_sum(a,b),proof_refl(b));
  result=proof_trans(result,sum_associate(un(minus,a),un(minus,b),b));
  Theorem inverse=proof_trans(sum_commute(un(minus,b),b),exact_arithmetic("int-add-neg",b,b));
  result=proof_trans(result,proof_congruence(add,proof_refl(un(minus,a)),inverse));
  result=proof_trans(result,exact_arithmetic("int-add-zero-right",un(minus,a),un(minus,a)));
  return proof_trans(result,known_integer_normalized(un(minus,a)));
}
static Theorem sum_negative_cancel(Symbol a,Symbol b) {
  Symbol add=require_integer_add(state),minus=require_integer_neg(state);
  const ProofRecipe r={.library=true,.name="arithmetic remove negated sum last summand.v1",.arity=2,.equation=true,.parameter=add,.derive_for=sum_negative_cancel_derive};
  Theorem result=proof_recipe_apply(&r,a,b,Y);
  /* The instantiated recipe can expose the negation definition. Preserve the
   * named endpoint used by guarded arithmetic chains. */
  Symbol target=un(minus,a),right=get_thm(result)->f;
  if (right==target) return result;
  return proof_trans(result,fol_equal(right,target));
}

/* Expose subtraction without normalizing either summand recursively. */
static Theorem difference_as_sum(Symbol a,Symbol b) {
  Symbol sub=require_integer_sub(state),add=require_integer_add(state),minus=require_integer_neg(state);
  Theorem t=opened(sub,a,b);
  t=proof_trans(t,proof_congruence(add,proof_refl(un(to_int,a)),normalized_unary(minus,b)));
  return proof_trans(t,normalized_argument(add,a,un(minus,b),false));
}
