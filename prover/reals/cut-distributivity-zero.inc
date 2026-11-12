/* Enlarge the positive domain one operand at a time. Intermediate rules
 * have identical formal operands, so the next stage uses them directly,
 * without instantiation or expansion into eight cases. */
static const ProofRecipe cut_sum_zero_recipe={.library=true,.name="real sum lower set zero.v1",.arity=3,.derive=sum_zero_schema};
static const ProofRecipe cut_product_zero_recipe={.library=true,.name="real product lower set zero.v1",.arity=1,.equation=true,.derive=product_zero_schema};
static Symbol cut_distribution_side(const Symbol *v,bool left) {
  Symbol add=require_real_sum_lower_set(state),mul=require_real_product_lower_set(state);
  return left?term(mul,v[2],term(add,v[0],v[1])):term(add,term(mul,v[2],v[0]),term(mul,v[2],v[1]));
}
static Symbol cut_distribution_guard(unsigned stage,const Symbol *v) {
  Symbol valid=require_dedekind_cut(state),zero=unary(require_rational_cut(state),boolean.False);
  Symbol typed=and(unary(valid,v[0]),and(unary(valid,v[1]),unary(valid,v[2])));
  Symbol nonnegative=and(set_subset(zero,v[0]),and(set_subset(zero,v[1]),set_subset(zero,v[2])));
  Symbol g=and(typed,nonnegative);
  for(unsigned i=stage;i<3;++i)g=and(g,unary(boolean.Not,set_subset(v[i],zero)));
  return g;
}
static Theorem cut_product_zero(Symbol a,bool left) {
  Theorem t=proof_recipe_apply(&cut_product_zero_recipe,a,Y,Y);
  return left?real_chain(product_commutative(unary(require_rational_cut(state),boolean.False),a),t):t;
}
static Theorem cut_sum_zero(Symbol a,Theorem typed,bool left) {
  Theorem law=proof_recipe_apply(&cut_sum_zero_recipe,a,Y,Y);
  Theorem result=bool_implication_transitive(matched(typed,get_thm(law)->x),law);
  return left?equal_chain(exact_under(get_thm(typed)->x,sum_commutative(unary(require_rational_cut(state),boolean.False),a)),result):result;
}
static Theorem cut_distribution_zero(unsigned which,const Symbol *v,Symbol g) {
  Symbol mul=require_real_product_lower_set(state),add=require_real_sum_lower_set(state),valid=require_dedekind_cut(state),zero=unary(require_rational_cut(state),boolean.False);
  Theorem left,right;
  if(which==2) {
    left=exact_under(g,cut_product_zero(term(add,v[0],v[1]),true));
    right=real_binary_equality(add,exact_under(g,cut_product_zero(v[0],true)),exact_under(g,cut_product_zero(v[1],true)));
    Theorem zero_typed=logic_from_truth(g,real_fact("rational-cut-valid",boolean.False,boolean.False));
    right=equal_chain(right,cut_sum_zero(zero,zero_typed,false));
  } else {
    Symbol a=v[1-which],c=v[2],product=term(mul,c,a);
    Theorem typed=logic_extract(g,unary(valid,a)),tc=logic_extract(g,unary(valid,c));
    left=real_binary_equality(mul,exact_under(g,proof_refl(c)),cut_sum_zero(a,typed,which==0));
    Theorem pzero=exact_under(g,cut_product_zero(c,false)),same=exact_under(g,proof_refl(product));
    right=real_binary_equality(add,which==0?pzero:same,which==0?same:pzero);
    Theorem properties=bool_implications_conjoin(bool_implications_conjoin(tc,typed),bool_implications_conjoin(logic_extract(g,set_subset(zero,c)),logic_extract(g,set_subset(zero,a))));
    Theorem product_typed=real_use("cut-positive-mul-valid",c,a,properties);
    right=equal_chain(right,cut_sum_zero(product,product_typed,which==0));
  }
  return equal_chain(left,logic_eq_symmetry(right));
}
/* Assemble a differently grouped conjunction from the explicit hypotheses.
 * Stop at atomic predicates: this is only propositional bookkeeping. */
static bool cut_distribution_contains(Symbol guard,Symbol wanted) {
  if(guard==wanted)return true;
  TheoryNode node=theory_node(guard);
  if(!node.definition)return false;
  ThmBody d=*get_thm(node.definition);
  return d.f==boolean.And && (cut_distribution_contains(d.x,wanted)||cut_distribution_contains(d.y,wanted));
}
static Theorem cut_distribution_assumptions(Symbol guard,Symbol wanted) {
  if(cut_distribution_contains(guard,wanted))return logic_extract(guard,wanted);
  TheoryNode node=theory_node(wanted);
  if(node.definition) {
    ThmBody d=*get_thm(node.definition);
    if(d.f==boolean.And)return bool_implications_conjoin(cut_distribution_assumptions(guard,d.x),cut_distribution_assumptions(guard,d.y));
  }
  return logic_extract(guard,wanted);
}
static Theorem cut_distribution_extend(unsigned stage,const Symbol *v,Theorem previous) {
  Symbol zero=unary(require_rational_cut(state),boolean.False),g=cut_distribution_guard(stage,v),test=set_subset(v[stage-1],zero);
  Symbol h=and(g,test);Theorem eq=logic_rewrite(bool_implications_conjoin(logic_extract(h,test),logic_extract(h,set_subset(zero,v[stage-1]))),set_extensionality(v[stage-1],zero));
  Symbol body[3];for(unsigned i=0;i<3;++i)body[i]=i==stage-1?context.Bvar0:ctx_lift(v[i]);
  Theorem left=fol_object_congruence(eq,cut_distribution_side(body,true));
  Theorem right=fol_object_congruence(eq,cut_distribution_side(body,false));
  Theorem first=equal_chain(equal_chain(left,cut_distribution_zero(stage-1,v,h)),logic_eq_symmetry(right));
  h=and(g,unary(boolean.Not,test));
  Theorem second=bool_implication_transitive(cut_distribution_assumptions(h,get_thm(previous)->x),previous);
  second=matched(second,get_thm(first)->y);
  Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(test)));
  return logic_or_cases(cases,first,second);
}
static Theorem nonnegative_cut_distributivity(void) {
  proof_profile_enter("nonnegative cut distributivity: reusable preparation");
  const char *deps[]={"cut-positive-distributive","cut-positive-mul-valid","rational-cut-valid"};
  for(unsigned i=0;i<3;++i)require_real_theorem(state,real_challenge(deps[i]));
  const char *rdeps[]={"rat-less-translate","rat-add-comm","rat-add-zero","rat-less-transitive","rat-less-difference","rat-midpoint-between","rat-midpoint-closed","to-rat-identity"};
  for(unsigned i=0;i<sizeof(rdeps)/sizeof(*rdeps);++i)require_rational_theorem(state,rational_challenge(rdeps[i]));
  proof_recipe_library_template(&cut_sum_zero_recipe);proof_recipe_library_template(&cut_product_zero_recipe);
  proof_profile_leave();
  Symbol ops[]={require_real_sum_lower_set(state),require_real_product_lower_set(state),require_dedekind_cut(state),require_rational_cut(state)};
  FolFold folds[4];for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol v[]={unary(boolean.P0,X),unary(boolean.P1,X),Y};
  ScratchMark mark=theory_scratch_mark();Symbol g=cut_distribution_guard(0,v);
  Symbol valid=require_dedekind_cut(state),zero=unary(require_rational_cut(state),boolean.False);
  Symbol typed=and(unary(valid,v[0]),and(unary(valid,v[1]),unary(valid,v[2])));
  Symbol strict=and(unary(boolean.Not,set_subset(v[0],zero)),and(unary(boolean.Not,set_subset(v[1],zero)),unary(boolean.Not,set_subset(v[2],zero))));
  Theorem previous=theory_retain(real_use("cut-positive-distributive",X,Y,cut_distribution_assumptions(g,and(typed,strict))));
  theory_scratch_reset(mark);
  for(unsigned stage=1;stage<=3;++stage) {
    proof_profile_enter(stage==1?"nonnegative cut distributivity: first summand":stage==2?"nonnegative cut distributivity: second summand":"nonnegative cut distributivity: multiplier");
    mark=theory_scratch_mark();Theorem result=cut_distribution_extend(stage,v,previous);
    Theorem next=theory_retain(result);theory_scratch_reset(mark);theory_release(previous);previous=next;
    proof_profile_leave();
  }
  Theorem result=proof_equation(previous);theory_release(previous);
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
