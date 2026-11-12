/* Shared membership proof for suprema of unary rational approximations.
 * Negation uses exterior rationals; reciprocal uses positive exterior
 * rationals and includes zero. The lower sets are the actual supremum unions. */
static Symbol unary_approximation_condition(Symbol a,bool reciprocal) {
  Symbol p=context.Bvar0,absent=unary(boolean.Not,set_in(p,ctx_lift(a)));
  return reciprocal?and(term(require_rational_less(state),boolean.False,p),absent):absent;
}
static Symbol unary_approximation_domain(Symbol a,bool reciprocal) {
  return set_select(require_rational_set(state),unary_approximation_condition(a,reciprocal));
}
static Symbol unary_approximation_family(Symbol a,bool reciprocal) {
  Symbol op=reciprocal?require_rational_inv(state):require_rational_neg(state);
  Symbol image=set_image(unary_approximation_domain(a,reciprocal),unary(op,context.Bvar0));
  return reciprocal?set_union2(set_singleton(boolean.False),image):image;
}
static Theorem unary_approximation_index(Symbol p,Symbol a,bool reciprocal) {
  Symbol body=unary_approximation_condition(a,reciprocal),q=require_rational_set(state);
  return real_chain(set_select_membership(p,q,body),proof_congruence(boolean.And,proof_refl(set_in(p,q)),fol_evaluate(p,body)));
}
static Theorem unary_approximation_value(Symbol z,Symbol a,bool reciprocal,FamilyWitness w) {
  Symbol op=reciprocal?require_rational_inv(state):require_rational_neg(state),cut=require_real_cut(state);
  Symbol domain=unary_approximation_domain(a,reciprocal),body=unary(op,context.Bvar0);
  Theorem ex=logic_rewrite(w.index,set_image_membership(w.value,domain,body));
  Symbol p=fol_witness(get_thm(ex)->y,true),value=unary(op,p);
  Theorem witness=fol_exists_eliminate(ex),indexed=logic_rewrite(logic_and_left(witness),unary_approximation_index(p,a,reciprocal));
  Theorem equal=matched(logic_and_right(witness),eq_value(w.value,value));
  Theorem member=logic_eq_rewrite(w.member,logic_eq_argument(sets.In,unary_equality(cut,equal),z,true));
  member=logic_rewrite(member,proof_congruence(sets.In,proof_refl(z),rational_operation_cut(op,p,p)));
  Theorem pieces=logic_rewrite(member,cut_member(z,value));
  Symbol condition=and(set_in(context.Bvar0,require_rational_set(state)),unary_approximation_condition(a,reciprocal));
  Symbol exists=quant_exists_and(condition,term(require_rational_less(state),ctx_lift(z),unary(op,context.Bvar0)));
  ex=fol_exists_intro(exists,p,bool_implications_conjoin(indexed,logic_and_right(pieces)));
  return bool_implications_conjoin(logic_and_left(pieces),ex);
}
static Theorem unary_approximation_member(Symbol z,Symbol a,bool reciprocal) {
  approximation_membership_prepare();
  Symbol op=reciprocal?require_rational_inv(state):require_rational_neg(state);
  require_rational_theorem(state,rational_challenge(reciprocal?"rat-inv-closed":"rat-neg-closed"));
  Symbol lower=reciprocal?require_real_inverse_lower_set(state):require_real_neg_lower_set(state);
  Symbol named=reciprocal?require_real_inverse_family(state):require_real_neg_family(state);
  Symbol cut=require_real_cut(state),q=require_rational_set(state),less=require_rational_less(state),rat=require_rational(state);
  Symbol ops[]={op,lower,named,cut,q,less,rat,require_rational_cut(state)};FolFold folds[8];
  fol_prove_constant(q);
  for(unsigned i=0;i<8;++i){if(i!=4&&i!=5)fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol domain=unary_approximation_domain(a,reciprocal),body=unary(op,context.Bvar0),image=set_image(domain,body);
  Symbol family=unary_approximation_family(a,reciprocal),zero=boolean.False,single=set_singleton(zero);
  Symbol condition=and(set_in(context.Bvar0,q),unary_approximation_condition(a,reciprocal));
  Symbol exists=quant_exists_and(condition,term(less,ctx_lift(z),unary(op,context.Bvar0)));
  Symbol alternative=reciprocal?term(boolean.Or,term(less,z,zero),exists):exists;
  Symbol formula=and(unary(rat,z),alternative),g=set_in(z,cut_family(family));
  FamilyWitness w=family_eliminate(z,family,logic_assume(g));Theorem forward;
  if(!reciprocal) forward=unary_approximation_value(z,a,false,w);
  else {
    Theorem cases=logic_rewrite(w.index,set_union2_membership(w.value,single,image)),branches[2];
    ThmBody either=real_application(get_thm(cases)->y,boolean.Or);Symbol h=and(g,either.x);
    Theorem equal=logic_rewrite(logic_extract(h,either.x),set_singleton_membership(w.value,zero));
    Theorem member=logic_eq_rewrite(logic_weaken(h,w.member),logic_eq_argument(sets.In,unary_equality(cut,equal),z,true));
    member=logic_rewrite(member,proof_congruence(sets.In,proof_refl(z),real_cut_zero()));
    Theorem parts=logic_rewrite(member,cut_member(z,zero));
    branches[0]=bool_implications_conjoin(logic_and_left(parts),logic_or_intro(logic_and_right(parts),exists,false));
    h=and(g,either.y);FamilyWitness iw={w.value,logic_extract(h,either.y),logic_weaken(h,w.member)};
    parts=unary_approximation_value(z,a,true,iw);
    branches[1]=bool_implications_conjoin(logic_and_left(parts),logic_or_intro(logic_and_right(parts),term(less,z,zero),true));
    forward=logic_or_cases(cases,branches[0],branches[1]);
  }
  g=formula;Theorem rational=logic_and_left(logic_assume(g)),alternatives=logic_and_right(logic_assume(g)),backward;
  Theorem branches[2];unsigned count=reciprocal?2:1;
  for(unsigned i=0;i<count;++i) {
    bool zero_case=reciprocal&&i==0;Symbol branch=zero_case?term(less,z,zero):exists;
    Symbol h=reciprocal?and(g,branch):g;Theorem premise=reciprocal?logic_extract(h,branch):alternatives;
    Symbol value;Theorem indexed,member;
    if(zero_case) {
      value=zero;
      indexed=logic_rewrite_reverse(logic_from_truth(h,proof_equation(eq_reflexive(zero))),set_singleton_membership(zero,zero));
      member=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(h,rational),premise),cut_member(z,zero));
      member=logic_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(z),real_cut_zero()));
    } else {
      Symbol p=fol_witness(exists,true);Theorem witness=fol_exists_eliminate(premise);value=unary(op,p);
      Theorem inside=logic_rewrite_reverse(logic_and_left(witness),unary_approximation_index(p,a,reciprocal));
      Theorem equal=logic_from_truth(h,proof_equation(eq_reflexive(value))),law=set_image_membership(value,domain,body);
      Theorem ex=fol_exists_intro(get_thm(law)->f,p,bool_implications_conjoin(inside,equal));
      indexed=logic_rewrite_reverse(ex,law);
      member=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(h,rational),logic_and_right(witness)),cut_member(z,value));
      member=logic_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(z),rational_operation_cut(op,p,p)));
    }
    if(reciprocal)indexed=logic_rewrite_reverse(logic_or_intro(indexed,set_in(value,zero_case?image:single),!zero_case),set_union2_membership(value,single,image));
    branches[i]=family_introduce(z,family,value,indexed,member);
  }
  backward=reciprocal?logic_or_cases(alternatives,branches[0],branches[1]):branches[0];
  Theorem t=proof_congruence(sets.In,proof_refl(z),opened(lower,a,a));
  Theorem family_def=opened(named,a,a);
  Theorem unfold=proof_diagonal_congruence(sets.Bigunion,proof_congruence(sets.Image,family_def,proof_refl(unary(cut,context.Bvar0))));
  t=real_chain(t,proof_congruence(sets.In,proof_refl(z),unfold));
  t=real_chain(t,bool_implies_antisymm(forward,backward));
  for(int i=7;i>=0;--i)fol_fold_end(folds+i);
  return t;
}
/* These are definition equalities, not equivalences between two separately
 * constructed arithmetic objects. Package once with projected formals. */
static Theorem unary_supremum_definition(Symbol a,bool reciprocal) {
  Symbol family=reciprocal?require_real_inverse_family(state):require_real_neg_family(state);
  Symbol lower=reciprocal?require_real_inverse_lower_set(state):require_real_neg_lower_set(state);
  Symbol f=unary(family,a),enc=require_real_encode(state);
  return real_chain(opened(require_real_sup(state),f,f),proof_diagonal_congruence(enc,proof_symm(opened(lower,a,a))));
}
static Theorem negation_definition_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  return real_chain(opened(require_real_neg(state),a,a),unary_supremum_definition(unary(require_real_cut(state),a),false));
}
static Theorem negation_definition(Symbol a) {
  const ProofRecipe r={.library=true,.name="real negation definition.v1",.arity=3,.equation=true,.derive=negation_definition_schema};
  return proof_recipe_apply(&r,a,Y,Y);
}
static Theorem inverse_definition_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol neg=require_real_neg(state),cut=require_real_cut(state);
  Theorem t=opened(require_real_inv(state),a,a);ThmBody outer=real_application(get_thm(t)->f,conditional.Ite),items=real_application(outer.y,boolean.Pair);
  ThmBody inner=real_application(items.y,conditional.Ite);
  Theorem positive=unary_supremum_definition(unary(cut,a),true);
  Theorem negative=proof_diagonal_congruence(neg,unary_supremum_definition(unary(cut,unary(neg,a)),true));
  return real_chain(t,ite_rewrite(proof_refl(outer.x),proof_refl(items.x),ite_rewrite(proof_refl(inner.x),positive,negative)));
}
static Theorem inverse_definition(Symbol a) {
  const ProofRecipe r={.library=true,.name="real inverse definition.v1",.arity=3,.equation=true,.derive=inverse_definition_schema};
  return proof_recipe_apply(&r,a,Y,Y);
}
