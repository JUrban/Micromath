/* Involution of the positive reciprocal cut. A positive member is an
 * explicit premise, so no repeated search for such a member is needed. */
static Theorem inverse_cut_involution(void) {
  const char *deps[]={"rat-inv-strict-antitone","rat-inv-involution","rat-inv-positive","rat-less-transitive","rat-less-le-transitive","rat-le-less-transitive"};
  for(unsigned i=0;i<6;++i)require_rational_theorem(state,rational_challenge(deps[i]));
  Symbol a=X,p=Y,valid=require_dedekind_cut(state),op=require_real_inverse_lower_set(state),inv=require_rational_inv(state);
  Symbol less=require_rational_less(state),le=require_rational_le(state),rat=require_rational(state),zero=boolean.False;
  fol_prove_unary(valid);fol_prove_unary(op);fol_prove_unary(inv);fol_prove_unary(rat);fol_prove_constant(require_rational_set(state));
  const ProofRecipe exterior_recipe={.library=true,.name="real reciprocal lower set exterior.v1",.arity=2,.derive=inverse_exterior_schema};
  proof_recipe_library_template(&exterior_recipe);
  Symbol ops[]={valid,op,inv,less,le,rat};FolFold folds[6];
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol ia=unary(op,a),value=unary(op,ia),g=and(unary(valid,a),and(set_in(p,a),term(less,zero,p)));
  Theorem subsets[2];Symbol z=set_subset_witness(value,a),h=and(g,set_in(z,value));
  Theorem parts=logic_rewrite(logic_extract(h,set_in(z,value)),inverse_cut_member(z,ia)),rational=logic_and_left(parts),alternatives=logic_and_right(parts);
  ThmBody cases=real_application(get_thm(alternatives)->y,boolean.Or);Theorem branches[2];
  Symbol local=and(h,cases.x);
  Theorem below=rat_use("rat-less-transitive",term(boolean.Pair,z,zero),p,bool_implications_conjoin(logic_extract(local,cases.x),logic_extract(local,term(less,zero,p))));
  branches[0]=cut_lower(a,p,z,logic_extract(local,unary(valid,a)),logic_extract(local,set_in(p,a)),logic_weaken(local,rational),below);
  local=and(h,cases.y);Symbol goal=set_in(z,a),contrary=and(local,unary(boolean.Not,goal));
  InverseWitness w=inverse_witness(logic_extract(contrary,cases.y));
  Theorem outside=bool_implications_conjoin(logic_weaken(contrary,rational),logic_extract(contrary,unary(boolean.Not,goal)));
  Theorem order=cut_upper(a,p,z,logic_extract(contrary,unary(valid,a)),logic_extract(contrary,set_in(p,a)),outside);
  Theorem zp=rat_use("rat-less-le-transitive",term(boolean.Pair,zero,p),z,bool_implications_conjoin(logic_extract(contrary,term(less,zero,p)),order));
  Theorem ip=rat_use("rat-inv-positive",w.a,w.a,logic_and_left(logic_and_right(w.condition)));
  below=rat_use("rat-inv-strict-antitone",z,unary(inv,w.a),bool_implications_conjoin(bool_implications_conjoin(zp,ip),w.below));
  Theorem simplify=proof_congruence(less,rational_equation(state,"rat-inv-involution",w.a,w.a),proof_refl(unary(inv,z)));
  simplify=real_chain(simplify,rational_comparison_normalize_first(state,less,w.a,unary(inv,z)));
  below=logic_rewrite(matched(below,get_thm(simplify)->out),simplify);
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),z,z));
  Theorem rz=logic_rewrite_reverse(matched(logic_weaken(contrary,rational),get_thm(carrier)->f),carrier);
  Theorem condition=bool_implications_conjoin(rz,bool_implications_conjoin(zp,logic_and_right(outside)));
  carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),w.a,w.a));
  Theorem rw=logic_rewrite(matched(logic_and_left(w.condition),get_thm(carrier)->out),carrier);
  Theorem member=inverse_positive_intro(w.a,a,(InverseWitness){z,condition,below},rw,below);
  branches[1]=classical(local,goal,member,logic_and_right(logic_and_right(w.condition)));
  subsets[0]=set_subset_intro(value,a,logic_curry(logic_or_cases(alternatives,branches[0],branches[1])));

  z=set_subset_witness(a,value);h=and(g,set_in(z,a));Symbol negative=term(less,z,zero);
  Theorem typed=logic_extract(h,unary(valid,a));member=logic_extract(h,set_in(z,a));
  rational=cut_member_rational(a,z,typed,member);
  local=and(h,negative);branches[0]=inverse_negative_intro(z,ia,logic_weaken(local,rational),logic_extract(local,negative));
  local=and(h,unary(boolean.Not,negative));
  Theorem nonnegative=logic_rewrite(logic_extract(local,unary(boolean.Not,negative)),proof_diagonal_congruence(boolean.Not,opened(less,z,zero)));
  nonnegative=logic_rewrite(nonnegative,proof_equation_symm(proof_instantiate(boolean.involution,term(le,zero,z),Y)));
  Theorem next=fol_all_eliminate(cut_property(logic_weaken(local,typed),4),z);ThmBody implication=real_application(get_thm(next)->y,boolean.Impl);
  next=logic_apply(next,matched(logic_weaken(local,member),implication.x));
  Symbol t=fol_witness(get_thm(next)->y,true);Theorem higher=fol_exists_eliminate(next);
  Theorem positive=rat_use("rat-le-less-transitive",term(boolean.Pair,zero,z),t,bool_implications_conjoin(nonnegative,logic_and_right(higher)));
  outside=inverse_exterior(a,t,logic_weaken(local,typed),logic_and_left(higher),positive);
  Symbol it=unary(inv,t);
  carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),it,it));
  condition=bool_implications_conjoin(logic_rewrite_reverse(matched(logic_and_left(outside),get_thm(carrier)->f),carrier),logic_and_right(outside));
  simplify=proof_congruence(less,proof_refl(z),rational_equation(state,"rat-inv-involution",t,t));
  simplify=real_chain(simplify,rational_comparison_normalize_second(state,less,z,t));
  below=logic_rewrite_reverse(matched(logic_and_right(higher),get_thm(simplify)->f),simplify);
  branches[1]=inverse_positive_intro(z,ia,(InverseWitness){it,condition,below},logic_weaken(local,rational),below);
  member=logic_or_cases(logic_from_truth(h,proof_symm(bool_or_complement(negative))),branches[0],branches[1]);
  subsets[1]=set_subset_intro(a,value,logic_curry(member));
  Theorem result=logic_rewrite(bool_implications_conjoin(subsets[0],subsets[1]),set_extensionality(value,a));
  for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  return proof_equation(result);
}

/* Zero itself witnesses that a positive reciprocal cut is strictly above
 * the zero cut. This avoids constructing a positive midpoint. */
static Theorem inverse_cut_positive(void) {
  approximation_membership_prepare();
  const char *deps[]={"rat-inv-positive","rat-less-le-transitive","rat-less-irreflexive"};
  for(unsigned i=0;i<3;++i)require_rational_theorem(state,rational_challenge(deps[i]));
  Symbol a=X,p=Y,valid=require_dedekind_cut(state),op=require_real_inverse_lower_set(state),inv=require_rational_inv(state),less=require_rational_less(state);
  fol_prove_unary(valid);fol_prove_unary(op);fol_prove_unary(inv);fol_prove_unary(require_rational_cut(state));fol_prove_unary(require_rational(state));fol_prove_constant(require_rational_set(state));
  Symbol zero=boolean.False,c0=unary(require_rational_cut(state),zero),g=and(unary(valid,a),and(set_in(p,a),term(less,zero,p)));
  RationalCalculator *calculator=rational_calculator_begin(state);
  Theorem zero_rational=real_chain(rat_fact("to-rat-closed",zero,zero),proof_diagonal_congruence(require_rational(state),rational_number_normalized(calculator,(RationalNumber){zero,boolean.True})));
  Symbol ops[]={valid,op,inv,less,require_rational(state),require_rational_cut(state)};FolFold folds[6];
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem typed=logic_extract(g,unary(valid,a)),outside=cut_outside(a,typed);
  Symbol w=set_subset_witness(require_rational_set(state),a);
  Theorem order=cut_upper(a,p,w,typed,logic_extract(g,set_in(p,a)),outside);
  Theorem positive=rat_use("rat-less-le-transitive",term(boolean.Pair,zero,p),w,bool_implications_conjoin(logic_extract(g,term(less,zero,p)),order));
  Theorem below=rat_use("rat-inv-positive",w,w,positive);
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),w,w));
  Theorem rational=logic_rewrite_reverse(matched(logic_and_left(outside),get_thm(carrier)->f),carrier);
  Theorem condition=bool_implications_conjoin(rational,bool_implications_conjoin(positive,logic_and_right(outside)));
  Theorem member=inverse_positive_intro(zero,a,(InverseWitness){w,condition,below},logic_from_truth(g,zero_rational),below);
  Theorem denied=logic_from_truth(g,rat_fact("rat-less-irreflexive",zero,zero));
  Theorem notmember=real_chain(proof_diagonal_congruence(boolean.Not,cut_member(zero,zero)),bool_not_and(unary(require_rational(state),zero),term(less,zero,zero)));
  denied=logic_rewrite_reverse(logic_or_intro(denied,unary(boolean.Not,unary(require_rational(state),zero)),true),notmember);
  Theorem result=set_subset_refute(unary(op,a),c0,zero,member,denied);
  for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  rational_calculator_end(calculator);return proof_equation(result);
}
