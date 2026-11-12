/* Multiplication by the unit cut, followed by the signed reconstruction. */
static Theorem product_unit_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  const char *deps[]={"rat-product-dense","rat-positive-product","rat-less-transitive","rat-le-less-transitive","rat-mul-one","rat-mul-comm"};
  for(unsigned i=0;i<6;++i)require_rational_theorem(state,rational_challenge(deps[i]));
  number_set_rational_membership(state);
  Symbol raw=require_real_product_lower_set(state),rc=require_rational_cut(state),mul=require_rational_mul(state),less=require_rational_less(state),le=require_rational_le(state),valid=require_dedekind_cut(state),rat=require_rational(state),zero=boolean.False,one=boolean.True,q=require_rational_set(state);
  fol_prove_unary(rc);fol_prove_unary(valid);fol_prove_unary(rat);fol_prove_constant(q);
  Symbol ops[]={raw,rc,mul,less,le,valid,rat,q};FolFold folds[8];for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol c0=unary(rc,zero),c1=unary(rc,one),value=term(raw,a,c1),g=and(unary(valid,a),set_subset(c0,a));Theorem subsets[2];
  Symbol z=set_subset_witness(value,a),h=and(g,set_in(z,value));
  Theorem parts=logic_rewrite(logic_extract(h,set_in(z,value)),product_member(z,a,c1)),alternatives=logic_and_right(parts),branches[2];
  ThmBody cases=real_application(get_thm(alternatives)->y,boolean.Or);Symbol local=and(h,cases.x);
  Theorem zero_member=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(local,logic_and_left(parts)),logic_extract(local,cases.x)),cut_member(z,zero));
  branches[0]=logic_apply(bool_implication_transitive(logic_extract(local,set_subset(c0,a)),set_subset_eliminate(z,c0,a)),zero_member);
  local=and(h,cases.y);ProductWitness w=product_witness(logic_extract(local,cases.y));
  Theorem second=logic_rewrite(w.second,cut_member(w.b,one));
  Theorem scaled=rational_scale_positive(state,w.b,one,w.a,logic_and_right(second),w.positive_a);
  Theorem unit=real_chain(rational_equation(state,"rat-mul-comm",one,w.a),rational_equation(state,"rat-mul-one",w.a,w.a));
  Theorem compare=proof_congruence(less,rational_equation(state,"rat-mul-comm",w.b,w.a),unit);
  scaled=logic_rewrite(matched(scaled,get_thm(compare)->out),compare);
  scaled=logic_rewrite(scaled,rational_comparison_normalize_second(state,less,term(mul,w.a,w.b),w.a));
  Theorem below=rat_use("rat-less-transitive",term(boolean.Pair,z,term(mul,w.a,w.b)),w.a,bool_implications_conjoin(w.below,scaled));
  branches[1]=cut_lower(a,w.a,z,logic_extract(local,unary(valid,a)),w.first,logic_weaken(local,logic_and_left(parts)),below);
  Theorem member=logic_or_cases(alternatives,branches[0],branches[1]);
  subsets[0]=set_subset_intro(value,a,logic_curry(member));

  z=set_subset_witness(a,value);h=and(g,set_in(z,a));Symbol negative=term(less,z,zero);
  Theorem typed=logic_extract(h,unary(valid,a));member=logic_extract(h,set_in(z,a));
  Theorem rational=cut_member_rational(a,z,typed,member);
  local=and(h,negative);branches[0]=product_negative_intro(z,a,c1,logic_weaken(local,rational),logic_extract(local,negative));
  local=and(h,unary(boolean.Not,negative));
  Theorem nonnegative=logic_rewrite(logic_extract(local,unary(boolean.Not,negative)),proof_diagonal_congruence(boolean.Not,opened(less,z,zero)));
  nonnegative=logic_rewrite(nonnegative,proof_equation_symm(proof_instantiate(boolean.involution,term(le,zero,z),Y)));
  Theorem next=fol_all_eliminate(cut_property(logic_weaken(local,typed),4),z);ThmBody implication=real_application(get_thm(next)->y,boolean.Impl);
  next=logic_apply(next,matched(logic_weaken(local,member),implication.x));Symbol larger=fol_witness(get_thm(next)->y,true);Theorem witness=fol_exists_eliminate(next);
  Theorem positive=rat_use("rat-le-less-transitive",term(boolean.Pair,zero,z),larger,bool_implications_conjoin(nonnegative,logic_and_right(witness)));
  RationalCalculator *calculator=rational_calculator_begin(state);Theorem one_positive=real_chain(rational_natural_not_le_zero(calculator,one),proof_symm(opened(less,zero,one)));
  unit=real_chain(proof_congruence(less,proof_refl(z),rational_equation(state,"rat-mul-one",larger,larger)),rational_comparison_normalize_second(state,less,z,larger));
  below=logic_rewrite_reverse(logic_and_right(witness),unit);
  Theorem exists=rat_use("rat-product-dense",term(boolean.Pair,larger,one),z,bool_implications_conjoin(bool_implications_conjoin(positive,logic_from_truth(local,one_positive)),below));
  rational_calculator_end(calculator);
  Symbol pair=fol_witness(get_thm(exists)->y,true),u=unary(boolean.P0,pair),v=unary(boolean.P1,pair);
  Theorem candidates=fol_exists_eliminate(exists),types=logic_and_left(candidates),bounds=logic_and_right(candidates),ub=logic_and_left(bounds),tail=logic_and_right(bounds),vb=logic_and_left(tail);
  Theorem mu=cut_lower(a,larger,u,logic_weaken(local,typed),logic_and_left(witness),logic_and_left(types),logic_and_right(ub));
  Theorem mv=logic_rewrite_reverse(bool_implications_conjoin(logic_and_right(types),logic_and_right(vb)),cut_member(v,one));
  w=(ProductWitness){u,v,mu,mv,logic_and_left(ub),logic_and_left(vb),logic_and_right(tail)};
  branches[1]=product_positive_intro(z,a,c1,w,logic_weaken(local,rational),w.below);
  member=logic_or_cases(logic_from_truth(h,proof_symm(bool_or_complement(negative))),branches[0],branches[1]);
  subsets[1]=set_subset_intro(a,value,logic_curry(member));
  Theorem result=logic_rewrite(bool_implications_conjoin(subsets[0],subsets[1]),set_extensionality(value,a));
  for(int i=7;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem real_pos_one(void) {
  Symbol pos=require_real_pos(state);RationalCalculator *calculator=rational_calculator_begin(state);RationalNumber one={boolean.True,boolean.True};
  Theorem t=proof_diagonal_congruence(pos,proof_symm(rational_number_normalized(calculator,one)));
  t=real_chain(t,real_exact("real-pos-rational",boolean.True,boolean.True));
  t=real_chain(t,rational_natural_positive_part(calculator,boolean.True));
  rational_calculator_end(calculator);return t;
}
static Theorem positive_mul_one_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  const char *deps[]={"real-cut-valid","real-encode-cut","real-pos-valid","real-normalize","real-min-absorption","real-le-min","real-max-comm","real-pos-rational"};
  for(unsigned i=0;i<8;++i)require_real_theorem(state,real_challenge(deps[i]));
  Symbol op=require_real_positive_mul(state),raw=require_real_product_lower_set(state),cut=require_real_cut(state),enc=require_real_encode(state),pos=require_real_pos(state),le=require_real_le(state),zero=boolean.False,one=boolean.True;
  Symbol ops[]={op,raw,cut,enc,pos,le};for(unsigned i=2;i<5;++i)fol_prove_unary(ops[i]);for(unsigned i=0;i<6;++i)proof_recipes_add_constructor(ops[i]);
  const ProofRecipe r={.library=true,.name="real product lower set unit.v1",.arity=3,.derive=product_unit_schema};
  proof_recipe_library_template(&r);
  Symbol px=unary(pos,x),a=unary(cut,px);
  RationalCalculator *calculator=rational_calculator_begin(state);
  Theorem c0=real_chain(proof_diagonal_congruence(cut,proof_symm(rational_number_normalized(calculator,(RationalNumber){zero,one}))),decode_rational(zero));
  Theorem c1=proof_diagonal_congruence(cut,real_pos_one());
  c1=real_chain(c1,proof_diagonal_congruence(cut,proof_symm(rational_number_normalized(calculator,(RationalNumber){one,one}))));
  c1=real_chain(c1,decode_rational(one));rational_calculator_end(calculator);
  Theorem subset=real_chain(positive_nonnegative(x),comparison_cuts(le,zero,px));
  subset=real_chain(subset,proof_congruence(sets.Subset,c0,proof_refl(a)));
  Theorem premises=bool_implications_conjoin(logic_from_truth(boolean.True,real_fact("real-cut-valid",px,px)),logic_from_truth(boolean.True,subset));
  Theorem law=proof_recipe_apply(&r,a,Y,Y);
  Theorem unit=exact_truth(logic_close(bool_implication_transitive(matched(premises,get_thm(law)->x),law)));
  Theorem t=real_chain(positive_product_definition(x,one),proof_diagonal_congruence(enc,proof_congruence(raw,proof_refl(a),c1)));
  t=real_chain(t,proof_diagonal_congruence(enc,unit));
  t=real_chain(t,real_exact("real-encode-cut",px,px));
  Theorem normal=exact_truth(logic_close(real_use("real-normalize",px,px,logic_from_truth(boolean.True,real_fact("real-pos-valid",x,x)))));
  return real_chain(t,normal);
}
static Theorem positive_mul_one(Symbol x) {
  const ProofRecipe r={.library=true,.name="real positive multiplication unit.v1",.arity=3,.equation=true,.derive=positive_mul_one_schema};
  return proof_recipe_apply(&r,x,Y,Y);
}
static Theorem positive_mul_vanishing(Symbol a,Symbol b,Theorem part_zero) {
  Symbol raw=require_real_product_lower_set(state),cut=require_real_cut(state),enc=require_real_encode(state),pos=require_real_pos(state),zero=boolean.False;
  Theorem p0=real_chain(opened(pos,zero,zero),real_exact("real-max-idempotent",zero,zero));p0=real_chain(p0,real_zero_normalized());
  Theorem change=proof_diagonal_congruence(cut,real_chain(part_zero,proof_symm(p0)));
  Theorem t=real_chain(positive_product_definition(a,b),proof_diagonal_congruence(enc,proof_congruence(raw,proof_refl(unary(cut,unary(pos,a))),change)));
  t=real_chain(t,proof_symm(positive_product_definition(a,zero)));return real_chain(t,positive_mul_zero(a));
}
static Theorem real_positive_negative_one(void) {
  Symbol pos=require_real_pos(state),neg=require_real_neg(state),rp=require_rational_pos(state),rn=require_rational_neg(state),one=boolean.True;
  RationalCalculator *calculator=rational_calculator_begin(state);
  Theorem n=real_chain(proof_diagonal_congruence(neg,proof_symm(rational_number_normalized(calculator,(RationalNumber){one,one}))),real_exact("real-neg-rational",one,one));
  n=real_chain(n,proof_symm(rational_operation_normalized(state,rn,one,one)));
  Theorem t=real_chain(proof_diagonal_congruence(pos,n),real_exact("real-pos-rational",unary(rn,one),unary(rn,one)));
  Symbol negative_part=unary(rp,unary(rn,one));
  Symbol add=require_rational_add(state),sub=require_rational_sub(state),n1=unary(rn,one);
  Theorem double_neg=real_chain(rational_equation(state,"rat-neg-involution",one,one),rational_number_normalized(calculator,(RationalNumber){one,one}));
  Theorem positive_one=real_chain(proof_diagonal_congruence(rp,double_neg),rational_natural_positive_part(calculator,one));
  Theorem lhs=proof_congruence(sub,proof_refl(negative_part),positive_one);
  Theorem decomposition=real_chain(proof_symm(lhs),rational_equation(state,"rat-pos-decompose",n1,n1));
  decomposition=real_chain(decomposition,rational_operation_normalized(state,rn,one,one));
  Theorem shifted=proof_congruence(add,decomposition,proof_refl(one));
  Theorem cancelled=real_chain(rational_equation(state,"rat-sub-add",negative_part,one),rational_operation_normalized(state,rp,n1,n1));
  Theorem zero=real_chain(proof_symm(cancelled),shifted);
  zero=real_chain(zero,rational_equation(state,"rat-add-comm",n1,one));
  zero=real_chain(zero,rational_equation(state,"rat-add-neg",one,one));
  t=real_chain(t,zero);rational_calculator_end(calculator);return t;
}
static Theorem multiplication_one(void) {
  Symbol op=require_real_mul(state),neg=require_real_neg(state),pos=require_real_pos(state),add=require_real_add(state),sub=require_real_sub(state),one=boolean.True,zero=boolean.False;
  fol_prove_unary(neg);fol_prove_unary(pos);Symbol nx=unary(neg,X),n1=unary(neg,one),px=unary(pos,X),pnx=unary(pos,nx);
  Theorem part_zero=real_positive_negative_one();
  Theorem first=proof_congruence(add,positive_mul_one(X),positive_mul_vanishing(nx,n1,part_zero));
  first=real_chain(first,real_exact("real-add-zero",px,px));
  first=real_chain(first,exact_truth(logic_close(real_use("real-normalize",px,px,logic_from_truth(boolean.True,real_fact("real-pos-valid",X,X))))));
  Theorem second=proof_congruence(add,positive_mul_vanishing(X,n1,part_zero),positive_mul_one(nx));
  second=real_chain(second,real_exact("real-add-comm",zero,pnx));
  second=real_chain(second,real_exact("real-add-zero",pnx,pnx));
  second=real_chain(second,exact_truth(logic_close(real_use("real-normalize",pnx,pnx,logic_from_truth(boolean.True,real_fact("real-pos-valid",nx,nx))))));
  Theorem t=real_chain(opened(op,X,one),proof_congruence(sub,first,second));
  return eq_introduce(real_chain(t,real_exact("real-positive-decomposition",X,X)));
}
