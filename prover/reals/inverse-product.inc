/* Keep the upper bound independent of approximation and positivity of A.
 * Only the product's positive witness branch needs reciprocal arithmetic. */
static Theorem inverse_product_upper(void) {
  product_membership_prepare();
  const char *deps[]={"rat-less-transitive","rat-less-le-transitive","rat-less-le","rat-inv-positive","rat-mul-inv","rat-mul-comm","rat-less-irreflexive","rat-positive-scale","rat-le-scale"};
  for(unsigned i=0;i<9;++i)require_rational_theorem(state,rational_challenge(deps[i]));
  Symbol a=X,valid=require_dedekind_cut(state),raw=require_real_product_lower_set(state),invcut=require_real_inverse_lower_set(state);
  Symbol rc=require_rational_cut(state),inv=require_rational_inv(state),mul=require_rational_mul(state),less=require_rational_less(state),zero=boolean.False,one=boolean.True;
  Symbol ops[]={valid,raw,invcut,rc,inv,mul,less,require_rational_le(state),require_rational(state)};FolFold folds[9];
  for(unsigned i=0;i<9;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol ia=unary(invcut,a),left=term(raw,a,ia),right=unary(rc,one),g=unary(valid,a),z=set_subset_witness(left,right),h=and(g,set_in(z,left));
  Theorem parts=logic_rewrite(logic_extract(h,set_in(z,left)),product_member(z,a,ia));
  Theorem alternatives=logic_and_right(parts),branches[2];ThmBody cases=real_application(get_thm(alternatives)->y,boolean.Or);
  Symbol local=and(h,cases.x);
  RationalCalculator *calculator=rational_calculator_begin(state);
  Theorem one_positive=real_chain(rational_natural_not_le_zero(calculator,one),proof_symm(opened(less,zero,one)));
  branches[0]=rat_use("rat-less-transitive",term(boolean.Pair,z,zero),one,bool_implications_conjoin(logic_extract(local,cases.x),logic_from_truth(local,one_positive)));
  rational_calculator_end(calculator);
  local=and(h,cases.y);ProductWitness w=product_witness(logic_extract(local,cases.y));
  Theorem reciprocal_law=inverse_cut_member(w.b,a);
  Theorem reciprocal=logic_rewrite(matched(w.second,get_thm(reciprocal_law)->out),reciprocal_law);
  Theorem choices=logic_and_right(reciprocal),inner[2];ThmBody either=real_application(get_thm(choices)->y,boolean.Or);
  Symbol k=and(local,either.x);
  Theorem weak=rat_use("rat-less-le",zero,w.b,logic_weaken(k,w.positive_b));
  Theorem denied=logic_rewrite(logic_extract(k,either.x),opened(less,w.b,zero));
  inner[0]=logic_contradiction(weak,matched(denied,unary(boolean.Not,get_thm(weak)->y)),term(less,z,one));
  k=and(local,either.y);InverseWitness v=inverse_witness(logic_extract(k,either.y));
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),v.a,v.a));
  Theorem outside=bool_implications_conjoin(logic_rewrite(matched(logic_and_left(v.condition),get_thm(carrier)->out),carrier),logic_and_right(logic_and_right(v.condition)));
  Theorem order=cut_upper(a,w.a,v.a,logic_extract(k,g),logic_weaken(k,w.first),outside);
  Theorem pv=logic_and_left(logic_and_right(v.condition)),pi=rat_use("rat-inv-positive",v.a,v.a,pv);
  Symbol iv=unary(inv,v.a),product=term(mul,w.a,w.b);
  Theorem below=rational_scale_positive(state,w.b,iv,w.a,v.below,logic_weaken(k,w.positive_a));
  below=logic_rewrite(below,proof_congruence(less,rational_equation(state,"rat-mul-comm",w.b,w.a),rational_equation(state,"rat-mul-comm",iv,w.a)));
  Theorem upper=rational_scale_nonnegative(state,w.a,v.a,iv,order,rat_use("rat-less-le",zero,iv,pi));
  below=rat_use("rat-less-le-transitive",term(boolean.Pair,product,term(mul,w.a,iv)),term(mul,v.a,iv),bool_implications_conjoin(below,upper));
  Theorem unit=rat_use("rat-mul-inv",v.a,v.a,rational_positive_nonzero(state,v.a,pv));
  Theorem change=fol_object_congruence(unit,term(less,ctx_lift(product),context.Bvar0));
  below=logic_eq_rewrite(matched(below,real_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  inner[1]=rat_use("rat-less-transitive",term(boolean.Pair,z,product),one,bool_implications_conjoin(logic_weaken(k,w.below),below));
  branches[1]=logic_or_cases(choices,inner[0],inner[1]);
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),logic_or_cases(alternatives,branches[0],branches[1])),cut_member(z,one));
  Theorem result=set_subset_intro(left,right,logic_curry(member));
  for(int i=8;i>=0;--i)fol_fold_end(folds+i);
  return proof_equation(result);
}

/* The mesh theorem is used once; all remaining arithmetic is supplied by
 * the ordered-field approximation lemma. */
static Theorem inverse_product_identity(void) {
  const char *rdeps[]={"rat-relative-gap","rat-le-reflexive","rat-product-dense","rat-inv-positive","rat-add-closed","rat-sub-add","rat-add-assoc","rat-add-neg","rat-add-zero","to-rat-identity"};
  for(unsigned i=0;i<sizeof(rdeps)/sizeof(*rdeps);++i)require_rational_theorem(state,rational_challenge(rdeps[i]));
  const char *deps[]={"cut-inverse-product-upper","cut-step-boundary"};
  for(unsigned i=0;i<2;++i)require_real_theorem(state,real_challenge(deps[i]));
  Symbol a=X,valid=require_dedekind_cut(state),raw=require_real_product_lower_set(state),invcut=require_real_inverse_lower_set(state),rc=require_rational_cut(state);
  Symbol less=require_rational_less(state),le=require_rational_le(state),add=require_rational_add(state),sub=require_rational_sub(state),mul=require_rational_mul(state),mid=require_rational_midpoint(state),inv=require_rational_inv(state),zero=boolean.False,one=boolean.True;
  Symbol ops[]={valid,raw,invcut,rc,less,le,add,sub,mul,mid,inv,require_rational(state)};FolFold folds[12];
  for(unsigned i=0;i<12;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol c0=unary(rc,zero),c1=unary(rc,one),ia=unary(invcut,a),product=term(raw,a,ia),g=and(unary(valid,a),unary(boolean.Not,set_subset(a,c0)));
  Theorem typed=logic_extract(g,unary(valid,a)),anchor=cut_positive_member(a,typed,logic_extract(g,unary(boolean.Not,set_subset(a,c0))));
  Symbol b=real_application(get_thm(logic_and_left(anchor))->y,sets.In).x;
  Theorem upper=real_use("cut-inverse-product-upper",a,a,typed);
  Symbol z=set_subset_witness(c1,product),h=and(g,set_in(z,c1)),negative=term(less,z,zero);
  Theorem input=logic_rewrite(logic_extract(h,set_in(z,c1)),cut_member(z,one)),branches[2];
  Symbol local=and(h,negative);
  branches[0]=product_negative_intro(z,a,ia,logic_weaken(local,logic_and_left(input)),logic_extract(local,negative));
  local=and(h,unary(boolean.Not,negative));
  Theorem nonnegative=logic_rewrite(logic_extract(local,unary(boolean.Not,negative)),proof_diagonal_congruence(boolean.Not,opened(less,z,zero)));
  nonnegative=logic_rewrite(nonnegative,proof_equation_symm(proof_instantiate(boolean.involution,term(le,zero,z),Y)));
  Theorem interval=bool_implications_conjoin(nonnegative,logic_weaken(local,logic_and_right(input)));
  Theorem facts=bool_implications_conjoin(logic_weaken(local,logic_and_right(anchor)),bool_implications_conjoin(interval,logic_from_truth(local,rat_fact("rat-le-reflexive",b,b))));
  Theorem initial=rat_use("rat-relative-gap",term(boolean.Pair,b,z),b,facts);
  Symbol delta=term(mul,term(sub,one,z),term(mid,zero,b));
  Theorem boundary=real_use("cut-step-boundary",a,delta,bool_implications_conjoin(logic_weaken(local,typed),logic_and_left(initial)));
  Symbol p=fol_witness(get_thm(boundary)->y,true);boundary=fol_exists_eliminate(boundary);
  Symbol r=term(add,p,delta),ir=unary(inv,r);
  Theorem prational=cut_member_rational(a,p,logic_weaken(local,typed),logic_and_left(boundary));
  Theorem outside=bool_implications_conjoin(logic_from_truth(local,rat_fact("rat-add-closed",p,delta)),logic_and_right(boundary));
  Theorem br=cut_upper(a,b,r,logic_weaken(local,typed),logic_weaken(local,logic_and_left(anchor)),outside);
  facts=bool_implications_conjoin(logic_weaken(local,logic_and_right(anchor)),bool_implications_conjoin(interval,br));
  Theorem approximation=logic_and_right(rat_use("rat-relative-gap",term(boolean.Pair,b,z),r,facts));
  Theorem rpositive=logic_and_left(approximation),tail=logic_and_right(approximation),ppositive=logic_and_left(tail),below=logic_and_right(tail);
  Theorem cancel=opened(sub,r,delta);
  cancel=real_chain(cancel,rational_equation(state,"rat-add-assoc",term(boolean.Pair,p,delta),unary(require_rational_neg(state),delta)));
  cancel=real_chain(cancel,proof_congruence(add,proof_refl(p),rational_equation(state,"rat-add-neg",delta,delta)));
  cancel=real_chain(cancel,rational_equation(state,"rat-add-zero",p,p));
  Theorem same=equal_chain(exact_under(local,cancel),rat_use("to-rat-identity",p,p,prational));
  Theorem change=fol_object_congruence(same,term(less,zero,context.Bvar0));
  ppositive=logic_eq_rewrite(matched(ppositive,real_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  change=fol_object_congruence(same,term(less,ctx_lift(z),term(mul,context.Bvar0,ctx_lift(ir))));
  below=logic_eq_rewrite(matched(below,real_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem ipositive=rat_use("rat-inv-positive",r,r,rpositive);
  Theorem smaller=rat_use("rat-product-dense",term(boolean.Pair,p,ir),z,bool_implications_conjoin(bool_implications_conjoin(ppositive,ipositive),below));
  Symbol pair=fol_witness(get_thm(smaller)->y,true),u=unary(boolean.P0,pair),v=unary(boolean.P1,pair);
  smaller=fol_exists_eliminate(smaller);Theorem types=logic_and_left(smaller),bounds=logic_and_right(smaller),ub=logic_and_left(bounds),rest=logic_and_right(bounds),vb=logic_and_left(rest);
  Theorem mu=cut_lower(a,p,u,logic_weaken(local,typed),logic_and_left(boundary),logic_and_left(types),logic_and_right(ub));
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),r,r));
  Theorem condition=bool_implications_conjoin(logic_rewrite_reverse(matched(logic_and_left(outside),get_thm(carrier)->f),carrier),bool_implications_conjoin(rpositive,logic_and_right(outside)));
  Theorem mv=inverse_positive_intro(v,a,(InverseWitness){r,condition,logic_and_right(vb)},logic_and_right(types),logic_and_right(vb));
  ProductWitness witness={u,v,mu,mv,logic_and_left(ub),logic_and_left(vb),logic_and_right(rest)};
  branches[1]=product_positive_intro(z,a,ia,witness,logic_weaken(local,logic_and_left(input)),witness.below);
  Theorem member=logic_or_cases(logic_from_truth(h,proof_symm(bool_or_complement(negative))),branches[0],branches[1]);
  Theorem lower=set_subset_intro(c1,product,logic_curry(member));
  Theorem result=logic_rewrite(bool_implications_conjoin(upper,lower),set_extensionality(product,c1));
  for(int i=11;i>=0;--i)fol_fold_end(folds+i);
  return proof_equation(result);
}
