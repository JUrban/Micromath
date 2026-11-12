/* Regroup witnesses directly in positive real multiplication. */
static Theorem positive_product_regroup_schema(Symbol z,Symbol pair,Symbol c) {
  Symbol a=unary(boolean.P0,pair),b=unary(boolean.P1,pair),op=require_real_positive_mul(state);
  Symbol mul=require_rational_mul(state),less=require_rational_less(state),zero=boolean.False;
  Symbol ab=term(op,a,b),bc=term(op,b,c),left=term(op,ab,c),g=positive_lower(z,left);
  Theorem parts=logic_rewrite(logic_assume(g),positive_product_lower(z,ab,c));
  Theorem rational=logic_and_left(parts),alternatives=logic_and_right(parts),branches[2];
  ThmBody cases=real_application(get_thm(alternatives)->y,boolean.Or);Symbol h=and(g,cases.x);
  branches[0]=positive_product_negative_intro(z,a,bc,logic_weaken(h,rational),logic_extract(h,cases.x));
  h=and(g,cases.y);ProductWitness outer=product_witness(logic_extract(h,cases.y));
  Theorem innerparts=logic_rewrite(outer.first,positive_product_lower(outer.a,a,b)),innercases=logic_and_right(innerparts),innerbranches[2];
  ThmBody either=real_application(get_thm(innercases)->y,boolean.Or);Symbol local=and(h,either.x);
  Theorem impossible=rat_use("rat-less-transitive",term(boolean.Pair,zero,outer.a),zero,
    bool_implications_conjoin(logic_weaken(local,outer.positive_a),logic_extract(local,either.x)));
  innerbranches[0]=logic_contradiction(impossible,logic_from_truth(local,rat_fact("rat-less-irreflexive",zero,zero)),positive_lower(z,term(op,a,bc)));
  local=and(h,either.y);ProductWitness inner=product_witness(logic_extract(local,either.y));
  Symbol uv=term(mul,inner.a,inner.b),vw=term(mul,inner.b,outer.b);
  Theorem scaled=rational_scale_positive(state,outer.a,uv,outer.b,inner.below,logic_weaken(local,outer.positive_b));
  Theorem below=rat_use("rat-less-transitive",term(boolean.Pair,z,term(mul,outer.a,outer.b)),term(mul,uv,outer.b),
    bool_implications_conjoin(logic_weaken(local,outer.below),scaled));
  below=logic_rewrite(below,proof_congruence(less,proof_refl(z),rational_equation(state,"rat-mul-assoc",term(boolean.Pair,inner.a,inner.b),outer.b)));
  Theorem positive=rat_use("rat-positive-product",inner.b,outer.b,bool_implications_conjoin(inner.positive_b,logic_weaken(local,outer.positive_b)));
  Theorem exists=rat_use("rat-product-dense",term(boolean.Pair,inner.a,vw),z,
    bool_implications_conjoin(bool_implications_conjoin(inner.positive_a,positive),below));
  Symbol chosen=fol_witness(get_thm(exists)->y,true),u=unary(boolean.P0,chosen),v=unary(boolean.P1,chosen);
  Theorem dense=fol_exists_eliminate(exists),types=logic_and_left(dense),bounds=logic_and_right(dense);
  Theorem ub=logic_and_left(bounds),tail=logic_and_right(bounds),vb=logic_and_left(tail);
  ProductWitness right={inner.b,outer.b,inner.second,logic_weaken(local,outer.second),inner.positive_b,logic_weaken(local,outer.positive_b),logic_and_right(vb)};
  Theorem member=positive_product_positive_intro(v,b,c,right,logic_and_right(types),right.below);
  scaled=rational_scale_positive(state,u,inner.a,v,logic_and_right(ub),logic_and_left(vb));
  below=rat_use("rat-less-transitive",term(boolean.Pair,z,term(mul,u,v)),term(mul,inner.a,v),bool_implications_conjoin(logic_and_right(tail),scaled));
  ProductWitness result={inner.a,v,inner.first,member,inner.positive_a,logic_and_left(vb),below};
  innerbranches[1]=positive_product_positive_intro(z,a,bc,result,logic_weaken(local,rational),below);
  branches[1]=logic_or_cases(innercases,innerbranches[0],innerbranches[1]);
  return logic_or_cases(alternatives,branches[0],branches[1]);
}
static Theorem positive_product_regroup(Symbol z,Symbol a,Symbol b,Symbol c,Theorem premise) {
  const ProofRecipe r={.library=true,.name="real positive product regroup.v1",.arity=3,.derive=positive_product_regroup_schema};
  Theorem law=proof_recipe_apply(&r,z,term(boolean.Pair,a,b),c);
  return bool_implication_transitive(matched(premise,get_thm(law)->x),law);
}
static Theorem positive_product_associative_member(Symbol z,void *data) {
  Symbol *v=data,a=v[0],b=v[1],c=v[2],op=require_real_positive_mul(state);
  Symbol left=term(op,term(op,a,b),c),right=term(op,a,term(op,b,c));
  Theorem forward=positive_product_regroup(z,a,b,c,logic_assume(positive_lower(z,left)));
  Theorem reverse=proof_trans(positive_mul_commutative(a,term(op,b,c)),proof_congruence(op,positive_mul_commutative(b,c),proof_refl(a)));
  Theorem premise=logic_rewrite(logic_assume(positive_lower(z,right)),proof_congruence(sets.In,proof_refl(z),proof_diagonal_congruence(require_real_cut(state),proof_diagonal_congruence(require_real_pos(state),reverse))));
  Theorem backward=positive_product_regroup(z,c,b,a,premise);
  reverse=proof_trans(proof_congruence(op,proof_refl(c),positive_mul_commutative(b,a)),positive_mul_commutative(c,term(op,a,b)));
  backward=logic_rewrite(backward,proof_congruence(sets.In,proof_refl(z),proof_diagonal_congruence(require_real_cut(state),proof_diagonal_congruence(require_real_pos(state),reverse))));
  return bool_implies_antisymm(forward,backward);
}
static Theorem positive_product_associativity(void) {
  positive_product_prepare();
  const char *deps[]={"rat-mul-assoc","rat-mul-comm","rat-less-transitive","rat-less-irreflexive","rat-positive-product","rat-product-dense","rat-less-scale"};
  for(unsigned i=0;i<7;++i)require_rational_theorem(state,rational_challenge(deps[i]));
  require_real_theorem(state,real_challenge("real-cut-injective"));
  number_set_rational_membership(state);
  Symbol op=require_real_positive_mul(state),ops[]={op,require_real_cut(state),require_real_pos(state),require_rational_mul(state),require_rational_less(state),require_rational(state),require_rational_set(state)};
  FolFold folds[7];for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  proof_profile_enter("real positive associativity: interface preparation");
  proof_recipe_library_template(&positive_product_lower_recipe);
  proof_recipe_library_template(&positive_product_equal_recipe);
  positive_mul_commutative(X,Y);
  proof_profile_leave();
  proof_profile_enter("real positive associativity: argument");
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=Y,ab=term(op,a,b),bc=term(op,b,c),args[]={a,b,c};
  Theorem t=set_equal_membership_fact(positive_region(term(op,ab,c)),positive_region(term(op,a,bc)),positive_product_associative_member,args);
  t=real_chain(t,proof_recipe_apply(&positive_product_equal_recipe,term(boolean.Pair,ab,c),term(boolean.Pair,a,bc),Y));
  proof_profile_leave();
  for(int i=6;i>=0;--i)fol_fold_end(folds+i);
  return t;
}
