/* Cancel a real with its negative. The only approximation input is the
 * shared rational-grid crossing theorem. */
static Theorem real_inverse_argument(Symbol x) {
  Symbol cut=require_real_cut(state),op=require_real_add(state),negop=require_real_neg(state),rc=require_rational_cut(state),d=unary(cut,x);
  Symbol add=require_rational_add(state),neg=require_rational_neg(state),less=require_rational_less(state),sub=require_rational_sub(state),mid=require_rational_midpoint(state);
  Symbol nx=unary(negop,x),sum=unary(cut,term(op,x,nx)),zero=boolean.False,c0=unary(rc,zero),g=boolean.True;
  Theorem subsets[2];
  proof_profile_enter("real inverse: sum lies below zero");
  Symbol z=set_subset_witness(sum,c0),h=and(g,set_in(z,sum));
  SumWitness w=real_sum_lower_eliminate(z,x,nx,logic_extract(h,set_in(z,sum)));
  NegWitness n=neg_membership_eliminate(real_neg_lower(w.b,x),d,w.second);
  Theorem upper=real_lower_upper(x,w.a,n.value,w.first,n.exterior);
  Theorem strict=logic_rewrite(n.below,rational_comparison_negative_swap(state,less,w.b,n.value));
  strict=rat_use("rat-le-less-transitive",term(boolean.Pair,w.a,n.value),unary(neg,w.b),bool_implications_conjoin(upper,strict));
  strict=logic_rewrite_reverse(strict,rational_equation(state,"rat-less-translate",term(boolean.Pair,w.a,unary(neg,w.b)),w.b));
  Theorem cancel=proof_trans(rational_equation(state,"rat-add-comm",unary(neg,w.b),w.b),rational_equation(state,"rat-add-neg",w.b,w.b));
  strict=logic_rewrite(strict,proof_congruence(less,proof_refl(term(add,w.a,w.b)),cancel));
  strict=rat_use("rat-less-transitive",term(boolean.Pair,z,term(add,w.a,w.b)),zero,bool_implications_conjoin(w.below,strict));
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(w.rational,strict),cut_member(z,zero));
  subsets[0]=set_subset_intro(sum,c0,logic_curry(member));
  proof_profile_leave();
  proof_profile_enter("real inverse: every negative rational is a sum");

  z=set_subset_witness(c0,sum);h=and(g,set_in(z,c0));
  Theorem parts=logic_rewrite(logic_extract(h,set_in(z,c0)),cut_member(z,zero));
  Theorem bounds=rat_use("rat-midpoint-between",z,zero,logic_and_right(parts));
  Symbol t=term(mid,z,zero),e=unary(neg,t);
  /* z < t < 0, hence e=-t>0 and -e=t. */
  RationalCalculator *calculator=rational_calculator_begin(state);RationalNumber unused_number;
  Theorem negzero=rational_calculate_negate(calculator,(RationalNumber){zero,boolean.True},&unused_number);
  Theorem positive=logic_rewrite_reverse(logic_and_right(bounds),rational_comparison_negated(state,less,t,zero));
  positive=logic_rewrite(positive,proof_congruence(less,negzero,proof_refl(e)));
  rational_calculator_end(calculator);
  Theorem crossing=fol_exists_eliminate(real_lower_step(x,e,positive));
  Symbol a=real_application(get_thm(logic_and_left(crossing))->y,sets.In).x,b=term(add,a,e),nb=unary(neg,b);
  Theorem cancelled=rational_add_negative_sum(state,a,e);
  cancelled=real_chain(cancelled,rational_equation(state,"rat-neg-involution",t,t));
  Theorem tr=logic_from_truth(h,rat_fact("rat-midpoint-closed",z,zero));
  Theorem identity=rat_use("to-rat-identity",t,t,tr);
  Theorem sumt=equal_chain(exact_under(h,cancelled),identity);
  strict=logic_eq_rewrite(logic_and_left(bounds),fol_object_congruence(logic_eq_symmetry(sumt),term(less,ctx_lift(z),context.Bvar0)));
  strict=logic_rewrite(strict,proof_congruence(less,proof_refl(z),rational_equation(state,"rat-add-comm",a,nb)));
  strict=logic_rewrite_reverse(strict,rational_less_subtract(state,z,a,nb));
  Symbol difference=term(sub,z,a),v=term(mid,difference,nb);
  Theorem interval=rat_use("rat-midpoint-between",difference,nb,strict);
  Theorem vr=logic_from_truth(h,rat_fact("rat-midpoint-closed",difference,nb));
  Theorem br=logic_from_truth(h,rat_fact("rat-add-closed",a,e));
  Theorem negmember=neg_membership_introduce(real_neg_lower(v,x),d,b,vr,bool_implications_conjoin(br,logic_and_right(crossing)),logic_and_right(interval));
  strict=logic_rewrite(logic_and_left(interval),rational_less_subtract(state,z,a,v));
  strict=logic_rewrite(strict,proof_congruence(less,proof_refl(z),rational_equation(state,"rat-add-comm",v,a)));
  member=real_sum_lower_introduce(z,x,nx,a,v,logic_and_left(parts),logic_and_left(crossing),negmember,strict);
  subsets[1]=set_subset_intro(c0,sum,logic_curry(member));
  proof_profile_leave();
  return logic_close(logic_rewrite(bool_implications_conjoin(subsets[0],subsets[1]),real_closed_zero_from_bounds(op,x,nx)));
}
static Theorem addition_inverse(void) {
  const char *rdeps[]={"rat-neg-add","rat-add-assoc","rat-add-neg","rat-add-zero","rat-add-comm","rat-neg-closed","rat-neg-involution","rat-midpoint-between","rat-midpoint-closed","rat-less-translate","rat-less-transitive","rat-le-less-transitive","rat-add-closed","to-rat-identity"};
  for(unsigned i=0;i<14;++i)require_rational_theorem(state,rational_challenge(rdeps[i]));
  const char *deps[]={"cut-step-boundary","real-cut-valid","cut-neg-valid","real-cut-encode","real-encode-rational","real-cut-injective","real-add-valid","real-normalize","cut-add-valid"};
  for(unsigned i=0;i<9;++i)require_real_theorem(state,real_challenge(deps[i]));
  Symbol ops[]={require_dedekind_cut(state),require_real_neg_lower_set(state),require_rational_cut(state),require_real_cut(state),require_real_encode(state),require_rational_neg(state),require_rational(state),require_to_rat(state),require_real_sum_lower_set(state),require_rational_add(state),require_rational_less(state),require_rational_le(state),require_rational_midpoint(state),require_rational_sub(state)};
  for(unsigned i=0;i<8;++i)fol_prove_unary(ops[i]);
  for(unsigned i=0;i<14;++i)proof_recipes_add_constructor(ops[i]);
  rational_comparison_negative_swap(state,require_rational_less(state),X,Y);
  rational_comparison_negated(state,require_rational_less(state),X,Y);
  FolFold folds[14];for(unsigned i=0;i<14;++i)fol_fold_begin(folds+i,ops[i]);
  proof_profile_enter("real inverse: interface preparation");
  real_inverse_interfaces();
  proof_profile_leave();
  /* The public theorem is already retained by require_real_theorem. Do not
   * build a second generic inverse theorem and instantiate it back at X. */
  Theorem t=real_inverse_argument(X);
  for(int i=13;i>=0;--i)fol_fold_end(folds+i);
  return t;
}
