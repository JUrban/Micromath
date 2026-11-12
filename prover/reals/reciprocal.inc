/* Reciprocal cuts use a positive exterior point as their witness. */
static Theorem inverse_cut_member_schema(Symbol z,Symbol a,Symbol unused) {
  (void)unused;return unary_approximation_member(z,a,true);
}
static Theorem inverse_cut_member(Symbol z,Symbol a) {
  Symbol ops[]={require_real_inverse_lower_set(state),require_rational_inv(state),require_rational_less(state),require_rational(state)};
  for(unsigned i=0;i<4;++i)proof_recipes_add_constructor(ops[i]);
  const ProofRecipe r={.library=true,.name="real reciprocal lower set membership.v1",.arity=3,.equation=true,.derive=inverse_cut_member_schema};
  return proof_recipe_apply(&r,z,a,Y);
}
typedef struct {Symbol a;Theorem condition,below;} InverseWitness;
static InverseWitness inverse_witness(Theorem ex) {
  Symbol a=fol_witness(get_thm(ex)->y,true);Theorem w=fol_exists_eliminate(ex);
  return (InverseWitness){a,logic_and_left(w),logic_and_right(w)};
}
static Theorem inverse_negative_intro(Symbol z,Symbol a,Theorem rational,Theorem negative) {
  Theorem law=inverse_cut_member(z,a);ThmBody parts=real_application(get_thm(law)->f,boolean.And),cases=real_application(parts.y,boolean.Or);
  return logic_rewrite_reverse(bool_implications_conjoin(rational,logic_or_intro(negative,cases.y,false)),law);
}
static Theorem inverse_positive_intro(Symbol z,Symbol a,InverseWitness w,Theorem rational,Theorem below) {
  Theorem law=inverse_cut_member(z,a);ThmBody parts=real_application(get_thm(law)->f,boolean.And),cases=real_application(parts.y,boolean.Or);
  Theorem ex=fol_exists_intro(cases.y,w.a,bool_implications_conjoin(w.condition,below));
  return logic_rewrite_reverse(bool_implications_conjoin(rational,logic_or_intro(ex,cases.x,true)),law);
}
/* A positive input member gives an exterior point of the reciprocal cut.
 * Keep this as a recipe: properness and reciprocal involution use the same
 * fact, without reopening either the cut or its rational arithmetic. */
static Theorem inverse_exterior_schema(Symbol a,Symbol p,Symbol unused) {
  approximation_membership_prepare();
  (void)unused;
  const char *deps[]={"rat-inv-positive","rat-inv-antitone","rat-inv-closed","rat-less-le"};
  for(unsigned i=0;i<4;++i)require_rational_theorem(state,rational_challenge(deps[i]));
  Symbol valid=require_dedekind_cut(state),op=require_real_inverse_lower_set(state),inv=require_rational_inv(state),less=require_rational_less(state);
  Symbol ops[]={valid,op,inv,less,require_rational(state),require_rational_le(state)};
  FolFold folds[6];for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol zero=boolean.False,z=unary(inv,p),value=unary(op,a);
  Symbol g=and(unary(valid,a),and(set_in(p,a),term(less,zero,p))),membership=set_in(z,value),h=and(g,membership);
  Theorem parts=logic_rewrite(logic_extract(h,membership),inverse_cut_member(z,a)),alternatives=logic_and_right(parts),branches[2];
  ThmBody cases=real_application(get_thm(alternatives)->y,boolean.Or);
  Symbol local=and(h,cases.x);
  Theorem positive=rat_use("rat-inv-positive",p,p,logic_extract(local,term(less,zero,p)));
  Theorem weak=rat_use("rat-less-le",zero,z,positive);
  Theorem denied=logic_rewrite(logic_extract(local,cases.x),opened(less,z,zero));
  branches[0]=logic_contradiction(weak,matched(denied,unary(boolean.Not,get_thm(weak)->y)),boolean.False);
  local=and(h,cases.y);InverseWitness w=inverse_witness(logic_extract(local,cases.y));
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),w.a,w.a));
  Theorem outside=bool_implications_conjoin(logic_rewrite(matched(logic_and_left(w.condition),get_thm(carrier)->out),carrier),logic_and_right(logic_and_right(w.condition)));
  Theorem order=cut_upper(a,p,w.a,logic_extract(local,unary(valid,a)),logic_extract(local,set_in(p,a)),outside);
  Theorem bound=rat_use("rat-inv-antitone",p,w.a,bool_implications_conjoin(bool_implications_conjoin(logic_extract(local,term(less,zero,p)),logic_and_left(logic_and_right(w.condition))),order));
  denied=logic_rewrite(w.below,opened(less,z,unary(inv,w.a)));
  branches[1]=logic_contradiction(bound,matched(denied,unary(boolean.Not,get_thm(bound)->y)),boolean.False);
  Theorem impossible=logic_or_cases(alternatives,branches[0],branches[1]);
  Theorem negate=real_chain(proof_expand(boolean.Impl,membership,boolean.False),bool_or_false(unary(boolean.Not,membership)));
  outside=logic_rewrite(logic_curry(impossible),negate);
  positive=rat_use("rat-inv-positive",p,p,logic_extract(g,term(less,zero,p)));
  Theorem rational=logic_from_truth(g,rat_fact("rat-inv-closed",p,p));
  Theorem result=bool_implications_conjoin(rational,bool_implications_conjoin(positive,outside));
  for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem inverse_exterior(Symbol a,Symbol p,Theorem typed,Theorem member,Theorem positive) {
  const ProofRecipe r={.library=true,.name="real reciprocal lower set exterior.v1",.arity=2,.derive=inverse_exterior_schema};
  Theorem rule=proof_recipe_apply(&r,a,p,Y),premise=bool_implications_conjoin(typed,bool_implications_conjoin(member,positive));
  return bool_implication_transitive(matched(premise,get_thm(rule)->x),rule);
}
/* A cut strictly above zero has a positive member. Cache the witness and
 * its two facts together; callers need not repeat choice or no-greatest
 * elimination when preparing reciprocal laws. */
static Theorem cut_positive_member_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  require_rational_theorem(state,rational_challenge("rat-le-less-transitive"));
  Symbol valid=require_dedekind_cut(state),rat=require_rational(state),less=require_rational_less(state),le=require_rational_le(state);
  Symbol c0=unary(require_rational_cut(state),boolean.False),g=and(unary(valid,a),unary(boolean.Not,set_subset(a,c0)));
  Symbol ops[]={valid,rat,less,le,require_rational_cut(state)};FolFold folds[5];
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem typed=logic_extract(g,unary(valid,a)),parts=failed_subset(logic_and_right(logic_assume(g)),a,c0);
  Symbol point=set_subset_witness(a,c0);Theorem member=logic_and_left(parts);
  Theorem rational=cut_member_rational(a,point,typed,member);
  Theorem absent=logic_rewrite(logic_and_right(parts),proof_diagonal_congruence(boolean.Not,cut_member(point,boolean.False)));
  Symbol atoms[]={unary(rat,point),term(less,point,boolean.False)};
  absent=logic_rewrite(absent,boolean_equation(unary(boolean.Not,and(atoms[0],atoms[1])),term(boolean.Impl,atoms[0],unary(boolean.Not,atoms[1])),2,atoms));
  Theorem nonnegative=logic_apply(absent,matched(rational,atoms[0]));
  nonnegative=logic_rewrite(nonnegative,proof_diagonal_congruence(boolean.Not,opened(less,point,boolean.False)));
  nonnegative=logic_rewrite(nonnegative,proof_equation_symm(proof_instantiate(boolean.involution,term(le,boolean.False,point),Y)));
  Theorem next=fol_all_eliminate(cut_property(typed,4),point);ThmBody implication=real_application(get_thm(next)->y,boolean.Impl);
  next=logic_apply(next,matched(member,implication.x));
  Symbol p=fol_witness(get_thm(next)->y,true);Theorem higher=fol_exists_eliminate(next);
  Theorem positive=rat_use("rat-le-less-transitive",term(boolean.Pair,boolean.False,point),p,bool_implications_conjoin(nonnegative,logic_and_right(higher)));
  Theorem result=bool_implications_conjoin(logic_and_left(higher),positive);
  for(int i=4;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem cut_positive_member(Symbol a,Theorem typed,Theorem failed) {
  const ProofRecipe r={.library=true,.name="real positive cut member.v1",.arity=3,.derive=cut_positive_member_schema};
  Theorem rule=proof_recipe_apply(&r,a,Y,Y),premise=bool_implications_conjoin(typed,failed);
  return bool_implication_transitive(matched(premise,get_thm(rule)->x),rule);
}
static Theorem inverse_cut_valid(void) {
  approximation_membership_prepare();
  Symbol a=X,zero=boolean.False,op=require_real_inverse_lower_set(state),valid=require_dedekind_cut(state),rat=require_rational(state),q=require_rational_set(state),rc=require_rational_cut(state);
  Symbol inv=require_rational_inv(state),sub=require_rational_sub(state),less=require_rational_less(state),le=require_rational_le(state),mid=require_rational_midpoint(state);
  fol_prove_constant(q);fol_prove_unary(op);fol_prove_unary(valid);fol_prove_unary(rat);fol_prove_unary(rc);fol_prove_unary(inv);
  proof_profile_enter("cut-reciprocal rational preparation");
  const char *deps[]={"rat-inv-positive","rat-inv-antitone","rat-inv-closed","rat-sub-closed","rat-predecessor-less","rat-le-transitive","rat-less-transitive","rat-midpoint-between","rat-midpoint-closed"};
  for(unsigned i=0;i<9;++i)require_rational_theorem(state,rational_challenge(deps[i]));
  number_set_rational_membership(state);
  proof_profile_leave();
  const ProofRecipe exterior_recipe={.library=true,.name="real reciprocal lower set exterior.v1",.arity=2,.derive=inverse_exterior_schema};
  proof_recipe_library_template(&exterior_recipe);
  const ProofRecipe member_recipe={.library=true,.name="real positive cut member.v1",.arity=3,.derive=cut_positive_member_schema};
  proof_recipe_library_template(&member_recipe);
  Symbol ops[]={op,valid,rat,q,rc,inv,sub,less,le,mid};FolFold folds[10];
  for(unsigned i=0;i<10;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol value=unary(op,a),c0=unary(rc,zero),g=and(unary(valid,a),and(set_subset(c0,a),unary(boolean.Not,eq_value(c0,a))));
  Theorem typed=logic_extract(g,unary(valid,a)),facts[5];
  Theorem definition=opened(valid,value,value);Symbol properties[5],rest=get_thm(definition)->f;
  for(unsigned i=0;i<4;++i){ThmBody d=real_application(rest,boolean.And);properties[i]=d.x;rest=d.y;}properties[4]=rest;
  proof_profile_enter("cut-reciprocal containment and nonempty");
  Symbol point0=set_subset_witness(value,q),local0=and(g,set_in(point0,value));
  Theorem contained=logic_and_left(logic_rewrite(logic_extract(local0,set_in(point0,value)),inverse_cut_member(point0,a)));
  Theorem carrier0=proof_equation(proof_template_instantiate(number_set_rational_membership(state),point0,point0));
  contained=logic_rewrite_reverse(matched(contained,get_thm(carrier0)->f),carrier0);
  facts[0]=set_subset_intro(value,q,logic_curry(contained));
  Symbol z=term(sub,zero,boolean.True);
  Theorem rational=logic_from_truth(g,rat_fact("rat-sub-closed",zero,boolean.True));
  Theorem member=inverse_negative_intro(z,a,rational,logic_from_truth(g,rat_fact("rat-predecessor-less",zero,zero)));
  facts[1]=set_member_nonempty(value,z,member);

  proof_profile_leave();
  proof_profile_enter("cut-reciprocal positive input member");
  /* Obtain a strictly positive member: a point outside the zero cut is
   * nonnegative, and the no-greatest-member law supplies a larger point. */
  Symbol subset=set_subset(a,c0),h=and(g,subset);
  Theorem equal=logic_rewrite(bool_implications_conjoin(logic_extract(h,set_subset(c0,a)),logic_extract(h,subset)),set_extensionality(c0,a));
  Theorem impossible=logic_contradiction(equal,logic_extract(h,unary(boolean.Not,eq_value(c0,a))),boolean.False);
  Theorem negate=real_chain(proof_expand(boolean.Impl,subset,boolean.False),bool_or_false(unary(boolean.Not,subset)));
  Theorem failed=logic_rewrite(logic_curry(impossible),negate);
  Theorem positive_facts=cut_positive_member(a,typed,failed),inside=logic_and_left(positive_facts),positive_inside=logic_and_right(positive_facts);
  Symbol positive_point=real_application(get_thm(inside)->y,sets.In).x;
  Symbol point,local;Theorem parts;

  proof_profile_leave();
  proof_profile_enter("cut-reciprocal proper");
  /* inv(positive_point) bounds every reciprocal witness from above. */
  z=unary(inv,positive_point);Symbol equality=eq_value(value,q);h=and(g,equality);
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),z,z));
  rational=logic_from_truth(h,rat_fact("rat-inv-closed",positive_point,positive_point));
  member=logic_rewrite_reverse(matched(rational,get_thm(carrier)->f),carrier);
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(h,equality)),z,true));
  Theorem outside=inverse_exterior(a,positive_point,logic_weaken(h,typed),logic_weaken(h,inside),logic_weaken(h,positive_inside));
  impossible=logic_contradiction(member,logic_and_right(logic_and_right(outside)),boolean.False);
  negate=real_chain(proof_expand(boolean.Impl,equality,boolean.False),bool_or_false(unary(boolean.Not,equality)));
  facts[2]=logic_rewrite(logic_curry(impossible),negate);
  Theorem law,alternatives,branches[2];ThmBody cases;InverseWitness w;

  proof_profile_leave();
  proof_profile_enter("cut-reciprocal downward closure");
  point=fol_witness(properties[3],false);Symbol large=unary(boolean.P0,point),small=unary(boolean.P1,point);
  Theorem evaluation=fol_evaluate(point,fol_body(properties[3],false));ThmBody body=real_application(get_thm(evaluation)->f,boolean.Impl);
  h=and(g,body.x);Theorem premise=logic_extract(h,body.x),tail=logic_and_right(premise);
  law=inverse_cut_member(large,a);parts=logic_rewrite(matched(logic_and_left(premise),get_thm(law)->out),law);alternatives=logic_and_right(parts);
  cases=real_application(get_thm(alternatives)->y,boolean.Or);
  carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),small,small));
  rational=logic_rewrite(matched(logic_and_left(tail),get_thm(carrier)->out),carrier);
  local=and(h,cases.x);
  Theorem below=rat_use("rat-less-transitive",term(boolean.Pair,small,large),zero,bool_implications_conjoin(logic_weaken(local,logic_and_right(tail)),logic_extract(local,cases.x)));
  branches[0]=inverse_negative_intro(small,a,logic_weaken(local,rational),below);
  local=and(h,cases.y);w=inverse_witness(logic_extract(local,cases.y));
  below=rat_use("rat-less-transitive",term(boolean.Pair,small,large),unary(inv,w.a),bool_implications_conjoin(logic_weaken(local,logic_and_right(tail)),w.below));
  branches[1]=inverse_positive_intro(small,a,w,logic_weaken(local,rational),below);
  member=logic_or_cases(alternatives,branches[0],branches[1]);
  facts[3]=fol_all_intro(properties[3],logic_curry(matched(member,body.y)));

  proof_profile_leave();
  proof_profile_enter("cut-reciprocal no greatest member");
  point=fol_witness(properties[4],false);evaluation=fol_evaluate(point,fol_body(properties[4],false));body=real_application(get_thm(evaluation)->f,boolean.Impl);h=and(g,body.x);
  law=inverse_cut_member(point,a);parts=logic_rewrite(matched(logic_extract(h,body.x),get_thm(law)->out),law);alternatives=logic_and_right(parts);
  cases=real_application(get_thm(alternatives)->y,boolean.Or);
  for(unsigned i=0;i<2;++i) {
    local=and(h,i?cases.y:cases.x);Symbol endpoint=zero;
    if(i){w=inverse_witness(logic_extract(local,cases.y));endpoint=unary(inv,w.a);below=w.below;}else below=logic_extract(local,cases.x);
    Theorem bounds=rat_use("rat-midpoint-between",point,endpoint,below);Symbol m=term(mid,point,endpoint);
    rational=logic_from_truth(local,rat_fact("rat-midpoint-closed",point,endpoint));
    member=i?inverse_positive_intro(m,a,w,rational,logic_and_right(bounds)):inverse_negative_intro(m,a,rational,logic_and_right(bounds));
    branches[i]=fol_exists_intro(body.y,m,bool_implications_conjoin(member,logic_and_left(bounds)));
  }
  facts[4]=fol_all_intro(properties[4],logic_curry(logic_or_cases(alternatives,branches[0],branches[1])));
  proof_profile_leave();
  Theorem result=matched(facts[4],properties[4]);
  for(int i=3;i>=0;--i)result=bool_implications_conjoin(matched(facts[i],properties[i]),result);
  result=logic_rewrite_reverse(result,definition);
  for(int i=9;i>=0;--i)fol_fold_end(folds+i);
  return proof_equation(result);
}

static Theorem inverse_rational_cut_schema(Symbol a,Symbol unused,Symbol unused2) {
  approximation_membership_prepare();
  (void)unused;(void)unused2;
  const char *deps[]={"rat-inv-positive","rat-inv-antitone","rat-less-le-transitive","rat-less-transitive","rat-less-irreflexive","rat-inv-normalize","to-rat-closed"};
  for(unsigned i=0;i<7;++i)require_rational_theorem(state,rational_challenge(deps[i]));
  number_set_rational_membership(state);
  Symbol op=require_real_inverse_lower_set(state),rc=require_rational_cut(state),inv=require_rational_inv(state),less=require_rational_less(state),le=require_rational_le(state),rat=require_rational(state),q=require_rational_set(state),to=require_to_rat(state),zero=boolean.False;
  fol_prove_constant(q);Symbol ops[]={op,rc,inv,less,le,rat,q};FolFold folds[7];
  for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol ca=unary(rc,a),ia=unary(inv,a),left=unary(op,ca),right=unary(rc,ia),g=term(less,zero,a);
  Theorem subsets[2];
  Symbol z=set_subset_witness(left,right),h=and(g,set_in(z,left));
  Theorem law=inverse_cut_member(z,ca),parts=logic_rewrite(logic_extract(h,set_in(z,left)),law),alternatives=logic_and_right(parts);
  ThmBody cases=real_application(get_thm(alternatives)->y,boolean.Or);Theorem branches[2];
  Symbol local=and(h,cases.x);
  Theorem positive=rat_use("rat-inv-positive",a,a,logic_extract(local,g));
  branches[0]=rat_use("rat-less-transitive",term(boolean.Pair,z,zero),ia,bool_implications_conjoin(logic_extract(local,cases.x),positive));
  local=and(h,cases.y);InverseWitness w=inverse_witness(logic_extract(local,cases.y));
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),w.a,w.a));
  Theorem rational=logic_rewrite(matched(logic_and_left(w.condition),get_thm(carrier)->out),carrier);
  Theorem absent=logic_rewrite(logic_and_right(logic_and_right(w.condition)),proof_diagonal_congruence(boolean.Not,cut_member(w.a,a)));
  Symbol atoms[]={unary(rat,w.a),term(less,w.a,a)};
  absent=logic_rewrite(absent,boolean_equation(unary(boolean.Not,and(atoms[0],atoms[1])),term(boolean.Impl,atoms[0],unary(boolean.Not,atoms[1])),2,atoms));
  Theorem order=logic_apply(absent,matched(rational,atoms[0]));
  order=logic_rewrite(order,proof_diagonal_congruence(boolean.Not,opened(less,w.a,a)));
  order=logic_rewrite(order,proof_equation_symm(proof_instantiate(boolean.involution,term(le,a,w.a),Y)));
  order=rat_use("rat-inv-antitone",a,w.a,bool_implications_conjoin(bool_implications_conjoin(logic_extract(local,g),logic_and_left(logic_and_right(w.condition))),order));
  branches[1]=rat_use("rat-less-le-transitive",term(boolean.Pair,z,unary(inv,w.a)),ia,bool_implications_conjoin(w.below,order));
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),logic_or_cases(alternatives,branches[0],branches[1])),cut_member(z,ia));
  subsets[0]=set_subset_intro(left,right,logic_curry(member));

  z=set_subset_witness(right,left);h=and(g,set_in(z,right));
  parts=logic_rewrite(logic_extract(h,set_in(z,right)),cut_member(z,ia));
  Symbol endpoint=unary(to,a);Theorem normalize=proof_congruence(less,proof_refl(z),rational_equation(state,"rat-inv-normalize",a,a));
  Theorem below=logic_rewrite(matched(logic_and_right(parts),get_thm(normalize)->out),normalize);
  Theorem normalized=proof_symm(rational_comparison_normalized(state,less,zero,a));
  RationalCalculator *calculator=rational_calculator_begin(state);
  normalized=real_chain(normalized,proof_congruence(less,rational_number_normalized(calculator,(RationalNumber){zero,boolean.True}),proof_refl(endpoint)));
  positive=logic_rewrite(logic_extract(h,g),normalized);rational_calculator_end(calculator);
  Theorem self=logic_from_truth(h,rat_fact("rat-less-irreflexive",a,a));
  self=logic_rewrite_reverse(self,proof_diagonal_congruence(boolean.Not,rational_comparison_normalize_first(state,less,a,a)));
  Theorem excluded=real_chain(proof_diagonal_congruence(boolean.Not,cut_member(endpoint,a)),bool_not_and(unary(rat,endpoint),term(less,endpoint,a)));
  absent=logic_rewrite_reverse(logic_or_intro(self,unary(boolean.Not,unary(rat,endpoint)),true),excluded);
  carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),endpoint,endpoint));
  rational=logic_rewrite_reverse(matched(logic_from_truth(h,rat_fact("to-rat-closed",a,a)),get_thm(carrier)->f),carrier);
  w=(InverseWitness){endpoint,bool_implications_conjoin(rational,bool_implications_conjoin(positive,absent)),below};
  member=inverse_positive_intro(z,ca,w,logic_and_left(parts),below);
  subsets[1]=set_subset_intro(right,left,logic_curry(member));
  Theorem result=logic_rewrite(bool_implications_conjoin(subsets[0],subsets[1]),set_extensionality(left,right));
  for(int i=6;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem inverse_rational_cut(Symbol a,Theorem positive) {
  const ProofRecipe r={.library=true,.name="real reciprocal lower set of rational.v1",.arity=1,.derive=inverse_rational_cut_schema};
  Theorem rule=proof_recipe_apply(&r,a,Y,Y);
  return bool_implication_transitive(matched(positive,get_thm(rule)->x),rule);
}
static Theorem rational_less_real_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol to=require_to_rat(state);
  Theorem t=real_less_open(unary(to,a),unary(to,b));
  t=real_chain(t,proof_diagonal_congruence(boolean.Not,proof_congruence(sets.Subset,decode_rational(b),decode_rational(a))));
  t=real_chain(t,proof_diagonal_congruence(boolean.Not,cut_order(b,a)));
  return real_chain(t,proof_symm(opened(require_rational_less(state),a,b)));
}
static Theorem rational_less_real(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real rational strict comparison.v1",.arity=2,.equation=true,.derive=rational_less_real_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
/* Encode the positive reciprocal of a rational cut, using the rational
 * endpoint itself as the exterior witness. */
static Theorem encoded_rational_inverse(Symbol a,Theorem positive) {
  Symbol enc=require_real_encode(state),inv=require_rational_inv(state);
  Theorem t=unary_equality(enc,inverse_rational_cut(a,positive));
  Theorem finish=real_exact("real-encode-rational",unary(inv,a),unary(inv,a));
  finish=real_chain(finish,rational_operation_normalized(state,inv,a,a));
  return equal_chain(t,exact_under(get_thm(positive)->x,finish));
}
static Theorem inverse_rational(void) {
  Symbol a=X,zero=boolean.False,to=require_to_rat(state),tx=unary(to,a),op=require_real_inv(state),rn=require_real_neg(state),neg=require_rational_neg(state),ri=require_rational_inv(state),cut=require_real_cut(state),raw=require_real_inverse_lower_set(state),enc=require_real_encode(state),less=require_rational_less(state),rl=require_real_less(state);
  const char *realdeps[]={"real-rational","real-normalize","real-neg-rational","real-encode-rational"};
  for(unsigned i=0;i<4;++i)require_real_theorem(state,real_challenge(realdeps[i]));
  const char *ratdeps[]={"rat-inv-neg","rat-inv-zero","rat-inv-normalize","rat-inv-closed","rat-neg-involution","rat-neg-closed","rat-eq-order"};
  for(unsigned i=0;i<7;++i)require_rational_theorem(state,rational_challenge(ratdeps[i]));
  const ProofRecipe preparation={.library=true,.name="real reciprocal lower set of rational.v1",.arity=1,.derive=inverse_rational_cut_schema};
  proof_recipe_library_template(&preparation);
  Symbol ops[]={op,rn,neg,ri,cut,raw,enc,less,rl};for(unsigned i=0;i<9;++i){if(i!=7&&i!=8)fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);}
  FolFold folds[9];for(unsigned i=0;i<9;++i)fol_fold_begin(folds+i,ops[i]);
  Theorem def=inverse_definition(tx);ThmBody outer=real_application(get_thm(def)->f,conditional.Ite),items=real_application(outer.y,boolean.Pair),inner=real_application(items.y,conditional.Ite),inneritems=real_application(inner.y,boolean.Pair);
  Theorem normalized=exact_truth(logic_close(real_use("real-normalize",tx,tx,logic_from_truth(boolean.True,real_fact("real-rational",a,a)))));
  Symbol zeroeq=eq_value(tx,zero),positive=term(less,zero,a);
  Theorem condition=proof_congruence(equality_axioms.Eq,normalized,proof_refl(zero));
  RationalCalculator *calculator=rational_calculator_begin(state);Theorem rz=rational_number_normalized(calculator,(RationalNumber){zero,boolean.True});
  Theorem comparison=proof_congruence(rl,proof_symm(rz),proof_refl(tx));comparison=real_chain(comparison,rational_less_real(zero,a));rational_calculator_end(calculator);
  Theorem rewritten=real_chain(def,ite_rewrite(condition,proof_refl(items.x),ite_rewrite(comparison,proof_refl(inneritems.x),proof_refl(inneritems.y))));
  Symbol guard=zeroeq;Theorem zeroside=selected_under(zeroeq,zero,ite(positive,inneritems.x,inneritems.y),logic_assume(guard),true);
  zeroside=equal_chain(exact_under(guard,rewritten),zeroside);
  Theorem rzv=exact_under(guard,rational_equation(state,"rat-inv-normalize",a,a));
  rzv=equal_chain(rzv,unary_equality(ri,logic_assume(guard)));
  rzv=equal_chain(rzv,exact_under(guard,rational_equation(state,"rat-inv-zero",a,a)));
  zeroside=equal_chain(zeroside,logic_eq_symmetry(rzv));

  Symbol nonzero=unary(boolean.Not,zeroeq),g=and(nonzero,positive);
  Theorem selected=selected_under(zeroeq,zero,ite(positive,inneritems.x,inneritems.y),logic_extract(g,nonzero),false);
  selected=equal_chain(exact_under(g,rewritten),selected);
  selected=equal_chain(selected,selected_under(positive,inneritems.x,inneritems.y,logic_extract(g,positive),true));
  Theorem decode=proof_diagonal_congruence(enc,proof_diagonal_congruence(raw,decode_rational(a)));
  Theorem yes=equal_chain(selected,exact_under(g,decode));
  yes=equal_chain(yes,encoded_rational_inverse(a,logic_extract(g,positive)));

  g=and(nonzero,unary(boolean.Not,positive));Symbol negative=term(less,a,zero),h=and(g,unary(boolean.Not,negative));
  Symbol le=require_rational_le(state);
  Theorem az=logic_rewrite(logic_extract(h,unary(boolean.Not,positive)),proof_diagonal_congruence(boolean.Not,opened(less,zero,a)));
  az=logic_rewrite(az,proof_equation_symm(proof_instantiate(boolean.involution,term(le,a,zero),Y)));
  Theorem za=logic_rewrite(logic_extract(h,unary(boolean.Not,negative)),proof_diagonal_congruence(boolean.Not,opened(less,a,zero)));
  za=logic_rewrite(za,proof_equation_symm(proof_instantiate(boolean.involution,term(le,zero,a),Y)));
  Theorem eq=logic_rewrite_reverse(bool_implications_conjoin(az,za),rational_equation(state,"rat-eq-order",a,zero));
  calculator=rational_calculator_begin(state);rz=rational_number_normalized(calculator,(RationalNumber){zero,boolean.True});
  eq=equal_chain(eq,exact_under(h,rz));
  Theorem isnegative=classical(g,negative,matched(eq,zeroeq),logic_extract(h,nonzero));
  Theorem negzero=rational_calculate_negate(calculator,(RationalNumber){zero,boolean.True},&(RationalNumber){0});
  Theorem sign=real_chain(rational_comparison_negative_swap(state,less,zero,a),proof_congruence(less,proof_refl(a),negzero));
  Theorem positive_neg=logic_rewrite_reverse(isnegative,sign);rational_calculator_end(calculator);
  selected=selected_under(zeroeq,zero,ite(positive,inneritems.x,inneritems.y),logic_extract(g,nonzero),false);
  selected=equal_chain(exact_under(g,rewritten),selected);
  selected=equal_chain(selected,selected_under(positive,inneritems.x,inneritems.y,logic_extract(g,unary(boolean.Not,positive)),false));
  Symbol na=unary(neg,a),ia=unary(ri,a),ina=unary(ri,na);
  Theorem negated=real_exact("real-neg-rational",a,a);
  Theorem nc=real_chain(proof_diagonal_congruence(cut,negated),proof_diagonal_congruence(cut,proof_symm(rational_operation_normalized(state,neg,a,a))));
  nc=real_chain(nc,decode_rational(na));
  Theorem no=equal_chain(selected,exact_under(g,proof_diagonal_congruence(rn,proof_diagonal_congruence(enc,proof_diagonal_congruence(raw,nc)))));
  no=equal_chain(no,unary_equality(rn,encoded_rational_inverse(na,positive_neg)));
  Theorem finish=proof_diagonal_congruence(rn,proof_symm(rational_operation_normalized(state,ri,na,na)));
  finish=real_chain(finish,real_exact("real-neg-rational",ina,ina));
  finish=real_chain(finish,proof_diagonal_congruence(neg,rational_equation(state,"rat-inv-neg",a,a)));
  finish=real_chain(finish,rational_equation(state,"rat-neg-involution",ia,ia));
  finish=real_chain(finish,rational_operation_normalized(state,ri,a,a));
  no=equal_chain(no,exact_under(g,finish));
  Theorem nonzeroside=logic_or_cases(logic_from_truth(nonzero,proof_symm(bool_or_complement(positive))),yes,no);
  Theorem result=logic_close(logic_or_cases(logic_from_truth(boolean.True,proof_symm(bool_or_complement(zeroeq))),logic_weaken(and(boolean.True,zeroeq),zeroside),logic_weaken(and(boolean.True,nonzero),nonzeroside)));
  for(int i=8;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
