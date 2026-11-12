/* Raw cut operations. Keep quantified witnesses paired and arithmetic named;
 * membership equations are prepared once, then reused by introductions and
 * eliminations. This module shares the checked proof helpers in theorems.c. */
static void approximation_membership_prepare(void) {
  require_real_theorem(state,real_challenge("real-encode-rational"));
  require_real_theorem(state,real_challenge("real-cut-encode"));
}
static Theorem sum_member_schema(Symbol z,Symbol a,Symbol b);
static Theorem sum_member(Symbol z,Symbol a,Symbol b) {
  Symbol ops[]={require_real_sum_lower_set(state),require_rational(state),require_rational_add(state),require_rational_less(state)};
  for(unsigned i=0;i<4;++i)proof_recipes_add_constructor(ops[i]);
  const ProofRecipe r={.library=true,.name="real sum lower set membership.v1",.arity=3,.equation=true,.derive=sum_member_schema};
  return proof_recipe_apply(&r,z,a,b);
}
typedef struct {Symbol a,b;Theorem rational,first,second,below;} SumWitness;
static SumWitness sum_membership_eliminate(Theorem equation,Theorem member) {
  Symbol ops[]={require_rational_add(state),require_rational_less(state),require_rational(state)};FolFold folds[3];
  for(unsigned i=0;i<3;++i)fol_fold_begin(folds+i,ops[i]);
  Theorem parts=logic_rewrite(matched(member,get_thm(equation)->out),equation),ex=logic_and_right(parts);
  Symbol pair=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex);
  SumWitness result={unary(boolean.P0,pair),unary(boolean.P1,pair),logic_and_left(parts),
    logic_and_left(logic_and_left(witness)),logic_and_right(logic_and_left(witness)),logic_and_right(witness)};
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static SumWitness sum_eliminate(Symbol z,Symbol a,Symbol b,Theorem member) {
  return sum_membership_eliminate(sum_member(z,a,b),member);
}
static Theorem sum_membership_introduce(Theorem membership,Symbol u,Symbol v,
                             Theorem rational,Theorem first,Theorem second,Theorem below) {
  Symbol ops[]={require_rational_add(state),require_rational_less(state),require_rational(state)};FolFold folds[3];
  for(unsigned i=0;i<3;++i)fol_fold_begin(folds+i,ops[i]);
  ThmBody parts=real_application(get_thm(membership)->f,boolean.And);
  Theorem witnesses=bool_implications_conjoin(bool_implications_conjoin(first,second),below);
  Theorem exists=fol_exists_intro(parts.y,term(boolean.Pair,u,v),witnesses);
  Theorem result=bool_implications_conjoin(rational,exists);
  result=logic_rewrite_reverse(matched(result,get_thm(membership)->f),membership);
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem sum_introduce(Symbol z,Symbol a,Symbol b,Symbol u,Symbol v,
                             Theorem rational,Theorem first,Theorem second,Theorem below) {
  return sum_membership_introduce(sum_member(z,a,b),u,v,rational,first,second,below);
}
static Theorem supremum_add_commutative(void);
static Theorem supremum_raw_sum_comm(Symbol a,Symbol b);
static Theorem sum_commutative_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;return supremum_raw_sum_comm(a,b);
}
static Theorem sum_commutative(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real sum lower set commutative.v1",.arity=2,.equation=true,.derive=sum_commutative_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem real_add_commutative(void) {
  return supremum_add_commutative();
}
static Theorem cut_outside_schema(Symbol d,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol valid=require_dedekind_cut(state),q=require_rational_set(state);
  Symbol g=unary(valid,d),subset=set_subset(q,d),h=and(g,subset);
  Theorem typed=logic_extract(h,g),inside=cut_property(typed,0),proper=cut_property(typed,2);
  Theorem equal=logic_rewrite(bool_implications_conjoin(inside,logic_extract(h,subset)),set_extensionality(d,q));
  Theorem impossible=logic_contradiction(equal,proper,boolean.False);
  Theorem negative=proof_trans(proof_expand(boolean.Impl,subset,boolean.False),bool_or_false(unary(boolean.Not,subset)));
  Theorem failed=logic_rewrite(logic_curry(impossible),negative);
  Theorem parts=failed_subset(failed,q,d);Symbol w=set_subset_witness(q,d);
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),w,w));
  return logic_rewrite(parts,proof_congruence(boolean.And,carrier,proof_refl(unary(boolean.Not,set_in(w,d)))));
}
static Theorem cut_outside(Symbol d,Theorem typed) {
  const ProofRecipe r={.library=true,.name="real cut exterior rational.v1",.arity=1,.derive=cut_outside_schema};
  Theorem rule=proof_recipe_apply(&r,d,Y,Y);
  return bool_implication_transitive(matched(typed,get_thm(rule)->x),rule);
}
static Theorem cut_upper_schema(Symbol d,Symbol a,Symbol b) {
  Symbol valid=require_dedekind_cut(state),rat=require_rational(state),less=require_rational_less(state),le=require_rational_le(state);
  Symbol g=and(and(unary(valid,d),set_in(a,d)),and(unary(rat,b),unary(boolean.Not,set_in(b,d))));
  Symbol goal=term(le,a,b),h=and(g,unary(boolean.Not,goal));
  Theorem strict=logic_rewrite_reverse(logic_extract(h,unary(boolean.Not,goal)),opened(less,b,a));
  Theorem inside=cut_lower(d,a,b,logic_extract(h,unary(valid,d)),logic_extract(h,set_in(a,d)),logic_extract(h,unary(rat,b)),strict);
  return classical(g,goal,inside,logic_extract(h,unary(boolean.Not,set_in(b,d))));
}
static Theorem cut_upper(Symbol d,Symbol a,Symbol b,Theorem typed,Theorem member,Theorem outside) {
  const ProofRecipe r={.library=true,.name="real cut exterior bound.v1",.arity=3,.derive=cut_upper_schema};
  Theorem rule=proof_recipe_apply(&r,d,a,b),facts=bool_implications_conjoin(bool_implications_conjoin(typed,member),outside);
  return bool_implication_transitive(matched(facts,get_thm(rule)->x),rule);
}
static Theorem sum_valid(void) {
  approximation_membership_prepare();
  Symbol op=require_real_sum_lower_set(state),valid=require_dedekind_cut(state),q=require_rational_set(state),rat=require_rational(state);
  Symbol add=require_rational_add(state),sub=require_rational_sub(state),less=require_rational_less(state),mid=require_rational_midpoint(state);
  fol_prove_constant(q);fol_prove_unary(valid);fol_prove_unary(rat);
  Symbol ops[]={op,valid,rat,add,sub,less,mid,q};for(unsigned i=0;i<8;++i)proof_recipes_add_constructor(ops[i]);
  proof_profile_enter("cut-add rational preparation");
  const char *deps[]={"rat-add-closed","rat-sub-closed","rat-predecessor-less","rat-le-add","rat-less-transitive","rat-midpoint-between","rat-midpoint-closed"};
  for(unsigned i=0;i<7;++i)require_rational_theorem(state,rational_challenge(deps[i]));
  number_set_rational_membership(state);
  proof_profile_leave();
  /* Keep the carrier named too: otherwise binder evaluation opens its
   * universe/selection definition, and membership matching rebuilds it. */
  FolFold folds[8];for(unsigned i=0;i<8;++i)fol_fold_begin(folds+i,ops[i]);
  Symbol sum=term(op,X,Y),g=and(unary(valid,X),unary(valid,Y));
  Theorem typed[]={logic_extract(g,unary(valid,X)),logic_extract(g,unary(valid,Y))},facts[5];
  Theorem definition=opened(valid,sum,sum);Symbol parts[5],rest=get_thm(definition)->f;
  for(unsigned i=0;i<4;++i){ThmBody d=real_application(rest,boolean.And);parts[i]=d.x;rest=d.y;}parts[4]=rest;
  proof_profile_enter("cut-add containment");
  Symbol point0=set_subset_witness(sum,q),local0=and(g,set_in(point0,sum));
  Theorem contained=logic_and_left(logic_rewrite(logic_extract(local0,set_in(point0,sum)),sum_member(point0,X,Y)));
  Theorem carrier0=proof_equation(proof_template_instantiate(number_set_rational_membership(state),point0,point0));
  contained=logic_rewrite_reverse(matched(contained,get_thm(carrier0)->f),carrier0);
  facts[0]=set_subset_intro(sum,q,logic_curry(contained));
  proof_profile_leave();
  proof_profile_enter("cut-add nonempty");

  Symbol a=set_nonempty_witness(X),b=set_nonempty_witness(Y),ab=term(add,a,b),z=term(sub,ab,boolean.True);
  Theorem ma=bool_implication_transitive(cut_property(typed[0],1),set_nonempty_member(X));
  Theorem mb=bool_implication_transitive(cut_property(typed[1],1),set_nonempty_member(Y));
  Theorem rz=logic_from_truth(g,rat_fact("rat-sub-closed",ab,boolean.True));
  Theorem below=logic_from_truth(g,rat_fact("rat-predecessor-less",ab,ab));
  Theorem member=sum_introduce(z,X,Y,a,b,rz,ma,mb,below);
  facts[1]=set_member_nonempty(sum,z,member);
  proof_profile_leave();
  proof_profile_enter("cut-add proper");

  /* The sum of two exterior rationals is itself outside the sum cut. */
  Theorem exterior[]={cut_outside(X,typed[0]),cut_outside(Y,typed[1])};
  a=set_subset_witness(q,X);b=set_subset_witness(q,Y);z=term(add,a,b);
  Symbol equal=eq_value(sum,q),h=and(g,equal);
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),z,z));
  rz=logic_from_truth(h,rat_fact("rat-add-closed",a,b));
  member=logic_rewrite_reverse(matched(rz,get_thm(carrier)->f),carrier);
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(h,equal)),z,true));
  SumWitness witnesses=sum_eliminate(z,X,Y,member);
  Theorem bounds[2];
  bounds[0]=cut_upper(X,witnesses.a,a,logic_weaken(h,typed[0]),witnesses.first,logic_weaken(h,exterior[0]));
  bounds[1]=cut_upper(Y,witnesses.b,b,logic_weaken(h,typed[1]),witnesses.second,logic_weaken(h,exterior[1]));
  Theorem upper=rat_use("rat-le-add",term(boolean.Pair,witnesses.a,a),term(boolean.Pair,witnesses.b,b),bool_implications_conjoin(bounds[0],bounds[1]));
  Theorem denied=logic_rewrite(witnesses.below,opened(less,z,term(add,witnesses.a,witnesses.b)));
  Theorem impossible=logic_contradiction(upper,denied,boolean.False);
  Theorem negative=proof_trans(proof_expand(boolean.Impl,equal,boolean.False),bool_or_false(unary(boolean.Not,equal)));
  facts[2]=logic_rewrite(logic_curry(impossible),negative);
  proof_profile_leave();
  proof_profile_enter("cut-add downward closure");

  Symbol point=fol_witness(parts[3],false),large=unary(boolean.P0,point),small=unary(boolean.P1,point);
  Theorem evaluation=fol_evaluate(point,fol_body(parts[3],false));ThmBody body=real_application(get_thm(evaluation)->f,boolean.Impl);
  h=and(g,body.x);Theorem assumptions=logic_extract(h,body.x),tail=logic_and_right(assumptions);
  witnesses=sum_eliminate(large,X,Y,logic_and_left(assumptions));
  below=rat_use("rat-less-transitive",term(boolean.Pair,small,large),term(add,witnesses.a,witnesses.b),
    bool_implications_conjoin(logic_and_right(tail),witnesses.below));
  carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),small,small));
  rz=logic_rewrite(matched(logic_and_left(tail),get_thm(carrier)->out),carrier);
  member=sum_introduce(small,X,Y,witnesses.a,witnesses.b,rz,witnesses.first,witnesses.second,below);
  facts[3]=fol_all_intro(parts[3],logic_curry(matched(member,body.y)));
  proof_profile_leave();
  proof_profile_enter("cut-add no greatest member");

  point=fol_witness(parts[4],false);evaluation=fol_evaluate(point,fol_body(parts[4],false));
  body=real_application(get_thm(evaluation)->f,boolean.Impl);h=and(g,body.x);
  witnesses=sum_eliminate(point,X,Y,logic_extract(h,body.x));
  ab=term(add,witnesses.a,witnesses.b);Symbol m=term(mid,point,ab);
  Theorem between=rat_use("rat-midpoint-between",point,ab,witnesses.below);
  rz=logic_from_truth(h,rat_fact("rat-midpoint-closed",point,ab));
  member=sum_introduce(m,X,Y,witnesses.a,witnesses.b,rz,witnesses.first,witnesses.second,logic_and_right(between));
  Theorem exists=fol_exists_intro(body.y,m,bool_implications_conjoin(member,logic_and_left(between)));
  facts[4]=fol_all_intro(parts[4],logic_curry(exists));
  proof_profile_leave();
  Theorem result=matched(facts[4],parts[4]);
  for(int i=3;i>=0;--i)result=bool_implications_conjoin(matched(facts[i],parts[i]),result);
  result=logic_rewrite_reverse(result,definition);
  for(int i=7;i>=0;--i)fol_fold_end(folds+i);
  return proof_equation(result);
}

static Theorem real_cut_addition_rational(void);
static Theorem sum_rational(void) {return real_cut_addition_rational();}

static Theorem decode_rational_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol cut=require_rational_cut(state),decode=require_real_cut(state),c=unary(cut,x);
  Theorem t=proof_diagonal_congruence(decode,proof_symm(real_exact("real-encode-rational",x,x)));
  Theorem valid=logic_from_truth(boolean.True,real_fact("rational-cut-valid",x,x));
  Theorem decoded=exact_truth(logic_close(real_use("real-cut-encode",c,c,valid)));
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(decoded)->out));return proof_trans(t,decoded);
}
static Theorem decode_rational(Symbol x) {
  Symbol ops[]={require_rational_cut(state),require_real_cut(state),require_to_rat(state)};
  for(unsigned i=0;i<3;++i){fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);}
  const ProofRecipe r={.library=true,.name="real decoder on normalized rational.v1",.arity=3,.equation=true,.derive=decode_rational_schema};
  return proof_recipe_apply(&r,x,Y,Y);
}
static Theorem real_addition_rational(void);
static Theorem addition_rational(void) {return real_addition_rational();}

static Theorem real_addition_zero(void);
static Theorem decoded_sum(Symbol a,Symbol b);
static Theorem real_cut_zero(void);
static Theorem real_cut_normalized(Symbol x);
/* Legacy cut clients use the public zero theorem, not a second proof. */
static Theorem sum_zero_schema(Symbol d,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol enc=require_real_encode(state),cut=require_real_cut(state),raw=require_real_sum_lower_set(state),x=unary(enc,d);
  Symbol g=unary(require_dedekind_cut(state),d),zero=boolean.False;
  Theorem decode=real_use("real-cut-encode",d,d,logic_assume(g));
  Theorem t=proof_symm(decoded_sum(x,zero));
  t=real_chain(t,proof_diagonal_congruence(cut,real_exact("real-add-zero",x,x)));
  t=real_chain(t,real_cut_normalized(x));
  FolFold fold;fol_fold_begin(&fold,raw);
  Theorem inputs=real_binary_equality(raw,decode,exact_under(g,real_cut_zero()));
  Theorem result=equal_chain(logic_eq_symmetry(inputs),exact_under(g,t));
  result=equal_chain(result,decode);fol_fold_end(&fold);return result;
}
static Theorem addition_zero(void) {return real_addition_zero();}

static Theorem decoded_sum_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol cut=require_real_cut(state),raw=term(require_real_sum_lower_set(state),unary(cut,a),unary(cut,b));
  Theorem inputs=bool_implications_conjoin(logic_from_truth(boolean.True,real_fact("real-cut-valid",a,a)),
    logic_from_truth(boolean.True,real_fact("real-cut-valid",b,b)));
  Theorem valid=real_use("cut-add-valid",unary(cut,a),unary(cut,b),inputs);
  Theorem decoded=exact_truth(logic_close(real_use("real-cut-encode",raw,raw,valid)));
  Theorem t=proof_diagonal_congruence(cut,addition_definition(a,b));
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(decoded)->out));return proof_trans(t,decoded);
}
static Theorem decoded_sum(Symbol a,Symbol b) {
  Symbol ops[]={require_real_cut(state),require_real_encode(state),require_dedekind_cut(state)};
  for(unsigned i=0;i<3;++i){fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);}
  proof_recipes_add_constructor(require_real_add(state));proof_recipes_add_constructor(require_real_sum_lower_set(state));
  const ProofRecipe r={.library=true,.name="real cut of addition.v2",.arity=3,.equation=true,.derive=decoded_sum_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem real_addition_associative(void);
static Theorem addition_associative(void) {return real_addition_associative();}

/* Cut addition contains actual sums of members. Only the first cut needs
 * its no-greatest-element property; the second set may be arbitrary. */
static Theorem sum_endpoint_schema(const Symbol *v) {
  Symbol a=v[0],b=v[1],u=v[2],w=v[3],valid=require_dedekind_cut(state),add=require_rational_add(state);
  Symbol g=and(unary(valid,a),and(set_in(u,a),set_in(w,b)));
  Theorem typed=logic_extract(g,unary(valid,a)),inside=logic_extract(g,set_in(u,a));
  Theorem next=fol_all_eliminate(cut_property(typed,4),u);
  next=logic_apply(next,matched(inside,real_application(get_thm(next)->y,boolean.Impl).x));
  Symbol larger=fol_witness(get_thm(next)->y,true);Theorem higher=fol_exists_eliminate(next);
  Theorem below=logic_rewrite_reverse(logic_and_right(higher),rational_equation(state,"rat-less-translate",term(boolean.Pair,u,larger),w));
  Theorem rational=logic_from_truth(g,rat_fact("rat-add-closed",u,w));
  return sum_introduce(term(add,u,w),a,b,larger,w,rational,logic_and_left(higher),logic_extract(g,set_in(w,b)),below);
}
static Theorem sum_endpoint_law(Symbol a,Symbol b,Symbol u,Symbol v) {
  approximation_membership_prepare();
  require_rational_theorem(state,rational_challenge("rat-less-translate"));
  require_rational_theorem(state,rational_challenge("rat-add-closed"));
  number_set_rational_membership(state);
  Symbol ops[]={require_dedekind_cut(state),require_real_sum_lower_set(state),require_rational_add(state),require_rational_less(state),require_rational(state)};
  fol_prove_unary(ops[0]);fol_prove_unary(ops[4]);FolFold folds[5];
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  const ProofRecipe r={.library=true,.name="real sum of cut members.v1",.arity=4,.derive_many=sum_endpoint_schema};
  Symbol args[]={a,b,u,v};Theorem result=proof_recipe_apply_many(&r,args);
  for(int i=4;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem cut_sum_members(void) {
  return proof_equation(sum_endpoint_law(unary(boolean.P0,X),unary(boolean.P1,X),unary(boolean.P0,Y),unary(boolean.P1,Y)));
}
