/* Cut negation: membership, closure, involution, and order duality.
 * Uses the common real and cut-addition proof helpers. */
static Theorem neg_member_schema(Symbol z,Symbol a,Symbol unused) {
  (void)unused;return unary_approximation_member(z,a,false);
}
static Theorem neg_member(Symbol z,Symbol a) {
  Symbol ops[]={require_real_neg_lower_set(state),require_rational(state),require_rational_neg(state),require_rational_less(state)};
  for(unsigned i=0;i<4;++i)proof_recipes_add_constructor(ops[i]);
  const ProofRecipe r={.library=true,.name="real negation lower set membership.v1",.arity=3,.equation=true,.derive=neg_member_schema};
  return proof_recipe_apply(&r,z,a,Y);
}
static Theorem neg_rational_member(Symbol z,void *data) {
  Symbol a=*(Symbol *)data,cut=require_rational_cut(state),op=require_real_neg_lower_set(state),rat=require_rational(state);
  Symbol neg=require_rational_neg(state),less=require_rational_less(state),le=require_rational_le(state);
  Symbol ca=unary(cut,a),na=unary(neg,a),left=set_in(z,unary(op,ca)),right=set_in(z,unary(cut,na));
  Theorem parts=logic_rewrite(logic_assume(left),neg_member(z,ca)),ex=logic_and_right(parts);
  Symbol w=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex),outside=logic_and_left(witness);
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),w,w));
  Theorem rw=logic_rewrite(matched(logic_and_left(outside),get_thm(carrier)->out),carrier);
  Theorem denied=logic_rewrite(logic_and_right(outside),proof_diagonal_congruence(boolean.Not,cut_member(w,a)));
  Symbol atoms[]={unary(rat,w),term(less,w,a)};
  denied=logic_rewrite(denied,boolean_equation(unary(boolean.Not,and(atoms[0],atoms[1])),term(boolean.Impl,atoms[0],unary(boolean.Not,atoms[1])),2,atoms));
  Theorem aw=logic_apply(denied,rw);
  Theorem order=proof_diagonal_congruence(boolean.Not,opened(less,w,a));
  order=proof_trans(order,proof_equation_symm(proof_instantiate(boolean.involution,term(le,a,w),Y)));
  aw=logic_rewrite(aw,order);
  Theorem negative_order=logic_rewrite_reverse(aw,rational_comparison_negated(state,le,a,w));
  Symbol goal=term(less,z,na),h=and(left,unary(boolean.Not,goal)),nw=unary(neg,w);
  Theorem reverse=logic_rewrite(logic_extract(h,unary(boolean.Not,goal)),proof_diagonal_congruence(boolean.Not,opened(less,z,na)));
  reverse=logic_rewrite(reverse,proof_equation_symm(proof_instantiate(boolean.involution,term(le,na,z),Y)));
  Theorem bound=rat_use("rat-le-transitive",term(boolean.Pair,nw,na),z,bool_implications_conjoin(logic_weaken(h,negative_order),reverse));
  denied=logic_rewrite(logic_weaken(h,logic_and_right(witness)),opened(less,z,nw));
  Theorem below=classical(left,goal,bound,denied);
  Theorem forward=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),below),cut_member(z,na));

  parts=logic_rewrite(logic_assume(right),cut_member(z,na));
  w=unary(require_to_rat(state),a);
  Theorem normal=rational_equation(state,"rat-neg-normalize",a,a);
  Theorem normalize=proof_congruence(less,proof_refl(z),normal);
  below=logic_rewrite(matched(logic_and_right(parts),get_thm(normalize)->out),normalize);
  Theorem self=logic_from_truth(right,rat_fact("rat-less-irreflexive",a,a));
  self=logic_rewrite_reverse(self,proof_diagonal_congruence(boolean.Not,rational_comparison_normalize_first(state,less,a,a)));
  Theorem notmember=proof_trans(proof_diagonal_congruence(boolean.Not,cut_member(w,a)),bool_not_and(unary(rat,w),term(less,w,a)));
  denied=logic_rewrite_reverse(logic_or_intro(self,unary(boolean.Not,unary(rat,w)),true),notmember);
  carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),w,w));
  rw=logic_rewrite_reverse(matched(logic_from_truth(right,rat_fact("to-rat-closed",a,a)),get_thm(carrier)->f),carrier);
  Theorem membership=neg_member(z,ca);ThmBody both=real_application(get_thm(membership)->f,boolean.And);
  ex=fol_exists_intro(both.y,w,bool_implications_conjoin(bool_implications_conjoin(rw,denied),below));
  Theorem backward=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),ex),membership);
  return bool_implies_antisymm(forward,backward);
}
static Theorem neg_rational(void) {
  approximation_membership_prepare();
  fol_prove_unary(require_rational_cut(state));fol_prove_unary(require_real_neg_lower_set(state));fol_prove_unary(require_rational(state));
  const char *deps[]={"rat-le-transitive","rat-le-translate","rat-add-assoc","rat-add-comm","rat-add-neg","rat-add-zero","rat-less-irreflexive","rat-neg-normalize","to-rat-closed","to-rat-idempotent"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_rational_theorem(state,rational_challenge(deps[i]));
  number_set_rational_membership(state);
  rational_comparison_negated(state,require_rational_le(state),X,Y);
  rational_comparison_normalize_first(state,require_rational_less(state),X,Y);
  Symbol op=require_real_neg_lower_set(state),cut=require_rational_cut(state),neg=require_rational_neg(state);
  Symbol ops[]={op,cut,neg,require_rational_less(state),require_rational_le(state),require_rational_set(state),require_rational(state)};
  FolFold folds[7];for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol x=X;Theorem result=set_equal_membership(unary(op,unary(cut,x)),unary(cut,unary(neg,x)),neg_rational_member,&x);
  for(int i=6;i>=0;--i)fol_fold_end(folds+i);
  return eq_introduce(result);
}

static Theorem negation_rational(void) {
  Symbol op=require_real_neg(state),raw=require_real_neg_lower_set(state),enc=require_real_encode(state),to=require_to_rat(state),neg=require_rational_neg(state);
  fol_prove_unary(op);fol_prove_unary(raw);fol_prove_unary(enc);fol_prove_unary(to);
  Theorem inner=proof_diagonal_congruence(raw,decode_rational(X));
  Theorem t=negation_definition(unary(to,X)),middle=proof_diagonal_congruence(enc,inner);
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(middle)->out));t=proof_trans(t,middle);
  middle=proof_diagonal_congruence(enc,real_exact("real-cut-neg-rational",X,X));
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(middle)->out));t=proof_trans(t,middle);
  t=proof_trans(t,real_exact("real-encode-rational",unary(neg,X),X));
  t=proof_trans(t,rational_operation_normalized(state,neg,X,X));return eq_introduce(t);
}
static Theorem subtraction_rational(void) {
  Symbol op=require_real_sub(state),add=require_real_add(state),to=require_to_rat(state),neg=require_rational_neg(state),sub=require_rational_sub(state);
  fol_prove_unary(to);fol_prove_unary(neg);
  Theorem middle=proof_congruence(add,proof_refl(unary(to,X)),real_exact("real-neg-rational",Y,Y));
  Theorem t=opened(op,unary(to,X),unary(to,Y));
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(middle)->out));t=proof_trans(t,middle);
  t=proof_trans(t,proof_congruence(add,proof_refl(unary(to,X)),proof_symm(rational_operation_normalized(state,neg,Y,Y))));
  middle=real_exact("real-add-rational",X,unary(neg,Y));
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(middle)->out));t=proof_trans(t,middle);
  Theorem end=opened(sub,X,Y);
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(end)->f));t=proof_trans(t,proof_symm(end));
  return eq_introduce(t);
}

typedef struct {Symbol value;Theorem rational,exterior,below;} NegWitness;
static NegWitness neg_membership_eliminate(Theorem law,Symbol d,Theorem member) {
  Symbol ops[]={require_rational_neg(state),require_rational_less(state),require_rational(state)};FolFold folds[3];
  for(unsigned i=0;i<3;++i)fol_fold_begin(folds+i,ops[i]);
  Theorem parts=logic_rewrite(matched(member,get_thm(law)->out),law),ex=logic_and_right(parts);
  Symbol w=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex),outside=logic_and_left(witness);
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),w,w));
  Theorem change=proof_congruence(boolean.And,carrier,proof_refl(unary(boolean.Not,set_in(w,d))));
  outside=logic_rewrite(matched(outside,get_thm(change)->out),change);
  NegWitness result={w,logic_and_left(parts),outside,logic_and_right(witness)};
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static NegWitness neg_eliminate(Symbol z,Symbol d,Theorem member) {
  return neg_membership_eliminate(neg_member(z,d),d,member);
}
static Theorem neg_membership_introduce(Theorem law,Symbol d,Symbol w,Theorem rational,Theorem exterior,Theorem below) {
  Symbol ops[]={require_rational_neg(state),require_rational_less(state),require_rational(state)};FolFold folds[3];
  for(unsigned i=0;i<3;++i)fol_fold_begin(folds+i,ops[i]);
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),w,w));
  exterior=logic_rewrite_reverse(exterior,proof_congruence(boolean.And,carrier,proof_refl(unary(boolean.Not,set_in(w,d)))));
  ThmBody parts=real_application(get_thm(law)->f,boolean.And);
  Theorem exists=fol_exists_intro(parts.y,w,bool_implications_conjoin(exterior,below));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(rational,exists),law);
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem neg_introduce(Symbol z,Symbol d,Symbol w,Theorem rational,Theorem exterior,Theorem below) {
  return neg_membership_introduce(neg_member(z,d),d,w,rational,exterior,below);
}
static Theorem neg_exterior_schema(Symbol d,Symbol a,Symbol unused) {
  (void)unused;Symbol valid=require_dedekind_cut(state),neg=require_rational_neg(state),op=require_real_neg_lower_set(state),less=require_rational_less(state);
  Symbol g=and(unary(valid,d),set_in(a,d)),na=unary(neg,a),member=set_in(na,unary(op,d)),h=and(g,member);
  NegWitness w=neg_eliminate(na,d,logic_extract(h,member));
  Theorem below=logic_rewrite(w.below,rational_comparison_negated(state,less,w.value,a));
  Theorem inside=cut_lower(d,a,w.value,logic_extract(h,unary(valid,d)),logic_extract(h,set_in(a,d)),logic_and_left(w.exterior),below);
  Theorem impossible=logic_contradiction(inside,logic_and_right(w.exterior),boolean.False);
  Theorem negative=proof_trans(proof_expand(boolean.Impl,member,boolean.False),bool_or_false(unary(boolean.Not,member)));
  Theorem outside=logic_rewrite(logic_curry(impossible),negative);
  return bool_implications_conjoin(logic_from_truth(g,rat_fact("rat-neg-closed",a,a)),outside);
}
static Theorem neg_exterior(Symbol d,Symbol a,Theorem typed,Theorem member) {
  const ProofRecipe r={.library=true,.name="real negation lower set exterior.v1",.arity=2,.derive=neg_exterior_schema};
  Theorem rule=proof_recipe_apply(&r,d,a,Y),premise=bool_implications_conjoin(typed,member);
  return bool_implication_transitive(matched(premise,get_thm(rule)->x),rule);
}
static Theorem cut_neg_valid(void) {
  approximation_membership_prepare();
  Symbol op=require_real_neg_lower_set(state),valid=require_dedekind_cut(state),rat=require_rational(state),q=require_rational_set(state);
  Symbol neg=require_rational_neg(state),sub=require_rational_sub(state),less=require_rational_less(state),mid=require_rational_midpoint(state);
  fol_prove_constant(q);fol_prove_unary(op);fol_prove_unary(valid);fol_prove_unary(rat);fol_prove_unary(neg);
  const char *deps[]={"rat-neg-closed","rat-sub-closed","rat-predecessor-less","rat-less-transitive","rat-midpoint-between","rat-midpoint-closed"};
  for(unsigned i=0;i<6;++i)require_rational_theorem(state,rational_challenge(deps[i]));
  number_set_rational_membership(state);rational_comparison_negated(state,less,X,Y);
  Symbol ops[]={op,valid,rat,q,neg,sub,less,mid};FolFold folds[8];
  for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol value=unary(op,X),g=unary(valid,X);Theorem typed=logic_assume(g),facts[5];
  Theorem definition=opened(valid,value,value);Symbol parts[5],rest=get_thm(definition)->f;
  for(unsigned i=0;i<4;++i){ThmBody d=real_application(rest,boolean.And);parts[i]=d.x;rest=d.y;}parts[4]=rest;
  Symbol point0=set_subset_witness(value,q),local0=and(g,set_in(point0,value));
  Theorem contained=logic_and_left(logic_rewrite(logic_extract(local0,set_in(point0,value)),neg_member(point0,X)));
  Theorem carrier0=proof_equation(proof_template_instantiate(number_set_rational_membership(state),point0,point0));
  contained=logic_rewrite_reverse(matched(contained,get_thm(carrier0)->f),carrier0);
  facts[0]=set_subset_intro(value,q,logic_curry(contained));

  Theorem exterior=cut_outside(X,typed);Symbol a=set_subset_witness(q,X),na=unary(neg,a),z=term(sub,na,boolean.True);
  Theorem rational=logic_from_truth(g,rat_fact("rat-sub-closed",na,boolean.True));
  Theorem below=logic_from_truth(g,rat_fact("rat-predecessor-less",na,na));
  Theorem member=neg_introduce(z,X,a,rational,exterior,below);
  facts[1]=set_member_nonempty(value,z,member);

  a=set_nonempty_witness(X);z=unary(neg,a);Symbol equal=eq_value(value,q),h=and(g,equal);
  Theorem ma=bool_implication_transitive(cut_property(logic_extract(h,g),1),set_nonempty_member(X));
  Theorem outside=neg_exterior(X,a,logic_extract(h,g),ma);
  rational=logic_and_left(outside);
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),z,z));
  member=logic_rewrite_reverse(matched(rational,get_thm(carrier)->f),carrier);
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(h,equal)),z,true));
  Theorem impossible=logic_contradiction(member,logic_and_right(outside),boolean.False);
  Theorem negative=proof_trans(proof_expand(boolean.Impl,equal,boolean.False),bool_or_false(unary(boolean.Not,equal)));
  facts[2]=logic_rewrite(logic_curry(impossible),negative);

  Symbol point=fol_witness(parts[3],false),large=unary(boolean.P0,point),small=unary(boolean.P1,point);
  Theorem evaluation=fol_evaluate(point,fol_body(parts[3],false));ThmBody body=real_application(get_thm(evaluation)->f,boolean.Impl);
  h=and(g,body.x);Theorem assumptions=logic_extract(h,body.x),tail=logic_and_right(assumptions);
  NegWitness w=neg_eliminate(large,X,logic_and_left(assumptions));
  below=rat_use("rat-less-transitive",term(boolean.Pair,small,large),unary(neg,w.value),bool_implications_conjoin(logic_and_right(tail),w.below));
  carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),small,small));
  rational=logic_rewrite(matched(logic_and_left(tail),get_thm(carrier)->out),carrier);
  member=neg_introduce(small,X,w.value,rational,w.exterior,below);
  facts[3]=fol_all_intro(parts[3],logic_curry(matched(member,body.y)));

  point=fol_witness(parts[4],false);evaluation=fol_evaluate(point,fol_body(parts[4],false));
  body=real_application(get_thm(evaluation)->f,boolean.Impl);h=and(g,body.x);
  w=neg_eliminate(point,X,logic_extract(h,body.x));na=unary(neg,w.value);Symbol m=term(mid,point,na);
  Theorem between=rat_use("rat-midpoint-between",point,na,w.below);
  rational=logic_from_truth(h,rat_fact("rat-midpoint-closed",point,na));
  member=neg_introduce(m,X,w.value,rational,w.exterior,logic_and_right(between));
  Theorem exists=fol_exists_intro(body.y,m,bool_implications_conjoin(member,logic_and_left(between)));
  facts[4]=fol_all_intro(parts[4],logic_curry(exists));
  Theorem result=matched(facts[4],parts[4]);
  for(int i=3;i>=0;--i)result=bool_implications_conjoin(matched(facts[i],parts[i]),result);
  result=logic_rewrite_reverse(result,definition);
  for(int i=7;i>=0;--i)fol_fold_end(folds+i);
  return proof_equation(result);
}

static Theorem neg_involution_schema(Symbol d,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol op=require_real_neg_lower_set(state),neg=require_rational_neg(state),less=require_rational_less(state),valid=require_dedekind_cut(state);
  const char *deps[]={"rat-neg-involution","rat-neg-closed","to-rat-identity"};
  for(unsigned i=0;i<3;++i)require_rational_theorem(state,rational_challenge(deps[i]));
  rational_comparison_negative_swap(state,less,X,Y);
  Symbol ops[]={op,neg,less,valid,require_rational(state),require_rational_set(state)};FolFold folds[6];
  for(unsigned i=0;i<6;++i)fol_fold_begin(folds+i,ops[i]);
  Symbol nd=unary(op,d),nnd=unary(op,nd),g=unary(valid,d);Theorem subsets[2];
  Symbol z=set_subset_witness(nnd,d),h=and(g,set_in(z,nnd));
  NegWitness w=neg_eliminate(z,nd,logic_extract(h,set_in(z,nnd)));
  Symbol goal=set_in(z,d),local=and(h,unary(boolean.Not,goal));
  Theorem exterior=bool_implications_conjoin(logic_weaken(local,w.rational),logic_extract(local,unary(boolean.Not,goal)));
  Theorem swap=rational_comparison_negative_swap(state,less,z,w.value);
  Theorem below=logic_rewrite(matched(w.below,get_thm(swap)->out),swap);
  Theorem member=neg_introduce(w.value,d,z,logic_weaken(local,logic_and_left(w.exterior)),exterior,logic_weaken(local,below));
  member=classical(h,goal,member,logic_weaken(local,logic_and_right(w.exterior)));
  subsets[0]=set_subset_intro(nnd,d,logic_curry(member));

  z=set_subset_witness(d,nnd);h=and(g,set_in(z,d));
  Theorem typed=logic_extract(h,g);member=logic_extract(h,set_in(z,d));
  Theorem at=fol_all_eliminate(cut_property(typed,4),z);ThmBody implication=real_application(get_thm(at)->y,boolean.Impl);
  Theorem ex=logic_apply(at,matched(member,implication.x));Symbol a=fol_witness(get_thm(ex)->y,true);
  Theorem witness=fol_exists_eliminate(ex),ma=logic_and_left(witness);below=logic_and_right(witness);
  exterior=neg_exterior(d,a,typed,ma);
  Theorem identity=logic_eq_symmetry(rat_use("to-rat-identity",a,a,cut_member_rational(d,a,typed,ma)));
  below=logic_eq_rewrite(below,fol_object_congruence(identity,term(less,ctx_lift(z),context.Bvar0)));
  below=logic_rewrite_reverse(below,proof_congruence(less,proof_refl(z),rational_equation(state,"rat-neg-involution",a,a)));
  member=neg_introduce(z,nd,unary(neg,a),cut_member_rational(d,z,typed,member),exterior,below);
  subsets[1]=set_subset_intro(d,nnd,logic_curry(member));
  Theorem result=logic_rewrite(bool_implications_conjoin(subsets[0],subsets[1]),set_extensionality(nnd,d));
  for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem neg_involution(Symbol d,Theorem typed) {
  const ProofRecipe r={.library=true,.name="real negation lower set involution.v1",.arity=3,.derive=neg_involution_schema};
  Theorem rule=proof_recipe_apply(&r,d,Y,Y);
  return bool_implication_transitive(matched(typed,get_thm(rule)->x),rule);
}
static Theorem neg_antitone_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol op=require_real_neg_lower_set(state),g=set_subset(a,b),na=unary(op,a),nb=unary(op,b);
  Symbol z=set_subset_witness(nb,na),h=and(g,set_in(z,nb));
  NegWitness w=neg_eliminate(z,b,logic_extract(h,set_in(z,nb)));
  Theorem inclusion=bool_implication_transitive(logic_extract(h,g),set_subset_eliminate(w.value,a,b));
  Symbol member=set_in(w.value,a),local=and(h,member);
  Theorem inside=logic_apply(logic_weaken(local,inclusion),logic_extract(local,member));
  Theorem impossible=logic_contradiction(inside,logic_weaken(local,logic_and_right(w.exterior)),boolean.False);
  Theorem negative=proof_trans(proof_expand(boolean.Impl,member,boolean.False),bool_or_false(unary(boolean.Not,member)));
  Theorem exterior=bool_implications_conjoin(logic_and_left(w.exterior),logic_rewrite(logic_curry(impossible),negative));
  Theorem result=neg_introduce(z,a,w.value,w.rational,exterior,w.below);
  Theorem point=logic_curry(result),counterexample=set_subset_counterexample(nb,na);
  return logic_rewrite_reverse(matched(point,get_thm(counterexample)->f),counterexample);
}
static Theorem neg_antitone(Symbol a,Symbol b,Theorem inclusion) {
  const ProofRecipe r={.library=true,.name="real negation lower set antitone.v1",.arity=2,.derive=neg_antitone_schema};
  Theorem rule=proof_recipe_apply(&r,a,b,Y);
  return bool_implication_transitive(matched(inclusion,get_thm(rule)->x),rule);
}

static Theorem decoded_neg_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol cut=require_real_cut(state),raw=unary(require_real_neg_lower_set(state),unary(cut,a));
  Theorem valid=real_use("cut-neg-valid",unary(cut,a),a,logic_from_truth(boolean.True,real_fact("real-cut-valid",a,a)));
  Theorem decoded=exact_truth(logic_close(real_use("real-cut-encode",raw,raw,valid)));
  Theorem t=proof_diagonal_congruence(cut,negation_definition(a));
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(decoded)->out));return proof_trans(t,decoded);
}
static Theorem decoded_neg(Symbol a) {
  Symbol ops[]={require_real_cut(state),require_real_encode(state),require_real_neg(state),require_real_neg_lower_set(state),require_dedekind_cut(state)};
  for(unsigned i=0;i<5;++i){fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);}
  const ProofRecipe r={.library=true,.name="real cut of negation.v2",.arity=3,.equation=true,.derive=decoded_neg_schema};
  return proof_recipe_apply(&r,a,Y,Y);
}
static Theorem maximum_duality(void);
static Theorem maximum_dual(void) {
  return maximum_duality();
}
