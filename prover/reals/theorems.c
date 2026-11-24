#include <string.h>
#include "theorems.h"
#include "polynomial.h"
#include "definitions/number-sets.h"
#include "definitions/auxiliary.h"
#include "definitions/universes.h"
#include "definitions/set-theory.h"
#include "prover/core/load-axioms.h"
#include "prover/core/setup.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/context.h"
#include "prover/sets/algebra.h"
#include "prover/sets/regularity.h"
#include "prover/sets/number-sets.h"
#include "prover/sets/universe-index.h"
#include "prover/sets/theorems.h"
#include "definitions/pairs.h"
#include "prover/rationals/theorems.h"
#include "prover/rationals/calculation.h"
#include "prover/arithmetic/theorems.h"

static DefinitionState *state;
static Symbol and(Symbol a,Symbol b){return term(boolean.And,a,b);}
static Theorem opened(Symbol f,Symbol x,Symbol y) {
  ScratchMark mark=theory_scratch_mark();Theorem def=theory_node(f).definition;
  theory_require(def!=0,"real definition");ThmBody d=*get_thm(def);
  Theorem a=proof_template_substitute(d.x,x,y),b=d.x==d.y?a:proof_template_substitute(d.y,x,y);
  Theorem applied=proof_app(d.f,get_thm(a)->out,get_thm(b)->out),result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(def,a,b,applied,result),"real definition expansion");
  return theory_scratch_return(mark,proof_equation_symm(result));
}
/* Join exact equations while respecting named definition boundaries. */
static Theorem real_chain(Theorem first,Theorem second) {
  if(get_thm(first)->f!=get_thm(second)->out)
    first=proof_trans(first,fol_equal(get_thm(first)->f,get_thm(second)->out));
  return proof_trans(first,second);
}
static Theorem real_order_cuts(Symbol a,Symbol b);
static Theorem addition_definition(Symbol a,Symbol b);
static Theorem unary_approximation_member(Symbol z,Symbol a,bool reciprocal);
static Theorem negation_definition(Symbol a);
static Theorem inverse_definition(Symbol a);
static Theorem maximum_cut_encoding(Symbol a,Symbol b);
static Theorem comparison_cuts(Symbol op,Symbol a,Symbol b) {
  return op==require_real_le(state)?real_order_cuts(a,b):opened(op,a,b);
}
static Theorem matched(Theorem t,Symbol target) {
  return get_thm(t)->y==target?t:logic_rewrite(t,fol_equal(get_thm(t)->y,target));
}
/* Local selection uses native ite equality; no expansion of either branch. */
static Theorem selection(Symbol c,Symbol a,Symbol b) {
  Theorem t=proof_trans(ite_same_then(c,a,b,a),ite_diagonal(c,a));
  return conditional_predicate_with_round(conditional_selection(c,ite(c,a,b),a,t),logic_proposition(c));
}
static Theorem normalize_identity(void) {
  Symbol real=require_real(state),to=require_to_real(state),guard=unary(real,X);
  Theorem t=selection(guard,X,boolean.False);
  return logic_rewrite(t,proof_congruence(equality_axioms.Eq,proof_symm(opened(to,X,X)),proof_refl(X)));
}
static Theorem normalize_idempotent(void) {
  Symbol real=require_real(state),to=require_to_real(state),zero=boolean.False;
  fol_prove_constant(require_rational_set(state));fol_prove_unary(real);
  FolFold fold;fol_fold_begin(&fold,real);
  Symbol c=unary(real,X),r0=unary(real,zero),value=unary(to,X);
  Theorem inner=opened(to,X,X),outer=opened(to,value,value);
  Theorem predicate=proof_diagonal_congruence(real,inner);
  Theorem propagate=fol_ite_argument(real,c,X,zero,X,false);
  predicate=proof_trans(predicate,fol_equal(get_thm(predicate)->f,get_thm(propagate)->out));
  predicate=proof_trans(predicate,propagate);
  Theorem pairs=proof_congruence(boolean.Pair,inner,proof_symm(ite_diagonal(c,zero)));
  pairs=proof_trans(pairs,ite_congruence(boolean.Pair,c,X,zero,zero,zero));
  Theorem t=proof_trans(outer,proof_congruence(conditional.Ite,predicate,pairs));
  t=proof_trans(t,ite_congruence(conditional.Ite,c,c,r0,term(boolean.Pair,X,zero),term(boolean.Pair,zero,zero)));
  t=proof_trans(t,ite_rewrite(proof_refl(c),proof_refl(ite(c,X,zero)),ite_diagonal(r0,zero)));
  t=proof_trans(t,ite_same_then(c,X,zero,zero));
  t=proof_trans(t,proof_symm(inner));fol_fold_end(&fold);return eq_introduce(t);
}
static Theorem cut_set_membership(void) {
  Symbol q=require_rational_set(state),cuts=require_dedekind_cuts(state),valid=require_dedekind_cut(state);
  Symbol body=unary(valid,context.Bvar0),power=set_powerset(q),p=unary(valid,X);
  fol_prove_constant(q);
  FolFold fold;fol_fold_begin(&fold,valid);
  Theorem membership=proof_congruence(sets.In,proof_refl(X),opened(cuts,X,Y));
  membership=proof_trans(membership,set_select_membership(X,power,body));
  membership=proof_trans(membership,proof_congruence(boolean.And,proof_symm(set_powerset_membership(X,q)),fol_evaluate(X,body)));
  Theorem expanded=opened(valid,X,X);
  Theorem subset=logic_and_left(logic_rewrite(logic_assume(p),expanded));
  Theorem reverse=bool_implications_conjoin(subset,logic_assume(p));
  Theorem forward=logic_and_right(logic_assume(and(set_subset(X,q),p)));
  Theorem equal=bool_implies_antisymm(forward,reverse);
  membership=proof_trans(membership,equal);
  fol_fold_end(&fold);return eq_introduce(membership);
}
static Theorem order_transitive(void) {
  Symbol cut=require_real_cut(state),le=require_real_le(state);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=Y;
  Theorem law=proof_equation(set_subset_transitive(unary(cut,a),unary(cut,b),unary(cut,c)));
  Theorem premise=proof_congruence(boolean.And,comparison_cuts(le,a,b),comparison_cuts(le,b,c));
  Theorem bridge=proof_congruence(boolean.Impl,premise,comparison_cuts(le,a,c));
  return proof_trans(law,proof_symm(bridge));
}
static Theorem tag_outside(void) {
  Symbol k=require_kuratowski_pair(state),pair=term(k,X,Y),single=set_singleton(X),both=set_upair(X,Y);
  Symbol guard=set_in(pair,X);
  Theorem self=logic_from_truth(guard,proof_equation(eq_reflexive(single)));
  self=logic_or_intro(self,eq_value(single,both),false);
  Theorem middle=logic_rewrite_reverse(self,set_upair_membership(single,single,both));
  Theorem bridge=proof_congruence(sets.In,proof_refl(single),opened(k,X,Y));
  middle=logic_rewrite_reverse(matched(middle,get_thm(bridge)->f),bridge);
  Theorem last=logic_from_truth(guard,proof_symm(set_singleton_contains(X)));
  Theorem cycle=bool_implications_conjoin(logic_assume(guard),bool_implications_conjoin(last,middle));
  Theorem forbidden=logic_from_truth(guard,set_no_three_cycle(pair,X,single));
  return logic_refute(cycle,forbidden);
}
static Theorem rational_is_real(Symbol x,Theorem rational) {
  Symbol real=require_real(state);Theorem def=opened(real,x,x);
  ThmBody d=*get_thm(theory_node(get_thm(def)->f).definition);
  Theorem result=logic_or_intro(logic_from_truth(boolean.True,rational),d.y,false);
  return logic_close(logic_rewrite_reverse(matched(result,get_thm(def)->f),def));
}
static Theorem rational_embedding(void) {
  Theorem fact=rational_truth(state,"to-rat-closed",X,X);
  return rational_is_real(unary(require_to_rat(state),X),fact);
}
static Theorem real_zero(void) {
  const DefinitionChallenge *c=arithmetic_challenge("int-zero");
  Theorem integer=proof_equation(require_arithmetic_theorem(state,c));
  Symbol statement=definition_require(state,&c->recipe);
  integer=proof_trans(integer,opened(statement,X,Y));
  Theorem rational=bool_apply_implication(rational_implication(state,"rational-integer",boolean.False,boolean.False),integer);
  return rational_is_real(boolean.False,rational);
}
static Theorem normalize_valid(void) {
  Symbol real=require_real(state),to=require_to_real(state),z=boolean.False;
  fol_prove_constant(require_rational_set(state));fol_prove_unary(real);
  Symbol c=unary(real,X);
  FolFold fold;fol_fold_begin(&fold,real);
  Theorem t=proof_diagonal_congruence(real,opened(to,X,X));
  Theorem propagation=fol_ite_argument(real,c,X,z,X,false);
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(propagation)->out));
  t=proof_trans(t,propagation);
  Theorem zero=real_zero();
  zero=proof_trans(zero,fol_equal(get_thm(zero)->f,unary(real,z)));
  t=proof_trans(t,ite_rewrite(proof_refl(c),proof_refl(c),proof_symm(zero)));
  t=proof_trans(t,ite_boolean_implies(c,c));
  t=proof_trans(t,proof_congruence(boolean.Impl,proof_symm(logic_proposition(c)),proof_refl(c)));
  t=proof_trans(t,bool_implies_refl(c));fol_fold_end(&fold);return proof_symm(t);
}
static Theorem predicate_context(Symbol op) {
  fol_prove_constant(require_rational_set(state));fol_prove_unary(op);
  FolFold fold;fol_fold_begin(&fold,op);
  Theorem result=eq_introduce(fol_fold_context(op,X,X,Y));
  fol_fold_end(&fold);return result;
}
static Theorem cut_context(void){return predicate_context(require_dedekind_cut(state));}
static Theorem real_context(void){return predicate_context(require_real(state));}
static Theorem natural_set(void){return eq_introduce(number_set_natural_membership(state));}
static Theorem integer_set(void){return eq_introduce(number_set_integer_membership(state));}
static Theorem rational_set(void){return eq_introduce(number_set_rational_membership(state));}
/* Rational cuts are handled by one membership equation and one order
 * embedding. The latter also gives injectivity without cut-validity or density. */
static Theorem cut_member_schema(Symbol x,Symbol y,Symbol unused) {
  (void)unused;Symbol cut=require_rational_cut(state),less=require_rational_less(state);
  Symbol q=require_rational_set(state);fol_prove_constant(q);
  fol_prove_unary(require_rational(state));fol_prove_unary(cut);
  FolFold fold;fol_fold_begin(&fold,less);
  Theorem d=opened(cut,y,y);ThmBody select=*get_thm(theory_node(get_thm(d)->f).definition);
  Theorem t=proof_congruence(sets.In,proof_refl(x),d);
  t=proof_trans(t,set_select_membership(x,select.x,select.y));
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),x,x));
  t=proof_trans(t,proof_congruence(boolean.And,carrier,fol_evaluate(x,select.y)));
  fol_fold_end(&fold);return t;
}
static Theorem cut_member(Symbol x,Symbol y) {
  proof_recipes_add_constructor(require_rational_cut(state));
  proof_recipes_add_constructor(require_rational_less(state));
  proof_recipes_add_constructor(require_rational(state));
  const ProofRecipe recipe={.name="real rational cut membership.v1",.arity=2,.equation=true,.derive=cut_member_schema};
  return proof_recipe_apply(&recipe,x,y,Y);
}
static Theorem classical(Symbol guard,Symbol goal,Theorem positive,Theorem negative) {
  Theorem t=proof_trans(logic_refute(positive,negative),proof_symm(bool_implies_not_and(guard,goal)));
  return proof_as_application(t,boolean.Impl,guard,goal);
}
/* Instantiate the proved body, preserving the foreign (possibly quantified)
 * arguments. Do not ask a formula matcher to reopen a challenge at a large
 * choice expression. */
static Theorem rat_fact(const char *name,Symbol x,Symbol y) {
  const DefinitionChallenge *c=rational_challenge(name);
  Symbol statement=definition_require(state,&c->recipe);
  Theorem t=proof_equation(require_rational_theorem(state,c));
  t=proof_trans(t,opened(statement,X,Y));
  return proof_equation(proof_template_instantiate(t,x,y));
}
static Theorem rat_use(const char *name,Symbol x,Symbol y,Theorem premise) {
  Theorem truth=rat_fact(name,x,y);
  ThmBody body=*get_thm(theory_node(get_thm(truth)->f).definition);
  theory_require(body.f==boolean.Impl,"rational implication body");
  Theorem rule=proof_as_application(truth,boolean.Impl,body.x,body.y);
  return bool_implication_transitive(matched(premise,get_thm(rule)->x),rule);
}
static Theorem cut_order_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol cut=require_rational_cut(state),less=require_rational_less(state),le=require_rational_le(state);
  Symbol rat=require_rational(state),to=require_to_rat(state);
  fol_prove_unary(cut);fol_prove_unary(rat);fol_prove_unary(to);
  Symbol ca=unary(cut,a),cb=unary(cut,b),ab=term(le,a,b),subset=set_subset(ca,cb);
  Symbol w=set_subset_witness(ca,cb),member=set_in(w,ca),g=and(ab,member);
  Symbol goal=term(less,w,b),local=and(g,unary(boolean.Not,goal));
  Theorem bw=logic_rewrite(logic_extract(local,unary(boolean.Not,goal)),
    proof_diagonal_congruence(boolean.Not,opened(less,w,b)));
  bw=logic_rewrite(bw,proof_equation_symm(proof_instantiate(boolean.involution,term(le,b,w),Y)));
  Theorem aw=rat_use("rat-le-transitive",term(boolean.Pair,a,b),w,
    bool_implications_conjoin(logic_extract(local,ab),bw));
  Theorem wa=logic_and_right(logic_rewrite(logic_extract(local,member),cut_member(w,a)));
  Theorem denied=logic_rewrite(wa,opened(less,w,a));
  Theorem wb=classical(g,goal,aw,denied);
  Theorem typed=logic_and_left(logic_rewrite(logic_extract(g,member),cut_member(w,a)));
  Theorem next=logic_rewrite_reverse(bool_implications_conjoin(typed,wb),cut_member(w,b));
  Theorem forward=set_subset_intro(ca,cb,logic_curry(next));

  /* If a <= b fails, toRat(b) separates the two cuts. */
  Symbol v=unary(to,b),no=unary(boolean.Not,ab),h=and(subset,no);
  Theorem va=logic_rewrite_reverse(logic_extract(h,no),opened(less,b,a));
  va=logic_rewrite_reverse(va,rational_comparison_normalize_first(state,less,b,a));
  Theorem typed_v=logic_from_truth(h,rational_truth(state,"to-rat-closed",b,b));
  Theorem membership=cut_member(v,a);
  Theorem in_a=logic_rewrite_reverse(matched(bool_implications_conjoin(typed_v,va),get_thm(membership)->f),membership);
  Theorem included=bool_implication_transitive(logic_extract(h,subset),set_subset_eliminate(v,ca,cb));
  Theorem in_b=logic_apply(included,in_a);
  Theorem vb=logic_and_right(logic_rewrite(in_b,cut_member(v,b)));
  vb=logic_rewrite(vb,rational_comparison_normalize_first(state,less,b,b));
  Theorem notself=logic_from_truth(h,rational_truth(state,"rat-less-irreflexive",b,b));
  Theorem backward=classical(subset,ab,vb,notself);
  return bool_implies_antisymm(backward,forward);
}
static Theorem cut_order(Symbol a,Symbol b) {
  proof_recipes_add_constructor(require_rational_cut(state));
  proof_recipes_add_constructor(require_rational_le(state));
  const ProofRecipe recipe={.name="real rational cut order.v1",.arity=2,.equation=true,.derive=cut_order_schema};
  return proof_recipe_apply(&recipe,a,b,Y);
}
static Theorem rational_cut_membership(void){return eq_introduce(cut_member(X,Y));}
static Theorem rational_cut_order(void){return eq_introduce(cut_order(X,Y));}
static Theorem rational_cut_injective(void) {
  Symbol cut=require_rational_cut(state);fol_prove_unary(cut);
  Theorem t=proof_symm(set_extensionality(unary(cut,X),unary(cut,Y)));
  t=proof_trans(t,proof_congruence(boolean.And,cut_order(X,Y),cut_order(Y,X)));
  Theorem order=proof_symm(rational_equation(state,"rat-eq-order",X,Y));
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(order)->out));
  t=proof_trans(t,order);
  return eq_introduce(t);
}
static ThmBody real_application(Symbol value,Symbol op) {
  if(value==op)return (ThmBody){value,op,X,theory_node(op).unary?X:Y};
  ThmBody d=*get_thm(theory_node(value).definition);
  theory_require(d.f==op,"real proof expression shape");return d;
}
static Theorem truth_match(Theorem t,Symbol formula) {
  t=proof_equation(t);return proof_trans(t,fol_equal(get_thm(t)->f,formula));
}
static Theorem cut_valid(void) {
  Symbol cut=require_rational_cut(state),valid=require_dedekind_cut(state),rat=require_rational(state);
  Symbol less=require_rational_less(state),mid=require_rational_midpoint(state),sub=require_rational_sub(state);
  Symbol q=require_rational_set(state),to=require_to_rat(state);
  fol_prove_constant(q);fol_prove_unary(cut);fol_prove_unary(valid);fol_prove_unary(rat);fol_prove_unary(to);
  const char *dependencies[]={"rat-less-transitive","rat-midpoint-between","rat-midpoint-closed",
    "rat-sub-closed","rat-predecessor-less","to-rat-closed","rat-less-irreflexive","to-rat-idempotent"};
  for(size_t i=0;i<sizeof(dependencies)/sizeof(*dependencies);++i)
    require_rational_theorem(state,rational_challenge(dependencies[i]));
  FolFold folds[3];fol_fold_begin(folds,cut);fol_fold_begin(folds+1,less);fol_fold_begin(folds+2,rat);
  proof_recipes_add_constructor(mid);
  proof_recipes_add_constructor(less);proof_recipes_add_constructor(rat);
  Symbol c=unary(cut,X);Theorem definition=opened(valid,c,c);
  Symbol parts[5],rest=get_thm(definition)->f;
  for(unsigned i=0;i<4;++i){ThmBody d=real_application(rest,boolean.And);parts[i]=d.x;rest=d.y;}parts[4]=rest;
  Theorem facts[5];Theorem cutdef=opened(cut,X,X);
  ThmBody selected=real_application(get_thm(cutdef)->f,require_select(state));
  facts[0]=proof_trans(proof_equation(set_select_subset(selected.x,selected.y)),
    proof_congruence(sets.Subset,proof_symm(cutdef),proof_refl(q)));

  Symbol w=term(sub,X,boolean.True),empty=eq_value(c,boolean.False);
  Theorem typed=logic_from_truth(empty,rational_truth(state,"rat-sub-closed",X,boolean.True));
  Theorem below=logic_from_truth(empty,rational_truth(state,"rat-predecessor-less",X,X));
  Theorem member=cut_member(w,X);
  Theorem inside=logic_rewrite_reverse(matched(bool_implications_conjoin(typed,below),get_thm(member)->f),member);
  Theorem impossible=logic_eq_rewrite(inside,logic_eq_argument(sets.In,logic_assume(empty),w,true));
  impossible=logic_rewrite(impossible,set_empty(w));
  facts[1]=logic_refute(impossible,logic_from_truth(empty,proof_refl(boolean.True)));

  Symbol v=unary(to,X),equal=eq_value(c,q);
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),v,v));
  Theorem inv=logic_rewrite_reverse(matched(logic_from_truth(equal,rational_truth(state,"to-rat-closed",X,X)),get_thm(carrier)->f),carrier);
  inv=logic_eq_rewrite(inv,logic_eq_argument(sets.In,logic_eq_symmetry(logic_assume(equal)),v,true));
  Theorem bad=logic_and_right(logic_rewrite(inv,cut_member(v,X)));
  Theorem n1=rational_comparison_normalized(state,less,X,X),n2=rational_comparison_normalized(state,less,v,X);
  Theorem bridge=proof_trans(proof_symm(n2),proof_congruence(less,rational_equation(state,"to-rat-idempotent",X,X),proof_refl(v)));
  bridge=proof_trans(bridge,n1);bad=logic_rewrite(bad,bridge);
  facts[2]=logic_refute(bad,logic_from_truth(equal,rational_truth(state,"rat-less-irreflexive",X,X)));

  /* One paired quantifier for downward closure. */
  Symbol lower=parts[3],point=fol_witness(lower,false),a=unary(boolean.P0,point),b=unary(boolean.P1,point);
  Theorem evaluation=fol_evaluate(point,fol_body(lower,false));
  ThmBody lowerbody=real_application(get_thm(evaluation)->f,boolean.Impl);Symbol g=lowerbody.x;
  Theorem ax=logic_and_right(logic_rewrite(matched(logic_and_left(logic_assume(g)),set_in(a,c)),cut_member(a,X)));
  Theorem tail=logic_and_right(logic_assume(g));
  Theorem ba=logic_and_right(tail);
  Theorem bx=rat_use("rat-less-transitive",term(boolean.Pair,b,a),X,bool_implications_conjoin(ba,ax));
  Theorem rb_eq=proof_equation(proof_template_instantiate(number_set_rational_membership(state),b,b));
  Theorem rb=logic_rewrite(matched(logic_and_left(tail),get_thm(rb_eq)->out),rb_eq);
  member=cut_member(b,X);
  Theorem down=logic_rewrite_reverse(matched(bool_implications_conjoin(rb,bx),get_thm(member)->f),member);
  down=matched(down,lowerbody.y);
  facts[3]=logic_close(fol_all_intro(lower,logic_from_truth(boolean.True,proof_equation(down))));

  Symbol open=parts[4];point=fol_witness(open,false);
  evaluation=fol_evaluate(point,fol_body(open,false));
  ThmBody openbody=real_application(get_thm(evaluation)->f,boolean.Impl);g=openbody.x;
  Theorem px=logic_and_right(logic_rewrite(matched(logic_assume(g),set_in(point,c)),cut_member(point,X)));
  Theorem bounds=rat_use("rat-midpoint-between",point,X,px);
  Symbol m=term(mid,point,X);
  typed=logic_from_truth(g,rat_fact("rat-midpoint-closed",point,X));
  member=cut_member(m,X);
  inside=logic_rewrite_reverse(matched(bool_implications_conjoin(typed,logic_and_right(bounds)),get_thm(member)->f),member);
  Theorem witness=bool_implications_conjoin(inside,logic_and_left(bounds));
  Theorem exists=fol_exists_intro(openbody.y,m,witness);
  facts[4]=logic_close(fol_all_intro(open,logic_from_truth(boolean.True,proof_equation(exists))));
  Theorem combined=logic_from_truth(boolean.True,truth_match(facts[4],parts[4]));
  for(int i=3;i>=0;--i)combined=bool_implications_conjoin(logic_from_truth(boolean.True,truth_match(facts[i],parts[i])),combined);
  Theorem result=proof_trans(logic_close(combined),proof_symm(definition));
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem real_fact(const char *name,Symbol x,Symbol y) {
  const DefinitionChallenge *c=real_challenge(name);
  Symbol statement=definition_require(state,&c->recipe);
  Theorem t=proof_equation(require_real_theorem(state,c));
  t=proof_trans(t,opened(statement,X,Y));
  return proof_equation(proof_template_instantiate(t,x,y));
}
static Theorem exact_truth(Theorem truth) {
  truth=proof_equation(truth);ThmBody d=real_application(get_thm(truth)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(truth,equality_axioms.Eq,d.x,d.y));
}
static Theorem real_exact(const char *name,Symbol x,Symbol y) {
  return exact_truth(real_fact(name,x,y));
}
static Theorem selected_true(Theorem truth,Symbol yes,Symbol no) {
  return proof_trans(ite_rewrite(proof_symm(proof_equation(truth)),proof_refl(yes),proof_refl(no)),ite_true(yes,no));
}
/* A rational cut has exactly one rational endpoint. The existential witness
 * used by realEncode is therefore the original normalized rational. */
static Theorem encode_rational(void) {
  Symbol cut=require_rational_cut(state),enc=require_real_encode(state),israt=require_cut_rational(state);
  Symbol rat=require_rational(state),to=require_to_rat(state),q=require_rational_set(state);
  fol_prove_constant(q);fol_prove_unary(cut);fol_prove_unary(enc);fol_prove_unary(israt);fol_prove_unary(rat);fol_prove_unary(to);
  proof_recipes_add_constructor(cut);proof_recipes_add_constructor(to);proof_recipes_add_constructor(rat);
  require_real_theorem(state,real_challenge("rational-cut-valid"));
  require_real_theorem(state,real_challenge("rational-cut-injective"));
  require_rational_theorem(state,rational_challenge("to-rat-identity"));
  Symbol c=unary(cut,X),n=unary(to,X);
  FolFold folds[2];fol_fold_begin(folds,cut);fol_fold_begin(folds+1,rat);
  Theorem existsdef=opened(israt,c,c);Symbol exists=get_thm(existsdef)->f;
  Theorem identity=rational_equation(state,"to-rat-idempotent",X,X);
  Theorem cuts=proof_trans(proof_equation(eq_introduce(identity)),proof_symm(real_exact("rational-cut-injective",n,X)));
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),n,n));
  Theorem typed=logic_from_truth(boolean.True,rat_fact("to-rat-closed",X,X));
  typed=logic_rewrite_reverse(matched(typed,get_thm(carrier)->f),carrier);
  Theorem ex=fol_exists_intro(exists,n,bool_implications_conjoin(typed,logic_from_truth(boolean.True,cuts)));
  Theorem witness=fol_exists_eliminate(ex);Symbol w=fol_witness(exists,true);
  Theorem member=logic_and_left(witness),same=logic_and_right(witness);
  carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),w,w));
  member=logic_rewrite(matched(member,get_thm(carrier)->out),carrier);
  Theorem normalized=rat_use("to-rat-identity",w,w,member);
  Theorem equal=logic_rewrite(same,real_exact("rational-cut-injective",w,X));
  equal=logic_eq_transitive(logic_eq_symmetry(normalized),equal);
  Theorem chosen=exact_truth(logic_close(equal));
  Theorem is=proof_trans(logic_close(ex),proof_symm(existsdef));
  Theorem valid=real_fact("rational-cut-valid",X,X);
  Theorem def=opened(enc,c,c);ThmBody outer=real_application(get_thm(def)->f,conditional.Ite);
  ThmBody branches=real_application(outer.y,boolean.Pair),inner=real_application(branches.x,conditional.Ite);
  ThmBody choices=real_application(inner.y,boolean.Pair);
  valid=truth_match(valid,outer.x);is=truth_match(is,inner.x);
  Theorem result=proof_trans(def,selected_true(valid,branches.x,branches.y));
  result=proof_trans(result,selected_true(is,choices.x,choices.y));
  result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(chosen)->out));
  result=proof_trans(result,chosen);
  fol_fold_end(folds+1);fol_fold_end(folds);return eq_introduce(result);
}
static Theorem decode_valid(void) {
  Symbol decode=require_real_cut(state),valid=require_dedekind_cut(state),real=require_real(state);
  Symbol to=require_to_real(state),rat=require_rational(state),cut=require_rational_cut(state);
  fol_prove_constant(require_rational_set(state));fol_prove_unary(valid);fol_prove_unary(real);
  fol_prove_unary(to);fol_prove_unary(rat);fol_prove_unary(cut);fol_prove_unary(decode);
  proof_recipes_add_constructor(to);proof_recipes_add_constructor(real);proof_recipes_add_constructor(valid);
  proof_recipes_add_constructor(cut);proof_recipes_add_constructor(rat);
  require_real_theorem(state,real_challenge("rational-cut-valid"));
  require_real_theorem(state,real_challenge("real-normalize-valid"));
  Symbol r=unary(to,X);
  Theorem isreal=real_fact("real-normalize-valid",X,X);
  isreal=proof_trans(isreal,opened(real,r,r));
  ThmBody cases=real_application(get_thm(isreal)->f,boolean.Or);
  ThmBody tag=real_application(cases.y,boolean.And),properties=real_application(tag.y,boolean.And);
  Symbol yes=and(boolean.True,cases.x),no=and(boolean.True,cases.y);
  Theorem left=logic_or_intro(logic_extract(yes,cases.x),properties.x,false);
  Theorem right=logic_or_intro(logic_extract(no,properties.x),cases.x,true);
  Theorem disjunction=logic_close(logic_or_cases(logic_from_truth(boolean.True,isreal),left,right));
  FolFold fold;fol_fold_begin(&fold,valid);
  Theorem def=opened(decode,X,X);ThmBody application=real_application(get_thm(def)->f,conditional.Ite);
  ThmBody branches=real_application(application.y,boolean.Pair);
  Theorem t=proof_diagonal_congruence(valid,def);
  Theorem propagation=fol_ite_argument(valid,application.x,branches.x,branches.y,branches.x,false);
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(propagation)->out));t=proof_trans(t,propagation);
  Theorem vc=truth_match(real_fact("rational-cut-valid",r,r),unary(valid,branches.x));
  t=proof_trans(t,ite_rewrite(proof_refl(application.x),proof_symm(vc),proof_refl(unary(valid,branches.y))));
  t=proof_trans(t,ite_boolean_or(application.x,unary(valid,branches.y)));
  t=proof_trans(t,proof_congruence(boolean.Or,proof_symm(logic_proposition(application.x)),proof_refl(unary(valid,branches.y))));
  disjunction=truth_match(disjunction,get_thm(t)->f);
  Theorem result=proof_trans(disjunction,proof_symm(t));fol_fold_end(&fold);return result;
}
/* Under a rounded branch condition, introduce a Boolean ite by its exact
 * Boolean selection equation; no conditional object rewriting is needed. */
static Theorem boolean_selected(Symbol c,Symbol a,Symbol b,Theorem condition,Theorem value,bool yes) {
  Theorem rounding=proof_symm(logic_proposition(c));
  Theorem t=ite_boolean_selection(c,a,b);
  t=proof_trans(t,proof_congruence(boolean.Or,
    proof_congruence(boolean.And,rounding,proof_refl(a)),
    proof_congruence(boolean.And,proof_diagonal_congruence(boolean.Not,rounding),proof_refl(b))));
  Theorem branch=bool_implications_conjoin(condition,value);
  branch=logic_or_intro(branch,yes?and(unary(boolean.Not,c),b):and(c,a),!yes);
  return logic_rewrite_reverse(branch,t);
}
static Theorem predicate_selection(Symbol op,Symbol c,Symbol a,Symbol b) {
  Theorem t=fol_ite_argument(op,c,a,b,a,false);
  Symbol start=unary(op,ite(c,a,b));
  return proof_trans(fol_equal(start,get_thm(t)->out),t);
}
static Theorem tagged_real(Symbol d,Theorem properties) {
  Symbol q=require_rational_set(state),k=require_kuratowski_pair(state),unpair=require_kuratowski_unpair(state);
  Symbol real=require_real(state),valid=require_dedekind_cut(state),israt=require_cut_rational(state),rat=require_rational(state);
  Symbol tag=term(k,q,d),payload=unary(boolean.P1,unary(unpair,tag));
  Theorem projection=proof_diagonal_congruence(boolean.P1,rational_equation(state,"kuratowski-unpair",q,d));
  projection=proof_trans(fol_equal(payload,get_thm(projection)->out),projection);
  Theorem tag_equal=proof_symm(proof_congruence(k,proof_refl(q),projection));
  Theorem eq=logic_from_truth(get_thm(properties)->x,proof_equation(eq_introduce(tag_equal)));
  Theorem v=logic_rewrite_reverse(logic_and_left(properties),proof_diagonal_congruence(valid,projection));
  Theorem n=logic_rewrite_reverse(logic_and_right(properties),proof_diagonal_congruence(boolean.Not,proof_diagonal_congruence(israt,projection)));
  Theorem result=logic_or_intro(bool_implications_conjoin(eq,bool_implications_conjoin(v,n)),unary(rat,tag),true);
  Theorem def=opened(real,tag,tag);
  return logic_rewrite_reverse(matched(result,get_thm(def)->f),def);
}
static Theorem encode_valid(void) {
  Symbol enc=require_real_encode(state),real=require_real(state),rat=require_rational(state),cut=require_rational_cut(state);
  Symbol valid=require_dedekind_cut(state),israt=require_cut_rational(state),q=require_rational_set(state);
  fol_prove_constant(q);Symbol ops[]={enc,real,rat,cut,valid,israt};
  for(unsigned i=0;i<6;++i){fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);}
  require_rational_theorem(state,rational_challenge("kuratowski-unpair"));
  Theorem zero=real_zero();
  FolFold folds[4];fol_fold_begin(folds,real);fol_fold_begin(folds+1,cut);fol_fold_begin(folds+2,rat);fol_fold_begin(folds+3,valid);
  Theorem def=opened(enc,X,X);ThmBody outer=real_application(get_thm(def)->f,conditional.Ite);
  ThmBody branches=real_application(outer.y,boolean.Pair),inner=real_application(branches.x,conditional.Ite),choices=real_application(inner.y,boolean.Pair);
  Symbol g=outer.x,c=inner.x,yes=and(g,c),no=and(g,unary(boolean.Not,c));
  Theorem exists=logic_rewrite(logic_extract(yes,c),opened(israt,X,X));
  Symbol existential=get_thm(exists)->y,w=fol_witness(existential,true);
  Theorem witness=fol_exists_eliminate(exists),member=logic_and_left(witness);
  Theorem membership=proof_equation(proof_template_instantiate(number_set_rational_membership(state),w,w));
  member=logic_rewrite(matched(member,get_thm(membership)->out),membership);
  Theorem realdef=opened(real,w,w);ThmBody disj=real_application(get_thm(realdef)->f,boolean.Or);
  Theorem chosen=logic_or_intro(member,disj.y,false);
  chosen=logic_rewrite_reverse(matched(chosen,get_thm(realdef)->f),realdef);
  chosen=matched(chosen,unary(real,choices.x));
  Theorem tag=tagged_real(X,bool_implications_conjoin(logic_extract(no,g),logic_extract(no,unary(boolean.Not,c))));
  tag=matched(tag,unary(real,choices.y));
  Symbol a=unary(real,choices.x),b=unary(real,choices.y);
  Theorem left=boolean_selected(c,a,b,logic_extract(yes,c),chosen,true);
  Theorem right=boolean_selected(c,a,b,logic_extract(no,unary(boolean.Not,c)),tag,false);
  Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(c)));
  Theorem inner_valid=logic_or_cases(cases,left,right);
  Theorem t=proof_diagonal_congruence(real,def);
  t=proof_trans(t,predicate_selection(real,g,branches.x,branches.y));
  t=proof_trans(t,ite_rewrite(proof_refl(g),predicate_selection(real,c,choices.x,choices.y),proof_symm(truth_match(zero,unary(real,branches.y)))));
  t=proof_trans(t,ite_boolean_implies(g,ite(c,a,b)));
  t=proof_trans(t,proof_congruence(boolean.Impl,proof_symm(logic_proposition(g)),proof_refl(ite(c,a,b))));
  Theorem result=proof_trans(proof_equation(inner_valid),proof_symm(t));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem exact_under(Symbol guard,Theorem equation) {
  return logic_from_truth(guard,proof_equation(eq_introduce(equation)));
}
static Theorem selected_under(Symbol c,Symbol a,Symbol b,Theorem condition,bool yes) {
  Theorem law=selection(yes?c:unary(boolean.Not,c),yes?a:b,yes?b:a);
  if(!yes)law=logic_rewrite(law,proof_congruence(equality_axioms.Eq,ite_swap(c,b,a),proof_refl(b)));
  return bool_implication_transitive(matched(condition,get_thm(law)->x),law);
}
static Theorem unary_equality(Symbol op,Theorem equal) {
  return fol_object_congruence(equal,unary(op,context.Bvar0));
}
static Theorem tag_not_rational(Symbol d) {
  Symbol q=require_rational_set(state),tag=term(require_kuratowski_pair(state),q,d);
  Theorem outside=real_fact("set-tag-outside",q,d);
  Theorem membership=proof_equation(proof_template_instantiate(number_set_rational_membership(state),tag,tag));
  return proof_trans(truth_match(outside,unary(boolean.Not,get_thm(membership)->out)),proof_diagonal_congruence(boolean.Not,membership));
}
static Theorem encode_decode(void) {
  Symbol enc=require_real_encode(state),decode=require_real_cut(state),real=require_real(state),rat=require_rational(state);
  Symbol to=require_to_real(state),valid=require_dedekind_cut(state),israt=require_cut_rational(state),cut=require_rational_cut(state);
  fol_prove_constant(require_rational_set(state));Symbol ops[]={enc,decode,real,rat,to,valid,israt,cut};
  for(unsigned i=0;i<8;++i){fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);}
  const char *deps[]={"real-normalize-valid","real-encode-rational","set-tag-outside"};
  for(unsigned i=0;i<3;++i)require_real_theorem(state,real_challenge(deps[i]));
  require_rational_theorem(state,rational_challenge("to-rat-identity"));
  FolFold folds[7];Symbol folded[]={enc,decode,real,rat,valid,israt,cut};
  for(unsigned i=0;i<7;++i)fol_fold_begin(folds+i,folded[i]);
  Symbol r=unary(to,X);Theorem realdef=opened(real,r,r);
  Theorem known=proof_trans(real_fact("real-normalize-valid",X,X),realdef);
  ThmBody cases=real_application(get_thm(known)->f,boolean.Or);
  Theorem d=opened(decode,X,X);ThmBody choice=real_application(get_thm(d)->f,conditional.Ite),values=real_application(choice.y,boolean.Pair);
  Symbol guards[]={and(boolean.True,cases.x),and(boolean.True,cases.y)};Theorem results[2];
  for(unsigned side=0;side<2;++side) {
    Symbol g=guards[side];Theorem condition;
    if(!side)condition=matched(logic_extract(g,cases.x),choice.x);
    else {
      ThmBody tag=real_application(cases.y,boolean.And);
      Theorem same=logic_extract(g,tag.x);
      Theorem predicate=unary_equality(rat,same);
      Theorem denied=logic_eq_argument(boolean.Not,predicate,Y,false);
      Theorem outside=logic_from_truth(g,tag_not_rational(values.y));
      condition=logic_eq_rewrite(outside,logic_eq_symmetry(denied));
      condition=matched(condition,unary(boolean.Not,choice.x));
    }
    Theorem selected=selected_under(choice.x,values.x,values.y,condition,!side);
    selected=logic_eq_transitive(exact_under(g,d),selected);
    Theorem t=unary_equality(enc,selected);
    if(!side) {
      t=logic_eq_transitive(t,exact_under(g,real_exact("real-encode-rational",r,r)));
      t=logic_eq_transitive(t,rat_use("to-rat-identity",r,r,logic_extract(g,cases.x)));
    } else {
      Symbol payload=values.y;Theorem def=opened(enc,payload,payload);
      ThmBody outer=real_application(get_thm(def)->f,conditional.Ite),branches=real_application(outer.y,boolean.Pair);
      ThmBody inner=real_application(branches.x,conditional.Ite),items=real_application(inner.y,boolean.Pair);
      ThmBody tag=real_application(cases.y,boolean.And),properties=real_application(tag.y,boolean.And);
      Theorem v=matched(logic_extract(g,properties.x),outer.x);
      Theorem n=matched(logic_extract(g,properties.y),unary(boolean.Not,inner.x));
      t=logic_eq_transitive(t,exact_under(g,def));
      t=logic_eq_transitive(t,selected_under(outer.x,branches.x,branches.y,v,true));
      t=logic_eq_transitive(t,selected_under(inner.x,items.x,items.y,n,false));
      t=logic_eq_transitive(t,logic_eq_symmetry(logic_extract(g,tag.x)));
    }
    results[side]=t;
  }
  Theorem result=logic_close(logic_or_cases(logic_from_truth(boolean.True,known),results[0],results[1]));
  for(int i=6;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem equal_chain(Theorem first,Theorem second) {
  ThmBody a=real_application(get_thm(first)->y,equality_axioms.Eq),b=real_application(get_thm(second)->y,equality_axioms.Eq);
  if(a.y!=b.x)first=logic_eq_transitive(first,exact_under(get_thm(first)->x,fol_equal(a.y,b.x)));
  return logic_eq_transitive(first,second);
}
static Theorem real_binary_equality(Symbol op,Theorem first,Theorem second) {
  ThmBody a=real_application(get_thm(first)->y,equality_axioms.Eq),b=real_application(get_thm(second)->y,equality_axioms.Eq);
  Theorem left=fol_object_congruence(first,term(op,context.Bvar0,ctx_lift(b.x)));
  Theorem right=fol_object_congruence(second,term(op,ctx_lift(a.y),context.Bvar0));
  return equal_chain(left,right);
}
static Theorem real_use(const char *name,Symbol x,Symbol y,Theorem premise) {
  Theorem truth=real_fact(name,x,y);ThmBody d=real_application(get_thm(truth)->f,boolean.Impl);
  Theorem rule=proof_as_application(truth,boolean.Impl,d.x,d.y);
  return bool_implication_transitive(matched(premise,d.x),rule);
}
/* The decoder's only use of normalization is at its input. Keep its three
 * named branches intact when transporting an equality of normalized inputs. */
static Theorem decoded_body_equality(Theorem equal) {
  Theorem c=unary_equality(require_rational(state),equal);
  Theorem a=unary_equality(require_rational_cut(state),equal);
  Theorem b=unary_equality(require_kuratowski_unpair(state),equal);
  b=unary_equality(boolean.P1,b);
  return logic_eq_congruence(conditional.Ite,c,logic_eq_congruence(boolean.Pair,a,b));
}
static Theorem decoded_real_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol real=require_real(state),g=unary(real,x);
  Theorem normalized=real_use("real-normalize",x,x,logic_assume(g));
  Theorem result=equal_chain(exact_under(g,opened(require_real_cut(state),x,x)),decoded_body_equality(normalized));
  Symbol body=ite(unary(require_rational(state),x),unary(require_rational_cut(state),x),
    unary(boolean.P1,unary(require_kuratowski_unpair(state),x)));
  return matched(result,eq_value(unary(require_real_cut(state),x),body));
}
static Theorem decoded_real(Symbol x,Theorem typed) {
  /* Projected formal input keeps named unary applications explicit, avoiding
   * identity-argument definition aliases during later instantiation. */
  const ProofRecipe recipe={.name="real decoder on typed input.v2",.arity=3,.derive=decoded_real_schema};
  Theorem law=proof_recipe_apply(&recipe,x,Y,Y);
  return bool_implication_transitive(matched(typed,get_thm(law)->x),law);
}
static Theorem decode_encode(void) {
  Symbol enc=require_real_encode(state),decode=require_real_cut(state),real=require_real(state),rat=require_rational(state);
  Symbol valid=require_dedekind_cut(state),israt=require_cut_rational(state),cut=require_rational_cut(state);
  Symbol q=require_rational_set(state),unpair=require_kuratowski_unpair(state);
  fol_prove_constant(q);Symbol ops[]={enc,decode,real,rat,valid,israt,cut,unpair,require_to_real(state)};
  for(unsigned i=0;i<9;++i){fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);}
  const char *deps[]={"real-encode-valid","real-normalize","set-tag-outside"};
  for(unsigned i=0;i<3;++i)require_real_theorem(state,real_challenge(deps[i]));
  require_rational_theorem(state,rational_challenge("kuratowski-unpair"));
  FolFold folds[8];Symbol folded[]={enc,decode,real,rat,valid,israt,cut,unpair};
  for(unsigned i=0;i<8;++i)fol_fold_begin(folds+i,folded[i]);
  Symbol e=unary(enc,X);Theorem normal=decoded_real(e,logic_from_truth(boolean.True,real_fact("real-encode-valid",X,X)));
  Theorem def=opened(enc,X,X);ThmBody outer=real_application(get_thm(def)->f,conditional.Ite),branches=real_application(outer.y,boolean.Pair);
  ThmBody inner=real_application(branches.x,conditional.Ite),items=real_application(inner.y,boolean.Pair);
  Symbol g=outer.x,c=inner.x,guards[]={and(g,c),and(g,unary(boolean.Not,c))};Theorem results[2];
  for(unsigned side=0;side<2;++side) {
    Symbol h=guards[side],value=side?items.y:items.x;
    Theorem selected=selected_under(g,branches.x,branches.y,logic_extract(h,g),true);
    selected=equal_chain(exact_under(h,def),selected);
    selected=equal_chain(selected,selected_under(c,items.x,items.y,logic_extract(h,side?unary(boolean.Not,c):c),!side));
    Theorem t=equal_chain(logic_from_truth(h,logic_close(normal)),decoded_body_equality(selected));
    Theorem condition,finish;
    if(!side) {
      Theorem ex=logic_rewrite(logic_extract(h,c),opened(israt,X,X));
      Symbol w=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex);
      Theorem member=logic_and_left(witness);
      Theorem membership=proof_equation(proof_template_instantiate(number_set_rational_membership(state),w,w));
      condition=logic_rewrite(matched(member,get_thm(membership)->out),membership);
      condition=matched(condition,unary(rat,value));
      finish=matched(logic_and_right(witness),eq_value(unary(cut,value),X));
    } else {
      condition=logic_from_truth(h,tag_not_rational(X));
      Theorem payload=proof_diagonal_congruence(boolean.P1,rational_equation(state,"kuratowski-unpair",q,X));
      finish=exact_under(h,payload);
    }
    Symbol payload=unary(boolean.P1,unary(unpair,value));
    t=equal_chain(t,selected_under(unary(rat,value),unary(cut,value),payload,condition,!side));
    results[side]=equal_chain(t,finish);
  }
  Theorem result=logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(c))),results[0],results[1]);
  for(int i=7;i>=0;--i)fol_fold_end(folds+i);
  return proof_equation(result);
}
static Theorem decoded_body_exact(Theorem equal) {
  Theorem c=proof_diagonal_congruence(require_rational(state),equal);
  Theorem a=proof_diagonal_congruence(require_rational_cut(state),equal);
  Theorem b=proof_diagonal_congruence(require_kuratowski_unpair(state),equal);
  b=proof_diagonal_congruence(boolean.P1,b);
  return ite_rewrite(c,a,b);
}
static Theorem decode_normalized(Symbol x) {
  Symbol to=require_to_real(state),decode=require_real_cut(state),n=unary(to,x);
  Theorem t=opened(decode,n,n),middle=decoded_body_exact(real_exact("real-normalize-idempotent",x,x));
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(middle)->out));t=proof_trans(t,middle);
  Theorem right=opened(decode,x,x);
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(right)->f));
  return proof_trans(t,proof_symm(right));
}
static Theorem decode_injective(void) {
  Symbol decode=require_real_cut(state),enc=require_real_encode(state),to=require_to_real(state);
  Symbol ops[]={decode,enc,to,require_rational_cut(state),require_rational(state),require_kuratowski_unpair(state)};
  for(unsigned i=0;i<6;++i){fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);}
  require_real_theorem(state,real_challenge("real-encode-cut"));
  require_real_theorem(state,real_challenge("real-normalize-idempotent"));
  FolFold fold;fol_fold_begin(&fold,enc);
  Symbol a=unary(decode,X),b=unary(decode,Y),nx=unary(to,X),ny=unary(to,Y);
  Symbol equal=eq_value(a,b),normalized=eq_value(nx,ny);
  Theorem forward=unary_equality(enc,logic_assume(equal));
  forward=logic_rewrite(forward,proof_congruence(equality_axioms.Eq,real_exact("real-encode-cut",X,X),real_exact("real-encode-cut",Y,Y)));
  fol_fold_end(&fold);fol_fold_begin(&fold,decode);
  Theorem backward=unary_equality(decode,logic_assume(normalized));
  backward=logic_rewrite(backward,proof_congruence(equality_axioms.Eq,decode_normalized(X),decode_normalized(Y)));
  fol_fold_end(&fold);return eq_introduce(bool_implies_antisymm(forward,backward));
}
static Theorem carrier_membership(void) {
  Symbol carrier=require_real_set(state),cuts=require_dedekind_cuts(state),enc=require_real_encode(state);
  Symbol real=require_real(state),decode=require_real_cut(state),valid=require_dedekind_cut(state);
  fol_prove_constant(require_rational_set(state));fol_prove_constant(cuts);fol_prove_constant(carrier);
  Symbol ops[]={enc,real,decode,valid,require_to_real(state)};
  for(unsigned i=0;i<5;++i){fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);}
  const char *deps[]={"real-encode-valid","real-cut-valid","real-encode-cut","real-normalize","dedekind-cuts-membership"};
  for(unsigned i=0;i<5;++i)require_real_theorem(state,real_challenge(deps[i]));
  FolFold folds[4];Symbol folded[]={enc,real,decode,valid};
  for(unsigned i=0;i<4;++i)fol_fold_begin(folds+i,folded[i]);
  Symbol body=unary(enc,context.Bvar0);
  Theorem membership=proof_congruence(sets.In,proof_refl(X),opened(carrier,X,Y));
  membership=proof_trans(membership,set_image_membership(X,cuts,body));
  Symbol g=set_in(X,carrier),r=unary(real,X),ex=get_thm(membership)->f;
  Theorem witness=fol_exists_eliminate(logic_rewrite(logic_assume(g),membership));
  Symbol w=fol_witness(ex,true);Theorem equality=logic_and_right(witness);
  Theorem typed=logic_from_truth(g,real_fact("real-encode-valid",w,w));
  Theorem congruence=unary_equality(real,logic_eq_symmetry(equality));
  Theorem forward=logic_eq_rewrite(matched(typed,unary(real,unary(enc,w))),congruence);
  forward=matched(forward,r);
  Symbol value=unary(decode,X);
  Theorem validcut=logic_from_truth(r,real_fact("real-cut-valid",X,X));
  Theorem member=logic_rewrite_reverse(validcut,real_exact("dedekind-cuts-membership",value,value));
  Theorem endpoint=exact_under(r,real_exact("real-encode-cut",X,X));
  endpoint=equal_chain(endpoint,real_use("real-normalize",X,X,logic_assume(r)));
  endpoint=logic_eq_symmetry(endpoint);
  Theorem backward=fol_exists_intro(ex,value,bool_implications_conjoin(member,endpoint));
  backward=logic_rewrite_reverse(backward,membership);
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return eq_introduce(bool_implies_antisymm(forward,backward));
}
static Theorem order_antisymmetric(void) {
  Symbol le=require_real_le(state),cut=require_real_cut(state);
  fol_prove_unary(cut);proof_recipes_add_constructor(cut);
  require_real_theorem(state,real_challenge("real-cut-injective"));
  Theorem t=proof_congruence(boolean.And,comparison_cuts(le,X,Y),comparison_cuts(le,Y,X));
  Theorem extensionality=set_extensionality(unary(cut,X),unary(cut,Y));
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(extensionality)->out));
  t=proof_trans(t,extensionality);
  Theorem injective=real_exact("real-cut-injective",X,Y);
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(injective)->out));
  t=proof_trans(t,injective);
  return eq_introduce(t);
}
static Theorem cut_property(Theorem typed,unsigned index) {
  Symbol valid=require_dedekind_cut(state);ThmBody input=real_application(get_thm(typed)->y,valid);
  Theorem result=logic_rewrite(typed,opened(valid,input.x,input.x));
  for(unsigned i=0;i<index;++i)result=logic_and_right(result);
  return index==4?result:logic_and_left(result);
}
static Theorem cut_member_rational_schema(Symbol d,Symbol x,Symbol unused) {
  (void)unused;Symbol valid=require_dedekind_cut(state),q=require_rational_set(state);
  Symbol g=and(unary(valid,d),set_in(x,d));
  Theorem subset=cut_property(logic_extract(g,unary(valid,d)),0);
  Theorem rule=set_subset_eliminate(x,d,q);
  Theorem member=logic_apply(bool_implication_transitive(subset,rule),logic_extract(g,set_in(x,d)));
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),x,x));
  return logic_rewrite(matched(member,get_thm(carrier)->out),carrier);
}
static Theorem cut_member_rational(Symbol d,Symbol x,Theorem typed,Theorem member) {
  const ProofRecipe recipe={.name="real cut member rational.v1",.arity=2,.derive=cut_member_rational_schema};
  Theorem rule=proof_recipe_apply(&recipe,d,x,Y);
  return bool_implication_transitive(matched(bool_implications_conjoin(typed,member),get_thm(rule)->x),rule);
}
static Theorem cut_lower_schema(Symbol d,Symbol a,Symbol b) {
  Symbol valid=require_dedekind_cut(state),rat=require_rational(state),less=require_rational_less(state);
  Symbol g=and(and(unary(valid,d),set_in(a,d)),and(unary(rat,b),term(less,b,a)));
  Theorem all=cut_property(logic_extract(g,unary(valid,d)),3);
  Theorem at=fol_all_eliminate(all,term(boolean.Pair,a,b));
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),b,b));
  Theorem inq=logic_rewrite_reverse(matched(logic_extract(g,unary(rat,b)),get_thm(carrier)->f),carrier);
  Theorem premise=bool_implications_conjoin(logic_extract(g,set_in(a,d)),bool_implications_conjoin(inq,logic_extract(g,term(less,b,a))));
  ThmBody implication=real_application(get_thm(at)->y,boolean.Impl);
  return logic_apply(at,matched(premise,implication.x));
}
static Theorem cut_lower(Symbol d,Symbol a,Symbol b,Theorem typed,Theorem member,Theorem rational,Theorem comparison) {
  const ProofRecipe recipe={.name="real cut downward closure.v1",.arity=3,.derive=cut_lower_schema};
  Theorem rule=proof_recipe_apply(&recipe,d,a,b);
  Theorem premise=bool_implications_conjoin(bool_implications_conjoin(typed,member),bool_implications_conjoin(rational,comparison));
  return bool_implication_transitive(matched(premise,get_thm(rule)->x),rule);
}
static Theorem failed_subset(Theorem failed,Symbol a,Symbol b) {
  Theorem t=set_subset_counterexample(a,b);Symbol w=set_subset_witness(a,b),p=set_in(w,a),q=set_in(w,b);
  failed=logic_rewrite(failed,proof_diagonal_congruence(boolean.Not,t));
  t=proof_diagonal_congruence(boolean.Not,proof_expand(boolean.Impl,p,q));
  t=proof_trans(t,bool_not_or(unary(boolean.Not,p),q));
  t=proof_trans(t,proof_congruence(boolean.And,proof_equation_symm(proof_instantiate(boolean.involution,p,Y)),proof_refl(unary(boolean.Not,q))));
  return logic_rewrite(failed,t);
}
static Theorem cut_linear(void) {
  Symbol valid=require_dedekind_cut(state),rat=require_rational(state),less=require_rational_less(state),le=require_rational_le(state);
  Symbol q=require_rational_set(state);fol_prove_constant(q);fol_prove_unary(valid);fol_prove_unary(rat);
  Symbol ops[]={valid,rat,less,le,require_to_rat(state)};
  for(unsigned i=0;i<5;++i)proof_recipes_add_constructor(ops[i]);
  require_rational_theorem(state,rational_challenge("rat-eq-order"));
  require_rational_theorem(state,rational_challenge("to-rat-identity"));
  number_set_rational_membership(state);
  FolFold folds[3];fol_fold_begin(folds,valid);fol_fold_begin(folds+1,rat);fol_fold_begin(folds+2,less);
  Symbol guard=and(unary(valid,X),unary(valid,Y)),xy=set_subset(X,Y),yx=set_subset(Y,X);
  Symbol goal=term(boolean.Or,xy,yx),g=and(guard,unary(boolean.Not,goal));
  Theorem failures=logic_rewrite(logic_extract(g,unary(boolean.Not,goal)),bool_not_or(xy,yx));
  Theorem first=failed_subset(logic_and_left(failures),X,Y),second=failed_subset(logic_and_right(failures),Y,X);
  Symbol a=set_subset_witness(X,Y),b=set_subset_witness(Y,X),sets2[]={Y,X},larger[]={b,a},smaller[]={a,b};
  Theorem members[]={logic_and_left(first),logic_and_left(second)},outside[]={logic_and_right(first),logic_and_right(second)};
  Theorem types[]={logic_extract(g,unary(valid,X)),logic_extract(g,unary(valid,Y))};
  Theorem rational[]={cut_member_rational(X,a,types[0],members[0]),cut_member_rational(Y,b,types[1],members[1])};
  Theorem comparisons[2];
  for(unsigned i=0;i<2;++i) {
    Symbol compare=term(le,larger[i],smaller[i]),h=and(g,unary(boolean.Not,compare));
    Theorem strict=logic_rewrite_reverse(logic_extract(h,unary(boolean.Not,compare)),opened(less,smaller[i],larger[i]));
    Theorem down=cut_lower(sets2[i],larger[i],smaller[i],logic_weaken(h,types[1-i]),
      logic_weaken(h,members[1-i]),logic_weaken(h,rational[i]),strict);
    comparisons[i]=classical(g,compare,down,logic_weaken(h,outside[i]));
  }
  Theorem eq=logic_rewrite_reverse(bool_implications_conjoin(comparisons[1],comparisons[0]),rational_equation(state,"rat-eq-order",a,b));
  eq=equal_chain(logic_eq_symmetry(rat_use("to-rat-identity",a,a,rational[0])),eq);
  eq=equal_chain(eq,rat_use("to-rat-identity",b,b,rational[1]));
  Theorem transferred=logic_eq_rewrite(members[0],logic_eq_argument(sets.In,eq,X,false));
  Theorem result=classical(guard,goal,transferred,outside[1]);
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  return proof_equation(result);
}
static Theorem order_cut(void) {return eq_introduce(real_order_cuts(X,Y));}
static Theorem order_linear(void) {
  Symbol cut=require_real_cut(state),le=require_real_le(state),valid=require_dedekind_cut(state);
  fol_prove_unary(cut);fol_prove_unary(valid);proof_recipes_add_constructor(cut);proof_recipes_add_constructor(valid);
  require_real_theorem(state,real_challenge("dedekind-cut-linear"));
  require_real_theorem(state,real_challenge("real-cut-valid"));
  Theorem typed=bool_implications_conjoin(logic_from_truth(boolean.True,real_fact("real-cut-valid",X,X)),
    logic_from_truth(boolean.True,real_fact("real-cut-valid",Y,Y)));
  Theorem result=logic_close(real_use("dedekind-cut-linear",unary(cut,X),unary(cut,Y),typed));
  Theorem def=proof_congruence(boolean.Or,comparison_cuts(le,X,Y),comparison_cuts(le,Y,X));
  result=truth_match(result,get_thm(def)->f);return proof_trans(result,proof_symm(def));
}
static Theorem real_negation_involution(Symbol a);
static Theorem real_neg_normalized(Symbol a);
static Theorem lattice_normalized_second(Symbol op,Symbol a,Symbol b);
static Theorem minimum_selected(Symbol a,Symbol b,Theorem order);
static Theorem maximum_normalized(Symbol a,Symbol b);
static Theorem lattice_absorption(bool join);

static Theorem min_comm(void);
static Theorem max_comm(void){
  Symbol max=require_real_max(state),sup=require_real_sup(state),to=require_to_real(state);
  Theorem t=opened(max,X,Y);
  t=real_chain(t,proof_diagonal_congruence(sup,set_upair_commutative(unary(to,X),unary(to,Y))));
  return eq_introduce(real_chain(t,proof_symm(opened(max,Y,X))));
}

static Theorem min_idempotent(void);
static Theorem max_idempotent(void){
  Symbol cut=require_real_cut(state),enc=require_real_encode(state);
  Theorem t=maximum_cut_encoding(X,X);
  t=real_chain(t,proof_diagonal_congruence(enc,set_lattice_idempotent(true,unary(cut,X))));
  return eq_introduce(real_chain(t,real_exact("real-encode-cut",X,X)));
}
/* Public operations totalize by encoding (or composing already total real
 * operations). Their type closure is independent of raw-cut arithmetic. */
static Theorem closure_from(Symbol op,Symbol outer,const char *law,bool unary_op) {
  Symbol real=require_real(state);fol_prove_unary(real);proof_recipes_add_constructor(real);
  if(unary_op)fol_prove_unary(op);
  proof_recipes_add_constructor(outer);
  require_real_theorem(state,real_challenge(law));
  Theorem def=opened(op,X,unary_op?X:Y);ThmBody value=real_application(get_thm(def)->f,outer);
  Theorem typed=real_fact(law,value.x,value.y);
  Theorem fold=proof_diagonal_congruence(real,proof_symm(def));
  typed=truth_match(typed,get_thm(fold)->out);return proof_trans(typed,fold);
}
static Theorem min_valid(void){return closure_from(require_real_min(state),require_real_neg(state),"real-neg-valid",false);}
static Theorem max_valid(void){return closure_from(require_real_max(state),require_real_sup(state),"real-sup-valid",false);}
static Theorem add_valid(void){return closure_from(require_real_add(state),require_real_sup_over(state),"real-sup-over-valid",false);}
static Theorem neg_valid(void){return closure_from(require_real_neg(state),require_real_sup(state),"real-sup-valid",true);}
static Theorem sub_valid(void){return closure_from(require_real_sub(state),require_real_add(state),"real-add-valid",false);}
static Theorem mul_valid(void){return closure_from(require_real_mul(state),require_real_sub(state),"real-sub-valid",false);}
static Theorem div_valid(void){return closure_from(require_real_div(state),require_real_mul(state),"real-mul-valid",false);}
static Theorem pos_valid(void){return closure_from(require_real_pos(state),require_real_max(state),"real-max-valid",true);}
static Theorem real_ite_closed(Symbol c,Symbol a,Symbol b,Theorem first,Theorem second) {
  Symbol real=require_real(state);FolFold fold;fol_fold_begin(&fold,real);
  Theorem t=predicate_selection(real,c,a,b);
  first=truth_match(first,unary(real,a));second=truth_match(second,unary(real,b));
  t=proof_trans(t,ite_rewrite(proof_refl(c),proof_symm(first),proof_symm(second)));
  t=proof_trans(t,ite_diagonal(c,boolean.True));fol_fold_end(&fold);return proof_symm(t);
}
static Theorem inverse_valid(void) {
  Symbol inv=require_real_inv(state),enc=require_real_encode(state),neg=require_real_neg(state),real=require_real(state);
  fol_prove_unary(inv);fol_prove_unary(enc);fol_prove_unary(neg);fol_prove_unary(real);
  proof_recipes_add_constructor(enc);proof_recipes_add_constructor(neg);
  require_real_theorem(state,real_challenge("real-encode-valid"));require_real_theorem(state,real_challenge("real-neg-valid"));
  Theorem zero=real_zero(),def=inverse_definition(X);
  ThmBody outer=real_application(get_thm(def)->f,conditional.Ite),items=real_application(outer.y,boolean.Pair);
  ThmBody inner=real_application(items.y,conditional.Ite),branches=real_application(inner.y,boolean.Pair);
  ThmBody a=real_application(branches.x,enc),b=real_application(branches.y,neg);
  Theorem nested=real_ite_closed(inner.x,branches.x,branches.y,real_fact("real-encode-valid",a.x,a.x),real_fact("real-neg-valid",b.x,b.x));
  Theorem result=real_ite_closed(outer.x,items.x,items.y,zero,nested);
  return proof_trans(result,proof_diagonal_congruence(real,proof_symm(def)));
}
static Theorem supremum_valid(void) {
  return closure_from(require_real_sup(state),require_real_encode(state),"real-encode-valid",true);
}
static Theorem cut_lattice_valid(bool join) {
  Symbol valid=require_dedekind_cut(state),op=join?sets.Union2:require_intersection(state);
  fol_prove_unary(valid);proof_recipes_add_constructor(valid);proof_recipes_add_constructor(op);
  require_real_theorem(state,real_challenge("dedekind-cut-linear"));
  FolFold fold;fol_fold_begin(&fold,valid);
  Symbol g=and(unary(valid,X),unary(valid,Y));Theorem typed=logic_assume(g);
  Theorem comparisons=real_use("dedekind-cut-linear",X,Y,typed),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol a=i?Y:X,b=i?X:Y,subset=set_subset(a,b),h=and(g,subset);
    Theorem law=set_lattice_selected(join,a,b);
    Theorem selected=bool_implication_transitive(logic_extract(h,subset),law);
    if(i)selected=equal_chain(exact_under(h,set_lattice_commutative(join,X,Y)),selected);
    Theorem predicate=unary_equality(valid,selected);
    Theorem known=logic_extract(h,unary(valid,join?b:a));
    branches[i]=logic_eq_rewrite(known,logic_eq_symmetry(predicate));
  }
  Theorem result=logic_or_cases(comparisons,branches[0],branches[1]);
  fol_fold_end(&fold);return proof_equation(result);
}
static Theorem cut_intersection_valid(void){return cut_lattice_valid(false);}
static Theorem cut_union_valid(void){return cut_lattice_valid(true);}
static Theorem min_associative(void);
static Theorem max_associative(void);
static Theorem min_absorption(void){return lattice_absorption(false);}
static Theorem max_absorption(void){return lattice_absorption(true);}
static Theorem order_minimum(void);
#include "cut-arithmetic.inc"
#include "cut-directed.inc"
#include "cut-negation.inc"
#include "order-compatibility.inc"
#include "density.inc"
#include "supremum.inc"
#include "supremum-arithmetic.inc"
#include "supremum-unary.inc"
#include "multiplication.inc"
#include "supremum-product.inc"
#include "reciprocal.inc"
#include "reciprocal-involution.inc"
#include "product-rational.inc"
#include "positive-part.inc"
#include "product-unit.inc"
#include "archimedean.inc"
#include "naturals.inc"
#include "cut-boundary.inc"
#include "lower-approximation.inc"
#include "rational-addition.inc"
#include "additive-inverse.inc"
#include "order.inc"
#include "additive-group.inc"
#include "positive-product.inc"
#include "product-associativity.inc"
#include "product-order.inc"
#include "product-signs.inc"
#include "signed-associativity.inc"
#include "reciprocal-real.inc"
#include "cut-distributivity.inc"
#include "cut-distributivity-zero.inc"
#include "positive-distributivity.inc"
#include "distributivity.inc"
#include "inverse-product.inc"
#include "multiplicative-inverse.inc"
#include "carrier-universe.inc"
#include "supremum-lattice.inc"

static Theorem (*derivation(const char *name))(void) {
  if(!strcmp(name,"cut-positive-mul-valid"))return positive_cut_valid;
  if(!strcmp(name,"cut-positive-inv-valid"))return inverse_cut_valid;
  if(!strcmp(name,"real-inverse-zero"))return inverse_zero;
  if(!strcmp(name,"real-inv-rational"))return inverse_rational;
  if(!strcmp(name,"real-mul-comm"))return multiplication_commutative;
  if(!strcmp(name,"real-mul-zero"))return multiplication_zero;
  if(!strcmp(name,"real-mul-rational"))return multiplication_rational;
  if(!strcmp(name,"real-div-rational"))return division_rational;
  if(!strcmp(name,"real-positive-decomposition"))return positive_decomposition;
  if(!strcmp(name,"real-inverse-involution"))return inverse_involution;
  if(!strcmp(name,"real-inverse-positive"))return inverse_positive;
  if(!strcmp(name,"cut-positive-inv-positive"))return inverse_cut_positive;
  if(!strcmp(name,"cut-positive-inv-involution"))return inverse_cut_involution;
  if(!strcmp(name,"real-mul-assoc"))return multiplication_associative;
  if(!strcmp(name,"real-mul-neg"))return multiplication_negation;
  if(!strcmp(name,"real-neg-add"))return negation_addition;
  if(!strcmp(name,"real-min-mul-nonnegative"))return minimum_nonnegative_multiply;
  if(!strcmp(name,"real-positive-mul-assoc"))return positive_product_associativity;
  if(!strcmp(name,"real-distributive"))return multiplication_distributive;
  if(!strcmp(name,"real-positive-distributive"))return positive_real_distributivity;
  if(!strcmp(name,"cut-nonnegative-distributive"))return nonnegative_cut_distributivity;
  if(!strcmp(name,"real-mul-inverse"))return multiplication_inverse;
  if(!strcmp(name,"cut-positive-mul-inverse"))return inverse_product_identity;
  if(!strcmp(name,"cut-inverse-product-upper"))return inverse_product_upper;
  if(!strcmp(name,"cut-positive-distributive"))return positive_cut_distributivity;
  if(!strcmp(name,"cut-max-member"))return cut_maximum_members;
  if(!strcmp(name,"cut-add-member"))return cut_sum_members;
  if(!strcmp(name,"cut-positive-mul-member"))return positive_product_members;
  if(!strcmp(name,"real-add-inverse"))return addition_inverse;
  if(!strcmp(name,"cut-step-boundary"))return cut_step_boundary;
  if(!strcmp(name,"real-archimedean"))return archimedean;
  if(!strcmp(name,"real-less-rational"))return natural_less_rational;
  if(!strcmp(name,"real-natural"))return natural_real;
  if(!strcmp(name,"real-natural-successor"))return natural_real_successor;
  if(!strcmp(name,"real-natural-less"))return natural_real_less;
  if(!strcmp(name,"real-mul-one"))return multiplication_one;
  if(!strcmp(name,"real-sup-rational-approximation"))return rational_approximation;
  if(!strcmp(name,"real-sup-upper-characterization"))return supremum_upper_characterization;
  if(!strcmp(name,"real-sup-monotone"))return supremum_monotone;
  if(!strcmp(name,"real-sup-over-image"))return supremum_over_image;
  if(!strcmp(name,"real-sup-pair"))return supremum_pair;
  if(!strcmp(name,"real-sup-maximum"))return supremum_maximum;
  if(!strcmp(name,"real-sup-singleton"))return supremum_singleton;
  if(!strcmp(name,"real-sup-approximation"))return supremum_approximation;
  if(!strcmp(name,"real-sup-least"))return supremum_least;
  if(!strcmp(name,"real-sup-upper"))return supremum_upper;
  if(!strcmp(name,"real-rational-density"))return rational_density;
  if(!strcmp(name,"real-min-translate"))return minimum_translate;
  if(!strcmp(name,"real-pos-rational"))return positive_part_rational;
  if(!strcmp(name,"real-min-rational"))return minimum_rational;
  if(!strcmp(name,"real-max-rational"))return maximum_rational;
  if(!strcmp(name,"real-max-dual"))return maximum_dual;
  if(!strcmp(name,"cut-neg-valid"))return cut_neg_valid;
  if(!strcmp(name,"real-sub-rational"))return subtraction_rational;
  if(!strcmp(name,"real-neg-rational"))return negation_rational;
  if(!strcmp(name,"real-cut-neg-rational"))return neg_rational;
  if(!strcmp(name,"real-add-assoc"))return addition_associative;
  if(!strcmp(name,"real-add-zero"))return addition_zero;
  if(!strcmp(name,"real-add-rational"))return addition_rational;
  if(!strcmp(name,"real-cut-add-rational"))return sum_rational;
  if(!strcmp(name,"cut-add-valid"))return sum_valid;
  if(!strcmp(name,"real-add-comm"))return real_add_commutative;
  if(!strcmp(name,"real-le-min"))return order_minimum;
  if(!strcmp(name,"real-min-assoc"))return min_associative;
  if(!strcmp(name,"real-max-assoc"))return max_associative;
  if(!strcmp(name,"real-min-absorption"))return min_absorption;
  if(!strcmp(name,"real-max-absorption"))return max_absorption;
  if(!strcmp(name,"cut-intersection-valid"))return cut_intersection_valid;
  if(!strcmp(name,"cut-union-valid"))return cut_union_valid;
  if(!strcmp(name,"real-min-valid"))return min_valid;
  if(!strcmp(name,"real-max-valid"))return max_valid;
  if(!strcmp(name,"real-add-valid"))return add_valid;
  if(!strcmp(name,"real-neg-valid"))return neg_valid;
  if(!strcmp(name,"real-sub-valid"))return sub_valid;
  if(!strcmp(name,"real-mul-valid"))return mul_valid;
  if(!strcmp(name,"real-div-valid"))return div_valid;
  if(!strcmp(name,"real-pos-valid"))return pos_valid;
  if(!strcmp(name,"real-inv-valid"))return inverse_valid;
  if(!strcmp(name,"real-sup-over-valid"))return supremum_over_valid;
  if(!strcmp(name,"real-add-lower"))return addition_lower_characterization;
  if(!strcmp(name,"real-add-cut"))return addition_definition_fact;
  if(!strcmp(name,"real-sup-valid"))return supremum_valid;
  if(!strcmp(name,"real-min-comm"))return min_comm;
  if(!strcmp(name,"real-max-comm"))return max_comm;
  if(!strcmp(name,"real-min-idempotent"))return min_idempotent;
  if(!strcmp(name,"real-max-idempotent"))return max_idempotent;
  if(!strcmp(name,"dedekind-cut-linear"))return cut_linear;
  if(!strcmp(name,"real-le-cut"))return order_cut;
  if(!strcmp(name,"real-le-linear"))return order_linear;
  if(!strcmp(name,"real-le-antisymmetric"))return order_antisymmetric;
  if(!strcmp(name,"real-set-membership"))return carrier_membership;
  if(!strcmp(name,"real-set-in-universe"))return carrier_in_universe;
  if(!strcmp(name,"real-cut-injective"))return decode_injective;
  if(!strcmp(name,"real-cut-encode"))return decode_encode;
  if(!strcmp(name,"real-encode-cut"))return encode_decode;
  if(!strcmp(name,"real-encode-valid"))return encode_valid;
  if(!strcmp(name,"real-cut-valid"))return decode_valid;
  if(!strcmp(name,"real-encode-rational"))return encode_rational;
  if(!strcmp(name,"rational-cut-valid"))return cut_valid;
  if(!strcmp(name,"rational-cut-membership"))return rational_cut_membership;
  if(!strcmp(name,"rational-cut-order"))return rational_cut_order;
  if(!strcmp(name,"rational-cut-injective"))return rational_cut_injective;
  if(!strcmp(name,"natural-set-membership"))return natural_set;
  if(!strcmp(name,"integer-set-membership"))return integer_set;
  if(!strcmp(name,"rational-set-membership"))return rational_set;
  if(!strcmp(name,"dedekind-cut-context"))return cut_context;
  if(!strcmp(name,"real-context"))return real_context;
  if(!strcmp(name,"real-rational"))return rational_embedding;
  if(!strcmp(name,"real-normalize-valid"))return normalize_valid;
  if(!strcmp(name,"set-tag-outside"))return tag_outside;
  if(!strcmp(name,"real-normalize-idempotent"))return normalize_idempotent;
  if(!strcmp(name,"real-normalize"))return normalize_identity;
  if(!strcmp(name,"dedekind-cuts-membership"))return cut_set_membership;
  if(!strcmp(name,"real-le-transitive"))return order_transitive;
  return NULL;
}
bool real_proof_available(const DefinitionChallenge *c){return c && derivation(c->name)!=NULL;}
typedef struct {DefinitionState *state;const DefinitionChallenge *challenge;Symbol symbol;} Request;
static Theorem build(void *data) {
  Request *r=data;DefinitionState *prior=state;state=r->state;
  static bool prepared;if(!prepared){
    UniverseDomain d=definition_universe_domain(state);
    if(!universes.RawUniv)prover_load_universes(d.kind==UNIVERSE_FINITE?d.decimal:d.kind==UNIVERSE_OMEGA?"w":"V");
    definition_universe_domain_free(&d);axioms_prove_metadata();
    theory_unary(universes.RawUniv,universes.unary);proof_recipes_add_constructor(universes.RawUniv);fol_prove_unary(universes.IsUnivBase);prepared=true;
  }
  proof_profile_enter(r->challenge->name);
  Theorem t=proof_equation(derivation(r->challenge->name)());
  Theorem target=opened(r->symbol,X,Y);
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(target)->f));
  t=proof_trans(t,proof_symm(target));proof_profile_leave();state=prior;return t;
}
Theorem require_real_theorem(DefinitionState *s,const DefinitionChallenge *c) {
  theory_require(real_proof_available(c),"real proof not implemented");
  Request r={s,c,definition_require(s,&c->recipe)};
  char key[160];int n=snprintf(key,sizeof(key),"theorem.real.%s%s",c->name,strrchr(c->recipe.key,'.'));
  theory_require(n>0 && (size_t)n<sizeof(key),"real theorem identifier");
  return lemma_require(key,(ThmBody){boolean.True,r.symbol,X,Y},build,&r);
}

/* Public algebra interface for extensions of the real field. These use the
 * same saved recipes as the real challenges, with no independent proof path. */
Theorem real_truth(DefinitionState *s,const char *name,Symbol a,Symbol b) {
  DefinitionState *prior=state;state=s;Theorem t=real_fact(name,a,b);state=prior;return t;
}
Theorem real_equation(DefinitionState *s,const char *name,Symbol a,Symbol b) {
  DefinitionState *prior=state;state=s;Theorem t=real_exact(name,a,b);state=prior;return t;
}
Theorem real_operation_normalized(DefinitionState *s,Symbol op,Symbol a,Symbol b) {
  DefinitionState *prior=state;state=s;
  const char *name=op==require_real_add(s)?"real-add-valid":op==require_real_neg(s)?"real-neg-valid":op==require_real_sub(s)?"real-sub-valid":op==require_real_mul(s)?"real-mul-valid":op==require_real_inv(s)?"real-inv-valid":op==require_real_div(s)?"real-div-valid":op==require_real_min(s)?"real-min-valid":op==require_real_max(s)?"real-max-valid":op==require_real_pos(s)?"real-pos-valid":NULL;
  theory_require(name!=NULL,"real operation closure");
  bool unary_op=op==require_real_neg(s)||op==require_real_inv(s)||op==require_real_pos(s);
  Symbol value=unary_op?unary(op,a):term(op,a,b);
  Theorem typed=logic_from_truth(boolean.True,real_fact(name,a,b));
  Theorem t=exact_truth(logic_close(real_use("real-normalize",value,value,typed)));
  state=prior;return t;
}
Theorem real_negation_twice(DefinitionState *s,Symbol a) {
  DefinitionState *prior=state;state=s;Theorem t=real_negation_involution(a);state=prior;return t;
}
Theorem real_negative_zero(DefinitionState *s) {
  DefinitionState *prior=state;state=s;Theorem t=real_neg_zero();state=prior;return t;
}
#include "polynomial.inc"

/* Transport normalized inputs without reopening their coordinate callers. */
Theorem real_add_inputs_normalized(DefinitionState *s,Symbol a,Symbol b) {
  DefinitionState *previous=state;state=s;
  Symbol to=require_to_real(s);
  Theorem t=real_add_normalized_first(a,unary(to,b));
  t=real_chain(t,real_exact("real-add-comm",a,unary(to,b)));
  t=real_chain(t,real_add_normalized_first(b,a));
  t=real_chain(t,real_exact("real-add-comm",b,a));state=previous;return t;
}
Theorem real_sub_inputs_normalized(DefinitionState *s,Symbol a,Symbol b) {
  DefinitionState *previous=state;state=s;
  Symbol sub=require_real_sub(s),add=require_real_add(s),neg=require_real_neg(s),to=require_to_real(s);
  Theorem t=opened(sub,unary(to,a),unary(to,b));
  t=real_chain(t,proof_congruence(add,proof_refl(unary(to,a)),real_neg_normalized(b)));
  t=real_chain(t,real_add_normalized_first(a,unary(neg,b)));
  t=real_chain(t,proof_symm(opened(sub,a,b)));state=previous;return t;
}
Theorem real_neg_input_normalized(DefinitionState *s,Symbol a) {
  DefinitionState *previous=state;state=s;
  Theorem t=real_neg_normalized(a);state=previous;return t;
}
Theorem real_mul_inputs_normalized(DefinitionState *s,Symbol a,Symbol b) {
  DefinitionState *previous=state;state=s;
  Theorem t=multiplication_normalized_first(a,unary(require_to_real(s),b));
  t=real_chain(t,multiplication_normalized_second(a,b));state=previous;return t;
}
Theorem real_subtract_zero(DefinitionState *s,Symbol a) {
  DefinitionState *previous=state;state=s;Symbol add=require_real_add(s);
  Theorem t=opened(require_real_sub(s),a,boolean.False);
  t=real_chain(t,proof_congruence(add,proof_refl(a),real_neg_zero()));
  t=real_chain(t,real_exact("real-add-zero",a,a));state=previous;return t;
}
Theorem real_one_normalized(DefinitionState *s) {
  DefinitionState *previous=state;state=s;Symbol one=boolean.True,to=require_to_real(s);
  RationalCalculator *c=rational_calculator_begin(s);
  Theorem normalized=rational_number_normalized(c,(RationalNumber){one,one});
  rational_calculator_end(c);
  Theorem typed=real_chain(real_fact("real-rational",one,one),proof_diagonal_congruence(require_real(s),normalized));
  Theorem t=exact_truth(logic_close(real_use("real-normalize",one,one,logic_from_truth(boolean.True,typed))));
  theory_require(get_thm(t)->out==unary(to,one),"real unit normalization");state=previous;return t;
}

#include "squares.inc"
Theorem real_inverse_input_normalized(DefinitionState *s,Symbol a) {
  DefinitionState *prior=state;state=s;
  Theorem t=inverse_normalized(a);state=prior;return t;
}
/* Ordered-field interfaces shared by metric/topology clients. */
Theorem real_order_negated(DefinitionState *s,Symbol a,Symbol b,Theorem order) {
  DefinitionState *prior=state;state=s;Theorem t=real_negation_order(a,b,order);state=prior;return t;
}
Theorem real_order_add(DefinitionState *s,Symbol a,Symbol b,Symbol c,Theorem order) {
  DefinitionState *prior=state;state=s;Theorem t=real_sum_monotone(a,b,c,order);state=prior;return t;
}
static Theorem max_normalized_first_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol max=require_real_max(state),sup=require_real_sup(state),to=require_to_real(state);
  Theorem t=opened(max,unary(to,a),b);
  t=real_chain(t,proof_diagonal_congruence(sup,proof_congruence(sets.Upair,real_exact("real-normalize-idempotent",a,a),proof_refl(unary(to,b)))));
  return real_chain(t,proof_symm(opened(max,a,b)));
}
Theorem real_max_normalized_first(DefinitionState *s,Symbol a,Symbol b) {
  DefinitionState *prior=state;state=s;
  const ProofRecipe r={.library=true,.name="real maximum ignores normalized first input.v1",.arity=3,.equation=true,.derive=max_normalized_first_schema};
  Theorem t=proof_recipe_apply(&r,a,b,Y);state=prior;return t;
}
Theorem real_comparison_inputs_normalized(DefinitionState *s,Symbol op,Symbol a,Symbol b) {
  DefinitionState *prior=state;state=s;Theorem t=real_compare_normalized(op,a,b);state=prior;return t;
}
static Theorem real_one_positive_schema(Symbol unused,Symbol unused2,Symbol unused3) {
  (void)unused;(void)unused2;(void)unused3;
  Symbol z=boolean.False,one=boolean.True,lt=require_real_less(state);
  RationalCalculator *c=rational_calculator_begin(state);
  Theorem t=real_chain(rational_natural_not_le_zero(c,one),proof_symm(opened(require_rational_less(state),z,one)));
  t=real_chain(t,proof_symm(rational_less_real(z,one)));
  t=real_chain(t,proof_congruence(lt,rational_number_normalized(c,(RationalNumber){z,one}),rational_number_normalized(c,(RationalNumber){one,one})));
  rational_calculator_end(c);return t;
}
Theorem real_one_positive(DefinitionState *s) {
  DefinitionState *prior=state;state=s;
  const ProofRecipe r={.library=true,.name="real positive unit.v1",.arity=1,.equation=true,.derive=real_one_positive_schema};
  Theorem t=proof_recipe_apply(&r,X,Y,Y);state=prior;return t;
}

#include "ordered-product.inc"
