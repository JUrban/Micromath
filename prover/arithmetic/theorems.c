#include <stdio.h>
#include <stdlib.h>
#include <limits.h>
#include "prover/arithmetic/numerals.h"
#include <string.h>
#include "prover/arithmetic/theorems.h"
#include "definitions/auxiliary.h"
#include "prover/sets/theorems.h"
#include "prover/sets/algebra.h"
#include "prover/sets/graphs.h"
#include "prover/logic/boolean-prover.h"
#include "prover/core/setup.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include "prover/logic/ite-rewrite.h"

static DefinitionState *state;
static Symbol nat,integer,to_nat,to_int;
static void arithmetic_prepare(DefinitionState *s) {
  state=s;
  static bool prepared;
  if (!prepared) { axioms_prove_metadata();prepared=true; }
  nat=require_natural(state);integer=require_integer(state);
  to_nat=require_to_nat(state);to_int=require_to_int(state);
  proof_recipes_add_constructor(to_nat);proof_recipes_add_constructor(to_int);
}
static ThmBody app(Symbol s,Symbol f) {
  if (s==f) return (ThmBody){s,f,X,theory_node(f).unary?X:Y};
  Theorem d=theory_node(s).definition;
  theory_require(d && get_thm(d)->f==f,"arithmetic application shape"); return *get_thm(d);
}
static Symbol un(Symbol f,Symbol a) { return unary(f,a); }
static Symbol neg(Symbol a) { return un(boolean.Not,a); }
static Symbol and(Symbol a,Symbol b) { return term(boolean.And,a,b); }
static Theorem align(Theorem t,Symbol target) {
  t=proof_equation(t);
  return proof_trans(t,fol_equal(get_thm(t)->f,target));
}
PROFILE_STATIC_PROOF(opened,(Symbol f,Symbol x,Symbol y),(f,x,y)) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody d=*get_thm(theory_node(f).definition);
  Theorem a=proof_substitute(d.x,x,y),b=d.x==d.y?a:proof_substitute(d.y,x,y);
  Theorem applied=proof_app(d.f,get_thm(a)->out,get_thm(b)->out),result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(theory_node(f).definition,a,b,applied,result),"arithmetic definition expansion");
  return theory_scratch_return(mark,proof_equation_symm(result));
}
/* Prepare dependencies without constructing an unused specialization. */
static void prepare_arithmetic(const char *name) {
  (void)require_arithmetic_theorem(state,arithmetic_challenge(name));
}
static void prepare_set_theory(const char *name) {
  (void)require_set_theory_theorem(state,set_theory_challenge(name));
}
PROFILE_STATIC_PROOF(set_law,(const char *name,Symbol a,Symbol b),(name,a,b)) {
  const SetTheoryChallenge *c=set_theory_challenge(name);
  Theorem law=require_set_theory_theorem(state,c);
  Symbol symbol=require_set_theory_challenge(state,c);
  law=proof_equation(proof_instantiate(law,a,b));
  return proof_trans(law,opened(symbol,a,b));
}
/* Expose the formula once; instances can then skip the challenge wrapper. */
static Theorem arithmetic_formula_build(void *data) {
  const DefinitionChallenge *c=data;
  Theorem law=require_arithmetic_theorem(state,c);
  Symbol symbol=definition_require(state,&c->recipe);
  Theorem result=theory_scratch_reserve(3);
  eq_unfold(proof_equation(law),theory_node(symbol).definition,result,result+1);
  return result;
}
PROFILE_STATIC_PROOF(arith_law,(const char *name,Symbol a,Symbol b),(name,a,b)) {
  const DefinitionChallenge *c=arithmetic_challenge(name);
  Symbol symbol=definition_require(state,&c->recipe);
  ThmBody d=*get_thm(theory_node(symbol).definition);
  char key[180];int n=snprintf(key,sizeof(key),"lemma.formula.%s",c->recipe.key);
  theory_require(n>0 && (size_t)n<sizeof(key),"arithmetic formula identifier");
  Theorem law=lemma_require(key,(ThmBody){boolean.True,d.f,d.x,d.y},arithmetic_formula_build,(void *)c);
  return proof_equation(proof_instantiate(law,a,b));
}
static Theorem proposition(Symbol s) {
  if (logic_proposition_available(s)) return logic_proposition(s);
  ThmBody d=*get_thm(theory_node(s).definition);
  if (d.f==conditional.Ite) {
    ThmBody branches=app(d.y,boolean.Pair);
    Theorem first=proof_trans(ite_round_definition(branches.x),proof_symm(proposition(branches.x)));
    Theorem second=proof_trans(ite_round_definition(branches.y),proof_symm(proposition(branches.y)));
    Theorem t=proof_trans(proof_symm(ite_round_definition(s)),ite_congruence_unary(conditional.RoundBool,d.x,branches.x,branches.y));
    return proof_symm(proof_trans(t,ite_rewrite(proof_refl(d.x),first,second)));
  }
  if (d.f==boolean.And || d.f==boolean.Or || d.f==boolean.Not || d.f==boolean.Impl) {
    Theorem a=proof_symm(proposition(d.x)),b=d.x==d.y?a:proof_symm(proposition(d.y));
    return proof_symm(proof_trans(ite_round_boolean(d.f,d.x,d.y),proof_congruence(d.f,a,b)));
  }
  Theorem expansion=opened(d.f,d.x,d.y);
  if (get_thm(expansion)->out!=s)
    expansion=proof_trans(proof_equation(theory_node(s).definition),expansion);
  theory_require(get_thm(expansion)->f!=s,"defined arithmetic proposition");
  Theorem p=proposition(get_thm(expansion)->f),back=proof_symm(expansion);
  return proof_trans(proof_trans(expansion,p),ite_rewrite(back,proof_refl(boolean.True),proof_refl(boolean.False)));
}
/* Selection is established by the ordinary ite equations. There is no
 * assumption admission: the returned theorem retains its explicit guard. */
static Theorem selected(Symbol guard,Symbol c,Symbol a,Symbol b,bool yes) {
  Theorem support=logic_extract(guard,yes?c:neg(c));
  ConditionalEquation q;
  if (yes) q=conditional_selection(c,ite(c,a,b),a,proof_trans(ite_same_then(c,a,b,a),ite_diagonal(c,a)));
  else {
    Theorem t=ite_rewrite(proof_refl(neg(c)),proof_symm(ite_swap(c,b,a)),proof_refl(b));
    t=proof_trans(t,ite_same_then(neg(c),b,a,b));
    t=proof_trans(t,ite_diagonal(neg(c),b));
    q=conditional_selection(neg(c),ite(c,a,b),b,t);
  }
  q.condition=guard; q.support=support;
  return conditional_predicate_with_round(q,proposition(q.gate));
}
static Theorem normalize_case(Symbol op,Symbol p,Symbol x,bool yes) {
  Symbol c=un(p,x),guard=yes?c:neg(c);
  Theorem t=selected(guard,c,x,boolean.False,yes);
  return logic_rewrite(t,proof_congruence(equality_axioms.Eq,proof_symm(opened(op,x,x)),proof_refl(yes?x:boolean.False)));
}
static Theorem to_nat_member_natural(void) {
  FolOperator ops[]={{nat,0,1},{to_nat,0,1}};
  FolFold scopes[2];fol_operators_begin(scopes,2,ops);
  Symbol number=un(nat,X),member=set_in(Y,un(to_nat,X)),absent=neg(number);
  Symbol h=and(member,absent);
  Theorem default_value=logic_from_truth(h,arith_law("to-nat-default",X,Y));
  default_value=fol_align_conclusion(default_value,term(boolean.Impl,absent,eq_value(un(to_nat,X),boolean.False)));
  Theorem empty=logic_apply(default_value,logic_and_right(logic_assume(h)));
  Theorem impossible=fol_eq_rewrite_bounded(logic_and_left(logic_assume(h)),
    logic_eq_argument(sets.In,empty,Y,true),NULL);
  impossible=fol_rewrite(impossible,set_empty(Y));
  Theorem explosion=boolean_tautology(term(boolean.Impl,boolean.False,number),1,&number);
  Theorem no=logic_apply(logic_from_truth(h,explosion),impossible);
  Theorem yes=logic_and_right(logic_assume(and(member,number)));
  Theorem cases=logic_from_truth(member,proof_symm(bool_or_complement(number)));
  Theorem result=logic_or_cases(cases,yes,no);
  fol_operators_end(scopes,2);return result;
}
static Theorem nat_zero(void) { return align(set_law("nat-zero",X,Y),un(nat,boolean.False)); }
static Theorem int_natural_at(Symbol x) {
  Theorem d=opened(integer,x,x); ThmBody parts=app(get_thm(d)->f,boolean.Or);
  Theorem t=logic_or_intro(logic_assume(un(nat,x)),parts.y,false);
  return logic_rewrite_reverse(t,d);
}
static Theorem int_zero(void) {
  return bool_apply_implication(int_natural_at(boolean.False),nat_zero());
}
/* Keep ordinary arithmetic operators pointwise, and rebase the recursor's
 * second argument. Each scope registration derives its law on first use. */
typedef struct { FolFold scope[22]; unsigned count; } ArithmeticFolds;
static void arithmetic_folds_begin(ArithmeticFolds *f,Symbol operation) {
  Symbol (*const getters[])(DefinitionState *)={require_natural,require_successor,require_to_nat,
    require_integer,require_to_int,require_negative_natural,require_integer_abs,
    require_integer_neg,require_integer_successor,require_integer_predecessor,require_membership_recursion,require_natural_recursion,
    require_integer_nat_add,require_integer_add,require_integer_sub,require_integer_nat_mul,
    require_integer_mul,require_integer_pow,require_integer_min,require_integer_max,require_integer_less,require_integer_le};
  f->count=0;
  for (unsigned i=0;i<sizeof(getters)/sizeof(*getters);++i) {
    Symbol op=getters[i](state);
    fol_fold_binder_begin(&f->scope[f->count++],op,(getters[i]==require_natural_recursion || getters[i]==require_membership_recursion)?2:0);
    if (op==operation) return;
  }
  theory_require(false,"registered arithmetic folding operator");
}
static void arithmetic_folds_end(ArithmeticFolds *f) {
  for (unsigned i=f->count;i--;) fol_fold_end(&f->scope[i]);
}
static Theorem named_congruence_derive(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  ArithmeticFolds folds;
  bool builtin=op==sets.Singleton || op==sets.Bigunion;
  if (!builtin) arithmetic_folds_begin(&folds,op);
  Theorem t=fol_object_congruence(logic_assume(eq_value(a,b)),un(op,context.Bvar0));
  if (!builtin) arithmetic_folds_end(&folds);
  return t;
}
static Theorem named_congruence(Symbol op,Theorem equality) {
  ThmBody args=app(get_thm(equality)->y,equality_axioms.Eq);
  const ProofRecipe r={.name="defined arithmetic unary congruence.v1",.arity=2,.parameter=op,.derive_for=named_congruence_derive};
  return bool_implication_transitive(equality,proof_recipe_apply(&r,args.x,args.y,Y));
}
static Theorem closed(Symbol op,Symbol p,Theorem zero) {
  Symbol c=un(p,X);
  Theorem yes=normalize_case(op,p,X,true),no=normalize_case(op,p,X,false);
  yes=logic_eq_rewrite(logic_assume(c),logic_eq_symmetry(named_congruence(p,yes)));
  no=logic_eq_rewrite(logic_from_truth(neg(c),zero),logic_eq_symmetry(named_congruence(p,no)));
  Theorem total=logic_from_truth(boolean.True,proof_symm(bool_or_complement(c)));
  yes=logic_weaken(and(boolean.True,c),yes); no=logic_weaken(and(boolean.True,neg(c)),no);
  return logic_close(logic_or_cases(total,yes,no));
}
static Theorem idempotent(Symbol op,Symbol p,const char *closure) {
  Symbol x=un(op,X),c=un(p,x);
  Theorem at=normalize_case(op,p,x,true);
  Theorem fact=align(arith_law(closure,X,Y),c);
  return bool_apply_implication(at,fact);
}
/* Exact local rewriting keeps arithmetic and recursion operators folded.
 * Every entry is a proved kernel equality; no conditional fact is treated as
 * an unconditional rewrite. */
static Theorem simplify(Symbol s,size_t count,const Theorem *rules) {
  for (size_t i=0;i<count;++i) if (get_thm(rules[i])->out==s) return rules[i];
  if (s<=Y || theory_node(s).constant || !theory_node(s).definition ||
      s==nat || s==integer || s==to_nat || s==to_int) return proof_refl(s);
  ThmBody d=*get_thm(theory_node(s).definition);
  Theorem left=simplify(d.x,count,rules),right=d.x==d.y?left:simplify(d.y,count,rules);
  Theorem t=proof_congruence(d.f,left,right);
  if (get_thm(t)->out!=s) t=proof_trans(proof_equation(theory_node(s).definition),t);
  Symbol a=get_thm(left)->f,b=get_thm(right)->f;
  if (d.f==equality_axioms.Eq && a==b)
    t=proof_trans(t,proof_equation_symm(eq_reflexive(a)));
  if (d.f==conditional.Ite) {
    ThmBody pair=app(b,boolean.Pair);
    if (a==boolean.True) t=proof_trans(t,ite_true(pair.x,pair.y));
    else if (a==boolean.False) t=proof_trans(t,ite_false(pair.x,pair.y));
    else if (pair.x==pair.y) t=proof_trans(t,ite_diagonal(a,pair.x));
  }
  for (size_t i=0;i<count;++i) if (get_thm(rules[i])->out==get_thm(t)->f) { t=proof_trans(t,rules[i]); break; }
  return t;
}
/* These two fixed equalities recur in recursion and group normalization. */
static Theorem normal_zero_build(void *data) {
  Symbol op=*(Symbol *)data,p=op==to_nat?nat:integer;
  Theorem pzero=op==to_nat?nat_zero():int_zero();
  Theorem t=normalize_case(op,p,boolean.False,true);
  t=bool_apply_implication(t,pzero);
  return eq_eliminate(proof_as_application(proof_equation(t),equality_axioms.Eq,un(op,boolean.False),boolean.False));
}
static Theorem normal_zero(Symbol op) {
  theory_require(op==to_nat || op==to_int,"zero normalization operator");
  const char *key=op==to_nat?"lemma.arithmetic.to-nat-zero.v1":"lemma.arithmetic.to-int-zero.v1";
  return lemma_require(key,(ThmBody){un(op,boolean.False),boolean.False,X,Y},normal_zero_build,&op);
}
static Theorem recursion_zero(Symbol op,Symbol x) {
  Symbol rec=require_natural_recursion(state);
  Theorem t=opened(op,x,boolean.False);
  Theorem zero=normal_zero(to_nat);
  t=proof_trans(t,simplify(get_thm(t)->f,1,&zero));
  ThmBody call=app(get_thm(t)->f,rec),args=app(call.x,boolean.Pair);
  theory_require(args.y==boolean.False,"normalized zero recursion count");
  Theorem law=set_law("nat-recursion-zero",args.x,call.y);
  law=align(law,eq_value(get_thm(t)->f,args.x));
  law=eq_eliminate(proof_as_application(law,equality_axioms.Eq,get_thm(t)->f,args.x));
  return eq_introduce(proof_trans(t,law));
}
static Theorem neg_zero(void) {
  Symbol negative=require_negative_natural(state),minus=require_integer_neg(state);
  Theorem nz=normal_zero(to_nat),iz=normal_zero(to_int);
  Theorem minus_n=opened(negative,boolean.False,boolean.False);
  minus_n=proof_trans(minus_n,simplify(get_thm(minus_n)->f,1,&nz));
  Theorem rules[]={iz,nat_zero(),minus_n};
  /* nat_zero is True=natural(0); exact rewriting uses the reverse. */
  Theorem local[]={rules[0],proof_symm(rules[1]),rules[2]};
  Theorem t=opened(minus,boolean.False,boolean.False);
  return eq_introduce(proof_trans(t,simplify(get_thm(t)->f,3,local)));
}
static Theorem unary_step_evaluate_derive(Symbol op,Symbol n,Symbol old,Symbol unused) {
  (void)unused;
  Symbol body=un(op,un(boolean.P1,context.Bvar0)),value=term(boolean.Pair,n,old);
  ArithmeticFolds folds; arithmetic_folds_begin(&folds,op);
  Theorem at=fol_value(value,body);
  at=proof_trans(at,fol_equal(get_thm(at)->f,un(op,old)));
  arithmetic_folds_end(&folds);
  return at;
}
static Theorem unary_step_evaluate(Symbol op,Symbol n,Symbol old) {
  const ProofRecipe r={.name="arithmetic unary iteration evaluation.v1",.arity=2,.equation=true,.parameter=op,.derive_for=unary_step_evaluate_derive};
  return proof_recipe_apply(&r,n,old,Y);
}
static Theorem binary_step_evaluate_derive(Symbol op,Symbol n,Symbol old,Symbol extra) {
  Symbol body=term(op,un(boolean.P1,context.Bvar0),ctx_lift(extra)),value=term(boolean.Pair,n,old);
  ArithmeticFolds folds; arithmetic_folds_begin(&folds,op);
  Theorem at=fol_value(value,body);
  at=proof_trans(at,fol_equal(get_thm(at)->f,term(op,old,extra)));
  arithmetic_folds_end(&folds);
  return at;
}
static Theorem binary_step_evaluate(Symbol op,Symbol n,Symbol old,Symbol extra) {
  const ProofRecipe r={.name="arithmetic binary iteration evaluation.v1",.arity=3,.equation=true,.parameter=op,.derive_for=binary_step_evaluate_derive};
  return proof_recipe_apply(&r,n,old,extra);
}
static Theorem exact_arithmetic(const char *name,Symbol a,Symbol b);
static Theorem normalized_count(Symbol op,Symbol a,Symbol b);
static Theorem normalized_argument_raw(Symbol op,Symbol a,Symbol b,bool second) {
  Symbol value=second?b:a;
  Theorem idempotence=exact_arithmetic("to-int-idempotent",value,value);
  Theorem left=opened(op,second?a:un(to_int,a),second?un(to_int,b):b),right=opened(op,a,b);
  left=proof_trans(left,simplify(get_thm(left)->f,1,&idempotence));
  /* Concrete fallback arguments can also simplify an ite on the RHS. */
  if(get_thm(left)->f!=get_thm(right)->f)
    right=proof_trans(right,simplify(get_thm(right)->f,1,&idempotence));
  left=proof_trans(left,fol_equal(get_thm(left)->f,get_thm(right)->f));
  return proof_trans(left,proof_symm(right));
}
static Theorem normalized_first_derive(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused; return normalized_argument_raw(op,a,b,false);
}
static Theorem normalized_second_derive(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused; return normalized_argument_raw(op,a,b,true);
}
static Theorem normalized_argument(Symbol op,Symbol a,Symbol b,bool second) {
  const ProofRecipe r={.name=second?"arithmetic normalize second input.v1":"arithmetic normalize first input.v1",
    .arity=2,.equation=true,.parameter=op,.derive_for=second?normalized_second_derive:normalized_first_derive};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem argument_second_derive(Symbol op,Symbol a,Symbol b,Symbol fixed) {
  ArithmeticFolds folds; arithmetic_folds_begin(&folds,op);
  Theorem result=fol_object_congruence(logic_assume(eq_value(a,b)),term(op,ctx_lift(fixed),context.Bvar0));
  arithmetic_folds_end(&folds);
  return result;
}
static Theorem argument_second(Symbol op,Theorem equal,Symbol fixed) {
  ThmBody sides=app(get_thm(equal)->y,equality_axioms.Eq);
  const ProofRecipe r={.name="arithmetic second argument congruence.v1",.arity=3,.parameter=op,.derive_for=argument_second_derive};
  return bool_implication_transitive(equal,proof_recipe_apply(&r,sides.x,sides.y,fixed));
}
static Theorem argument_first_derive(Symbol op,Symbol a,Symbol b,Symbol fixed) {
  ArithmeticFolds folds; arithmetic_folds_begin(&folds,op);
  Theorem result=fol_object_congruence(logic_assume(eq_value(a,b)),term(op,context.Bvar0,ctx_lift(fixed)));
  arithmetic_folds_end(&folds);
  return result;
}
static Theorem argument_first(Symbol op,Theorem equal,Symbol fixed) {
  ThmBody sides=app(get_thm(equal)->y,equality_axioms.Eq);
  const ProofRecipe r={.name="arithmetic first argument congruence.v1",.arity=3,.parameter=op,.derive_for=argument_first_derive};
  return bool_implication_transitive(equal,proof_recipe_apply(&r,sides.x,sides.y,fixed));
}
static Theorem remove_rounds(Symbol s) {
  if (s<=Y || !theory_node(s).definition) return proof_refl(s);
  ThmBody h=*get_thm(theory_node(s).definition);
  if (h.f==conditional.RoundBool) return proof_trans(ite_round_definition(h.x),proof_symm(proposition(h.x)));
  if (h.f==conditional.Ite && h.y==term(boolean.Pair,boolean.True,boolean.False))
    return proof_symm(proposition(h.x));
  if (h.f==boolean.And || h.f==boolean.Or || h.f==boolean.Impl || h.f==boolean.Not) {
    Theorem a=remove_rounds(h.x),b=h.x==h.y?a:remove_rounds(h.y);
    return proof_congruence(h.f,a,b);
  }
  return proof_refl(s);
}
static Theorem binary_congruence(Symbol op,Theorem first,Theorem second) {
  ThmBody a=app(get_thm(first)->y,equality_axioms.Eq),b=app(get_thm(second)->y,equality_axioms.Eq);
  return logic_eq_transitive(argument_first(op,first,b.x),argument_second(op,second,a.y));
}
/* Normalize the recursion index once in this shared schema. Its application
 * needs neither a natural-number premise nor a fresh instantiation of it. */
static Theorem normalized_recursion_derive(Symbol rec,Symbol initial,Symbol count,Symbol body) {
  Symbol n=un(to_nat,count),sn=un(require_successor(state),n);
  Symbol next=un(require_natural_successor(state),count);
  Theorem number=align(arith_law("to-nat-closed",count,count),un(nat,n));
  Symbol old=term(rec,term(boolean.Pair,initial,n),body);
  Symbol lhs=term(rec,term(boolean.Pair,initial,sn),body),rhs=ctx_let(term(boolean.Pair,n,old),body);
  Theorem formula=set_law("nat-recursion-successor",term(boolean.Pair,initial,n),body);
  Theorem fold=proof_symm(opened(rec,term(boolean.Pair,initial,n),body));
  formula=proof_trans(formula,simplify(get_thm(formula)->f,1,&fold));
  formula=align(formula,term(boolean.Impl,un(nat,n),eq_value(lhs,rhs)));
  formula=proof_as_application(formula,boolean.Impl,un(nat,n),eq_value(lhs,rhs));
  formula=bool_apply_implication(formula,number);
  formula=eq_eliminate(proof_as_application(formula,equality_axioms.Eq,lhs,rhs));
  Theorem count_eq=opened(require_natural_successor(state),count,count);
  Theorem input=proof_congruence(boolean.Pair,proof_refl(initial),count_eq);
  formula=proof_trans(proof_congruence(rec,input,proof_refl(body)),formula);
  theory_require(get_thm(formula)->out==term(rec,term(boolean.Pair,initial,next),body),"normalized recursion index");
  return formula;
}
static Theorem normalized_recursion(Symbol initial,Symbol count,Symbol body) {
  const ProofRecipe r={.name="natural recursion normalized successor.v1",.arity=3,.equation=true,
    .parameter=require_natural_recursion(state),.derive_for=normalized_recursion_derive};
  return proof_recipe_apply(&r,initial,count,body);
}
static Theorem recursion_step(Symbol op,Symbol step_op) {
  Symbol successor=require_successor(state),rec=require_natural_recursion(state);
  Symbol n=un(to_nat,Y),sn=un(successor,n);
  Theorem number=align(arith_law("to-nat-closed",Y,Y),un(nat,n));
  Theorem next=set_law("nat-successor",n,Y);
  next=proof_as_application(next,boolean.Impl,un(nat,n),un(nat,sn));
  Theorem sn_number=bool_apply_implication(next,number);
  Theorem normalized=bool_apply_implication(normalize_case(to_nat,nat,sn,true),sn_number);
  normalized=eq_eliminate(proof_as_application(proof_equation(normalized),equality_axioms.Eq,un(to_nat,sn),sn));
  Theorem outer=opened(op,X,sn);
  outer=proof_trans(outer,simplify(get_thm(outer)->f,1,&normalized));
  ThmBody call=app(get_thm(outer)->f,rec),args=app(call.x,boolean.Pair);
  Symbol old=term(rec,term(boolean.Pair,args.x,n),call.y);
  Theorem formula=normalized_recursion(args.x,Y,call.y);
  Theorem count_eq=proof_symm(opened(require_natural_successor(state),Y,Y));
  Theorem input=proof_congruence(boolean.Pair,proof_refl(args.x),count_eq);
  formula=proof_trans(proof_congruence(rec,input,proof_refl(call.y)),formula);
  bool unary_step=op==require_integer_nat_add(state);
  Theorem at=unary_step?unary_step_evaluate(step_op,n,old):binary_step_evaluate(step_op,n,old,un(to_int,X));
  Theorem result=proof_trans(proof_trans(outer,formula),at);
  Theorem original=opened(op,X,Y);
  /* The successor specialization can expose toInt inside the step body,
   * whereas the cached original keeps that constructor folded. Close that
   * body view before replacing the old recursive value by the named call. */
  original=align(original,old);
  Theorem back=proof_symm(original);
  result=proof_trans(result,simplify(get_thm(result)->f,1,&back));
  if (!unary_step) result=proof_trans(result,normalized_argument(step_op,term(op,X,Y),X,true));
  return eq_introduce(result);
}
static Theorem singleton_union_at(Symbol x) {
  Symbol u=set_bigunion(set_singleton(x));
  Theorem t=align(set_law("singleton-union",x,x),eq_value(u,x));
  return eq_eliminate(proof_as_application(t,equality_axioms.Eq,u,x));
}
static Theorem negative_singleton(Symbol x) {
  Symbol single=set_singleton(x),guard=and(un(nat,x),neg(eq_value(x,boolean.False)));
  Theorem t=opened(integer,single,single),u=singleton_union_at(x);
  t=proof_trans(t,simplify(get_thm(t)->f,1,&u));
  ThmBody either=app(get_thm(t)->f,boolean.Or);
  Theorem conjunction=bool_implications_conjoin(logic_extract(guard,un(nat,x)),
    bool_implications_conjoin(logic_extract(guard,neg(eq_value(x,boolean.False))),logic_from_truth(guard,proof_refl(boolean.True))));
  Theorem result=logic_or_intro(conjunction,either.x,true);
  return logic_rewrite_reverse(result,t);
}
static Theorem negative_closed(void) {
  Symbol op=require_negative_natural(state),n=un(to_nat,X),c=eq_value(n,boolean.False);
  Theorem count=align(arith_law("to-nat-closed",X,Y),un(nat,n));
  Theorem left=selected(c,c,boolean.False,set_singleton(n),true);
  Theorem right=selected(neg(c),c,boolean.False,set_singleton(n),false);
  Theorem d=opened(op,X,X),reverse=proof_symm(d);
  left=logic_rewrite(left,proof_congruence(equality_axioms.Eq,reverse,proof_refl(boolean.False)));
  right=logic_rewrite(right,proof_congruence(equality_axioms.Eq,reverse,proof_refl(set_singleton(n))));
  left=logic_eq_rewrite(logic_from_truth(c,int_zero()),logic_eq_symmetry(named_congruence(integer,left)));
  Theorem candidate=bool_implication_transitive(bool_implications_conjoin(logic_from_truth(neg(c),count),logic_assume(neg(c))),negative_singleton(n));
  right=logic_eq_rewrite(candidate,logic_eq_symmetry(named_congruence(integer,right)));
  left=logic_weaken(and(boolean.True,c),left); right=logic_weaken(and(boolean.True,neg(c)),right);
  return logic_close(logic_or_cases(logic_from_truth(boolean.True,proof_symm(bool_or_complement(c))),left,right));
}
static Theorem negative_disjoint(void) {
  Symbol single=set_singleton(X),guard=and(un(nat,X),neg(eq_value(X,boolean.False))),p=un(nat,single),local=and(guard,p);
  Theorem expanded=set_theory_definition(nat,single,single);
  Theorem number=logic_rewrite(logic_extract(local,p),expanded);
  Theorem trans=logic_and_left(logic_and_left(number));
  const SetTheoryChallenge *c=set_theory_challenge("singleton-transitive");
  Theorem t=require_set_theory_theorem(state,c);
  t=proof_trans(proof_equation(t),set_theory_definition(require_set_theory_challenge(state,c),X,Y));
  ThmBody law=app(get_thm(t)->f,boolean.Impl);
  trans=logic_rewrite(trans,fol_equal(get_thm(trans)->y,law.x));
  Theorem equal=bool_implication_transitive(trans,proof_as_application(t,boolean.Impl,law.x,law.y));
  Theorem impossible=logic_contradiction(equal,logic_extract(local,neg(eq_value(X,boolean.False))),boolean.False);
  Theorem result=logic_curry(impossible);
  Theorem not_p=proof_trans(proof_expand(boolean.Impl,p,boolean.False),bool_or_false(neg(p)));
  return logic_rewrite(result,not_p);
}
static Theorem both_cases(Symbol c,Theorem yes,Theorem no) {
  return logic_close(logic_or_cases(logic_from_truth(boolean.True,proof_symm(bool_or_complement(c))),
    logic_weaken(and(boolean.True,c),yes),logic_weaken(and(boolean.True,neg(c)),no)));
}
static Theorem arithmetic_cases(Symbol guard,Symbol atom,Theorem yes,Theorem no) {
  return logic_or_cases(logic_from_truth(guard,proof_symm(bool_or_complement(atom))),yes,no);
}
/* Under !natural(toInt(x)), the right-hand integer representation applies. */
static Theorem negative_parts(Symbol x) {
  Symbol i=un(to_int,x),p=un(nat,i),guard=neg(p);
  Theorem known=align(arith_law("to-int-closed",x,x),un(integer,i));
  Theorem opened_int=opened(integer,i,i);
  Theorem either=logic_rewrite(logic_from_truth(guard,known),opened_int);
  ThmBody cases=app(get_thm(either)->y,boolean.Or);
  Symbol left=and(guard,p),right=and(guard,cases.y);
  Theorem impossible=logic_contradiction(logic_extract(left,p),logic_extract(left,guard),cases.y);
  return logic_or_cases(either,impossible,logic_extract(right,cases.y));
}
static Theorem operation_branch(Symbol op,Symbol x,bool yes) {
  Theorem d=opened(op,x,x); ThmBody choice=app(get_thm(d)->f,conditional.Ite),values=app(choice.y,boolean.Pair);
  Symbol guard=yes?choice.x:neg(choice.x);
  Theorem branch=selected(guard,choice.x,values.x,values.y,yes);
  return logic_rewrite(branch,proof_congruence(equality_axioms.Eq,proof_symm(d),proof_refl(yes?values.x:values.y)));
}
static Theorem int_unary_closed(const char *name) {
  bool absolute=!strcmp(name,"int-abs-natural"),successor=!strcmp(name,"int-succ-closed");
  Symbol op=absolute?require_integer_abs(state):successor?require_integer_successor(state):require_integer_neg(state);
  Symbol i=un(to_int,X),p=un(nat,i),target=absolute?nat:integer;
  Theorem yes,no;
  if (absolute) {
    yes=logic_assume(p);
    no=logic_and_left(negative_parts(X));
  } else {
    Symbol negative=require_negative_natural(state);
    if (successor) {
      Symbol succ=require_successor(state);
      Theorem law=set_law("nat-successor",i,i);
      law=proof_as_application(law,boolean.Impl,p,un(nat,un(succ,i)));
      yes=bool_implication_transitive(law,int_natural_at(un(succ,i)));
      Symbol count=set_bigunion(set_bigunion(i));
      no=logic_from_truth(neg(p),align(arith_law("negative-nat-closed",count,count),un(integer,un(negative,count))));
    } else {
      yes=logic_from_truth(p,align(arith_law("negative-nat-closed",i,i),un(integer,un(negative,i))));
      no=bool_implication_transitive(logic_and_left(negative_parts(X)),int_natural_at(set_bigunion(i)));
    }
  }
  yes=logic_eq_rewrite(yes,logic_eq_symmetry(named_congruence(target,operation_branch(op,X,true))));
  no=logic_eq_rewrite(no,logic_eq_symmetry(named_congruence(target,operation_branch(op,X,false))));
  return both_cases(p,yes,no);
}
static Theorem prev_closed(void) {
  Symbol op=require_integer_predecessor(state);
  Theorem d=opened(op,X,X); ThmBody body=app(get_thm(d)->f,require_integer_neg(state));
  Theorem fact=align(arith_law("int-neg-closed",body.x,body.x),un(integer,get_thm(d)->f));
  return proof_trans(fact,proof_diagonal_congruence(integer,proof_symm(d)));
}
static Theorem arithmetic_zero(bool multiply) {
  Symbol op=multiply?require_integer_mul(state):require_integer_add(state);
  Symbol iteration=multiply?require_integer_nat_mul(state):require_integer_nat_add(state),i=un(to_int,X);
  Theorem iz=normal_zero(to_int),nz=proof_symm(nat_zero());
  Theorem body=opened(op,X,boolean.False),rules[]={iz,nz};
  body=proof_trans(body,simplify(get_thm(body)->f,2,rules));
  Symbol result=multiply?boolean.False:un(to_int,i);
  Theorem base=align(arith_law(multiply?"int-nat-mul-zero":"int-nat-add-zero",i,i),eq_value(term(iteration,i,boolean.False),result));
  base=eq_eliminate(proof_as_application(base,equality_axioms.Eq,term(iteration,i,boolean.False),result));
  body=proof_trans(body,base);
  if (!multiply) {
    Theorem projection=align(arith_law("to-int-idempotent",X,Y),eq_value(result,i));
    body=proof_trans(body,eq_eliminate(proof_as_application(projection,equality_axioms.Eq,result,i)));
  }
  return eq_introduce(body);
}
static Theorem binary_closed(Symbol op);
static Theorem expression_closed(Symbol expression) {
  if (expression==boolean.False) return int_zero();
  ThmBody h=*get_thm(theory_node(expression).definition);
  Symbol succ=require_successor(state);
  if (h.f==succ && h.x==boolean.False) {
    Theorem law=set_law("nat-successor",boolean.False,boolean.False);
    law=proof_as_application(law,boolean.Impl,un(nat,boolean.False),un(nat,expression));
    Theorem number=bool_apply_implication(law,nat_zero());
    return bool_apply_implication(int_natural_at(expression),number);
  }
  if (h.f==to_nat || expression==to_nat) {
    if (expression==to_nat) h=app(expression,to_nat);
    Theorem number=align(arith_law("to-nat-closed",h.x,h.x),un(nat,expression));
    return bool_apply_implication(int_natural_at(expression),number);
  }
  struct { Symbol op; const char *name; } laws[]={
    {to_int,"to-int-closed"}, {require_integer_neg(state),"int-neg-closed"},
    {require_integer_successor(state),"int-succ-closed"},
    {require_integer_predecessor(state),"int-prev-closed"},
    {require_integer_nat_add(state),"int-nat-add-closed"},
    {require_integer_add(state),"int-add-closed"},
    {require_integer_sub(state),"int-sub-closed"},
    {require_integer_nat_mul(state),"int-nat-mul-closed"},
    {require_integer_mul(state),"int-mul-closed"},
    {require_integer_min(state),"int-min-closed"},
    {require_integer_max(state),"int-max-closed"}};
  for (size_t i=0;i<sizeof(laws)/sizeof(*laws);++i) if (h.f==laws[i].op || expression==laws[i].op) {
    if (expression==laws[i].op) h=app(expression,laws[i].op);
    Theorem result=arith_law(laws[i].name,h.x,h.y);
    Theorem folded=proof_symm(opened(h.f,h.x,h.y));
    result=proof_trans(result,simplify(get_thm(result)->f,1,&folded));
    Symbol target=un(integer,expression);
    Theorem same=fol_match(get_thm(result)->f,target);
    if(same)return proof_trans(result,same);
    /* Fold the operation before substituting a compound operand. An expanded
     * closure instance can already contain a different view of that operand. */
    result=arith_law(laws[i].name,X,Y);
    bool diagonal=arithmetic_challenge(laws[i].name)->recipe.arity==1;
    folded=proof_symm(opened(h.f,X,diagonal?X:Y));
    result=proof_trans(result,simplify(get_thm(result)->f,1,&folded));
    Symbol formal=term(h.f,X,diagonal?X:Y);
    result=align(result,un(integer,formal));
    return align(proof_template_instantiate(result,h.x,h.y),target);
  }
  theory_require(false,"integer expression closure theorem"); return 0;
}
static Theorem binary_closed(Symbol op) {
  Theorem definition=opened(op,X,Y);
  ThmBody h=*get_thm(theory_node(get_thm(definition)->f).definition);
  if (h.f!=conditional.Ite) {
    Theorem closed=expression_closed(get_thm(definition)->f);
    Theorem back=proof_symm(definition);
    return proof_trans(closed,proof_congruence(integer,back,back));
  }
  ThmBody branches=app(h.y,boolean.Pair);
  Theorem sides[2];
  for (unsigned i=0;i<2;++i) {
    Symbol guard=i?neg(h.x):h.x,value=i?branches.y:branches.x;
    Theorem eq=selected(guard,h.x,branches.x,branches.y,!i);
    eq=logic_rewrite(eq,proof_congruence(equality_axioms.Eq,proof_symm(definition),proof_refl(value)));
    Theorem closed=logic_from_truth(guard,expression_closed(value));
    sides[i]=logic_eq_rewrite(closed,logic_eq_symmetry(named_congruence(integer,eq)));
  }
  return both_cases(h.x,sides[0],sides[1]);
}
/* Closure uses natural cases, not induction: the total successor already
 * returns an integer for every possible previous recursive value. */
static Theorem iteration_closed(Symbol op,const char *base,const char *step_law,const char *step_closed) {
  Symbol succ=require_successor(state);
  Theorem initial_law=arith_law(base,X,Y);
  Symbol initial=app(get_thm(initial_law)->f,equality_axioms.Eq).y;
  Theorem initial_closed=expression_closed(initial);
  prepare_arithmetic(step_law);
  prepare_arithmetic(step_closed);
  prepare_arithmetic("to-int-closed");
  prepare_arithmetic("to-nat-closed");
  prepare_arithmetic("to-nat-idempotent");
  Symbol n=un(to_nat,Y);
  Theorem cases=set_law("nat-cases",n,n);
  ArithmeticFolds scopes; arithmetic_folds_begin(&scopes,op);
  ThmBody implication=app(get_thm(cases)->f,boolean.Impl);
  cases=proof_as_application(cases,boolean.Impl,implication.x,implication.y);
  Theorem number=align(arith_law("to-nat-closed",Y,Y),un(nat,n));
  cases=bool_apply_implication(cases,number);
  ThmBody branches=app(get_thm(proof_equation(cases))->f,boolean.Or);
  Symbol c=branches.x,exists=branches.y;
  Symbol left=and(boolean.True,c),right=and(boolean.True,exists);
  Theorem zero=proof_as_application(initial_law,equality_axioms.Eq,term(op,X,boolean.False),initial);
  Theorem first=argument_second(op,logic_extract(left,c),X);
  first=logic_eq_transitive(first,logic_from_truth(left,proof_equation(zero)));
  first=logic_eq_rewrite(logic_from_truth(left,initial_closed),logic_eq_symmetry(named_congruence(integer,first)));
  Symbol p=fol_witness(exists,true);
  Theorem witness=fol_exists_eliminate(logic_extract(right,exists));
  witness=logic_rewrite(witness,remove_rounds(get_thm(witness)->y));
  Theorem pn=logic_and_left(witness),np=logic_and_right(witness);
  Theorem normalized=bool_implication_transitive(pn,normalize_case(to_nat,nat,p,true));
  Theorem next_eq=named_congruence(succ,normalized);
  Theorem mapped=argument_second(op,next_eq,X);
  Theorem step=arith_law(step_law,X,p);
  Theorem fold=proof_symm(opened(op,X,p));
  step=proof_trans(step,simplify(get_thm(step)->f,1,&fold));
  Theorem second=logic_eq_transitive(argument_second(op,np,X),logic_eq_symmetry(mapped));
  second=logic_eq_transitive(second,logic_from_truth(right,step));
  Symbol value=app(get_thm(step)->f,equality_axioms.Eq).y;
  Theorem closed=expression_closed(value);
  second=logic_eq_rewrite(logic_from_truth(right,closed),logic_eq_symmetry(named_congruence(integer,second)));
  Theorem result=logic_close(logic_or_cases(logic_from_truth(boolean.True,proof_equation(cases)),first,second));
  Theorem a=normalized_count(op,X,Y);
  result=proof_trans(result,proof_congruence(integer,a,a));
  arithmetic_folds_end(&scopes);
  return result;
}
/* A known natural is unchanged by toInt; evaluate the positive branch of
 * a signed unary operation without expanding the natural predicate. */
static Theorem natural_unary_branch_raw(Symbol op,Theorem number) {
  Symbol guard=get_thm(number)->x,x=app(get_thm(number)->y,nat).x;
  Theorem ix=bool_implication_transitive(number,int_natural_at(x));
  ix=bool_implication_transitive(ix,normalize_case(to_int,integer,x,true));
  Theorem body=opened(op,x,x);
  ThmBody choice=app(get_thm(body)->f,conditional.Ite),branches=app(choice.y,boolean.Pair);
  ThmBody branch=*get_thm(theory_node(branches.x).definition);
  Theorem condition=logic_eq_rewrite(number,logic_eq_symmetry(named_congruence(nat,ix)));
  Theorem selected_value=bool_implication_transitive(condition,operation_branch(op,x,true));
  Theorem result=logic_eq_transitive(selected_value,named_congruence(branch.f,ix));
  theory_require(get_thm(result)->x==guard,"natural operation guard");
  return result;
}
static Theorem natural_unary_branch_schema(Symbol op,Symbol n,Symbol unused,Symbol unused2) {
  (void)unused; (void)unused2;
  return natural_unary_branch_raw(op,logic_assume(un(nat,n)));
}
static Theorem natural_unary_branch(Symbol op,Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x;
  const ProofRecipe r={.name="arithmetic signed unary natural branch.v1",.arity=3,.parameter=op,.derive_for=natural_unary_branch_schema};
  Theorem law=proof_recipe_apply(&r,n,Y,Y);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(number,law);
}
static Theorem guarded_exact(Symbol guard,Theorem equality) {
  return logic_from_truth(guard,proof_equation(eq_introduce(equality)));
}
static Theorem negative_positive_derive_raw(Theorem number,Theorem nonzero) {
  Symbol guard=get_thm(number)->x,n=app(get_thm(number)->y,nat).x;
  Symbol negative=require_negative_natural(state);
  Theorem normalized=bool_implication_transitive(number,normalize_case(to_nat,nat,n,true));
  Theorem equal_zero=logic_eq_argument(equality_axioms.Eq,normalized,boolean.False,false);
  Theorem condition=logic_eq_rewrite(nonzero,logic_eq_symmetry(logic_eq_congruence(boolean.Not,equal_zero,equal_zero)));
  Theorem chosen=bool_implication_transitive(condition,operation_branch(negative,n,false));
  Theorem result=logic_eq_transitive(chosen,named_congruence(sets.Singleton,normalized));
  theory_require(get_thm(result)->x==guard,"negative representation guard");
  return result;
}
static Theorem negative_positive_schema(Symbol n,Symbol unused,Symbol unused2) {
  (void)unused; (void)unused2;
  Symbol guard=and(un(nat,n),neg(eq_value(n,boolean.False)));
  return negative_positive_derive_raw(logic_extract(guard,un(nat,n)),logic_extract(guard,neg(eq_value(n,boolean.False))));
}
static Theorem negative_positive(Theorem number,Theorem nonzero) {
  Symbol n=app(get_thm(number)->y,nat).x;
  const ProofRecipe r={.name="arithmetic positive negative representation.v1",.arity=3,.derive=negative_positive_schema};
  Theorem law=proof_recipe_apply(&r,n,Y,Y);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(bool_implications_conjoin(number,nonzero),law);
}
static Theorem negate_singleton_derive_raw(Theorem number,Theorem nonzero) {
  Symbol guard=get_thm(number)->x,n=app(get_thm(number)->y,nat).x,single=set_singleton(n);
  Symbol minus=require_integer_neg(state);
  Theorem assumptions=bool_implications_conjoin(number,nonzero);
  Theorem isint=bool_implication_transitive(assumptions,negative_singleton(n));
  Theorem normalized=bool_implication_transitive(isint,normalize_case(to_int,integer,single,true));
  Theorem disjoint=arith_law("negative-nat-disjoint",n,n);
  disjoint=proof_as_application(disjoint,boolean.Impl,get_thm(assumptions)->y,neg(un(nat,single)));
  Theorem notnat=bool_implication_transitive(assumptions,disjoint);
  Theorem nat_equal=named_congruence(nat,normalized);
  notnat=logic_eq_rewrite(notnat,logic_eq_symmetry(logic_eq_congruence(boolean.Not,nat_equal,nat_equal)));
  Theorem chosen=bool_implication_transitive(notnat,operation_branch(minus,single,false));
  chosen=logic_eq_transitive(chosen,named_congruence(sets.Bigunion,normalized));
  return logic_eq_transitive(chosen,guarded_exact(guard,singleton_union_at(n)));
}
static Theorem negate_singleton_schema(Symbol n,Symbol unused,Symbol unused2) {
  (void)unused; (void)unused2;
  Symbol guard=and(un(nat,n),neg(eq_value(n,boolean.False)));
  return negate_singleton_derive_raw(logic_extract(guard,un(nat,n)),logic_extract(guard,neg(eq_value(n,boolean.False))));
}
static Theorem negate_singleton(Theorem number,Theorem nonzero) {
  Symbol n=app(get_thm(number)->y,nat).x;
  const ProofRecipe r={.name="arithmetic negation singleton representation.v1",.arity=3,.derive=negate_singleton_schema};
  Theorem law=proof_recipe_apply(&r,n,Y,Y);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(bool_implications_conjoin(number,nonzero),law);
}
static Theorem negate_negative_derive_raw(Theorem number) {
  Symbol guard=get_thm(number)->x,n=app(get_thm(number)->y,nat).x;
  Symbol negative=require_negative_natural(state),minus=require_integer_neg(state),c=eq_value(n,boolean.False);
  Symbol zero_guard=and(guard,c),positive_guard=and(guard,neg(c));
  Theorem nz=normal_zero(to_nat),definition=opened(negative,boolean.False,boolean.False);
  definition=proof_trans(definition,simplify(get_thm(definition)->f,1,&nz));
  Theorem zero=named_congruence(negative,logic_extract(zero_guard,c));
  zero=logic_eq_transitive(zero,guarded_exact(zero_guard,definition));
  zero=named_congruence(minus,zero);
  Theorem minus_zero=arith_law("int-neg-zero",n,n);
  zero=logic_eq_transitive(zero,logic_from_truth(zero_guard,minus_zero));
  zero=logic_eq_transitive(zero,logic_eq_symmetry(logic_extract(zero_guard,c)));
  Theorem positive=logic_weaken(positive_guard,number),nonzero=logic_extract(positive_guard,neg(c));
  Theorem next=named_congruence(minus,negative_positive(positive,nonzero));
  next=logic_eq_transitive(next,negate_singleton(positive,nonzero));
  Theorem total=logic_from_truth(guard,proof_symm(bool_or_complement(c)));
  return logic_or_cases(total,zero,next);
}
static Theorem negate_negative_schema(Symbol n,Symbol unused,Symbol unused2) {
  (void)unused; (void)unused2;
  return negate_negative_derive_raw(logic_assume(un(nat,n)));
}
static Theorem negate_negative(Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x;
  const ProofRecipe r={.name="arithmetic negation negative natural.v1",.arity=3,.derive=negate_negative_schema};
  Theorem law=proof_recipe_apply(&r,n,Y,Y);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(number,law);
}
static Theorem neg_involution(void) {
  Symbol minus=require_integer_neg(state),i=un(to_int,X),condition=un(nat,i);
  Theorem first=named_congruence(minus,operation_branch(minus,X,true));
  first=logic_eq_transitive(first,negate_negative(logic_assume(condition)));
  Theorem parts=negative_parts(X),number=logic_and_left(parts);
  Theorem nonzero=logic_and_left(logic_and_right(parts)),representation=logic_and_right(logic_and_right(parts));
  Theorem second=named_congruence(minus,operation_branch(minus,X,false));
  second=logic_eq_transitive(second,natural_unary_branch(minus,number));
  second=logic_eq_transitive(second,negative_positive(number,nonzero));
  second=logic_eq_transitive(second,logic_eq_symmetry(representation));
  return both_cases(condition,first,second);
}
static Theorem normalized_unary_raw(Symbol op,Symbol x) {
  Theorem id=exact_arithmetic("to-int-idempotent",x,x);
  Theorem first=opened(op,un(to_int,x),un(to_int,x)),second=opened(op,x,x);
  first=proof_trans(first,simplify(get_thm(first)->f,1,&id));
  return proof_trans(first,proof_symm(second));
}
static Theorem normalized_unary_derive(Symbol op,Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;return normalized_unary_raw(op,x);
}
static Theorem normalized_unary(Symbol op,Symbol x) {
  const ProofRecipe r={.name="arithmetic normalize unary input.v1",.arity=1,.equation=true,
    .parameter=op,.derive_for=normalized_unary_derive};
  Theorem result=proof_recipe_apply(&r,x,Y,Y);
  Symbol input=un(op,un(to_int,x)),output=un(op,x);
  /* Unary metadata may have been established after the recipe was built.
   * Its callers need the current canonical nodes for exact rewriting. */
  if(get_thm(result)->out!=input || get_thm(result)->f!=output) {
    ArithmeticFolds folds;arithmetic_folds_begin(&folds,op);
    result=proof_trans(fol_equal(input,get_thm(result)->out),result);
    result=proof_trans(result,fol_equal(get_thm(result)->f,output));
    arithmetic_folds_end(&folds);
  }
  return result;
}
static Theorem add_zero_left(void) {
  Symbol op=require_integer_add(state),iteration=require_integer_nat_add(state),minus=require_integer_neg(state);
  Symbol absolute=require_integer_abs(state),i=un(to_int,X),condition=un(nat,i);
  prepare_arithmetic("int-nat-add-zero-left");
  Theorem iz=normal_zero(to_int);
  Theorem mz=proof_as_application(arith_law("int-neg-zero",X,X),equality_axioms.Eq,un(minus,boolean.False),boolean.False);
  mz=eq_eliminate(mz);
  Theorem normalized=normalized_unary(absolute,X),rules[]={iz,mz,normalized};
  Theorem definition=opened(op,boolean.False,X);
  definition=proof_trans(definition,simplify(get_thm(definition)->f,3,rules));
  ThmBody choice=app(get_thm(definition)->f,conditional.Ite),branches=app(choice.y,boolean.Pair);
  Theorem first=selected(condition,choice.x,branches.x,branches.y,true);
  Theorem law=arith_law("int-nat-add-zero-left",i,i);
  law=proof_as_application(law,boolean.Impl,condition,eq_value(term(iteration,boolean.False,i),i));
  first=logic_eq_transitive(first,law);
  Theorem parts=negative_parts(X),number=logic_and_left(parts);
  Theorem nonzero=logic_and_left(logic_and_right(parts)),representation=logic_and_right(logic_and_right(parts));
  Symbol guard=neg(condition),n=set_bigunion(i);
  Theorem second=selected(guard,choice.x,branches.x,branches.y,false);
  Theorem value=argument_second(iteration,operation_branch(absolute,X,false),boolean.False);
  law=arith_law("int-nat-add-zero-left",n,n);
  law=proof_as_application(law,boolean.Impl,un(nat,n),eq_value(term(iteration,boolean.False,n),n));
  value=logic_eq_transitive(value,bool_implication_transitive(number,law));
  second=logic_eq_transitive(second,named_congruence(minus,value));
  second=logic_eq_transitive(second,natural_unary_branch(minus,number));
  second=logic_eq_transitive(second,negative_positive(number,nonzero));
  second=logic_eq_transitive(second,logic_eq_symmetry(representation));
  Theorem result=both_cases(condition,first,second);
  return proof_trans(proof_equation(result),proof_congruence(equality_axioms.Eq,proof_symm(definition),proof_refl(i)));
}
static Theorem successor_negative_derive_raw(Theorem number) {
  Symbol guard=get_thm(number)->x,n=app(get_thm(number)->y,nat).x;
  Symbol successor=require_successor(state),next=require_integer_successor(state),negative=require_negative_natural(state);
  Symbol sn=un(successor,n),single=set_singleton(sn);
  Theorem natural_next=set_law("nat-successor",n,n);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  natural_next=proof_as_application(natural_next,boolean.Impl,un(nat,n),un(nat,sn));
  natural_next=bool_implication_transitive(number,natural_next);
  Theorem nonzero=logic_from_truth(guard,align(set_law("successor-nonzero",n,n),neg(eq_value(sn,boolean.False))));
  Theorem represented=negative_positive(natural_next,nonzero);
  Theorem assumptions=bool_implications_conjoin(natural_next,nonzero);
  Theorem isint=bool_implication_transitive(assumptions,negative_singleton(sn));
  Theorem normalized=bool_implication_transitive(isint,normalize_case(to_int,integer,single,true));
  Theorem disjoint=arith_law("negative-nat-disjoint",sn,sn);
  disjoint=proof_as_application(disjoint,boolean.Impl,get_thm(assumptions)->y,neg(un(nat,single)));
  Theorem condition=bool_implication_transitive(assumptions,disjoint),same=named_congruence(nat,normalized);
  condition=logic_eq_rewrite(condition,logic_eq_symmetry(logic_eq_congruence(boolean.Not,same,same)));
  Theorem result=named_congruence(next,represented);
  result=logic_eq_transitive(result,bool_implication_transitive(condition,operation_branch(next,single,false)));
  Theorem unioned=named_congruence(sets.Bigunion,normalized);
  unioned=logic_eq_transitive(unioned,guarded_exact(guard,singleton_union_at(sn)));
  unioned=named_congruence(sets.Bigunion,unioned);
  Theorem predecessor=set_law("nat-successor-union",n,n);
  predecessor=proof_as_application(predecessor,boolean.Impl,un(nat,n),eq_value(set_bigunion(sn),n));
  unioned=logic_eq_transitive(unioned,bool_implication_transitive(number,predecessor));
  return logic_eq_transitive(result,named_congruence(negative,unioned));
}
static Theorem successor_negative_schema(Symbol n,Symbol unused,Symbol unused2) {
  (void)unused; (void)unused2;
  return successor_negative_derive_raw(logic_assume(un(nat,n)));
}
static Theorem successor_negative(Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x;
  const ProofRecipe r={.name="arithmetic successor negative natural.v1",.arity=3,.derive=successor_negative_schema};
  Theorem law=proof_recipe_apply(&r,n,Y,Y);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(number,law);
}
static Theorem successor_number(Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x,succ=require_successor(state);
  Theorem law=set_law("nat-successor",n,n);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(number,proof_as_application(law,boolean.Impl,un(nat,n),un(nat,un(succ,n))));
}
static Theorem previous_negative_raw(Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x,guard=get_thm(number)->x;
  Symbol next=require_integer_successor(state),minus=require_integer_neg(state),prev=require_integer_predecessor(state),negative=require_negative_natural(state);
  Theorem value=named_congruence(next,negate_negative(number));
  value=logic_eq_transitive(value,natural_unary_branch(next,number));
  value=named_congruence(minus,value);
  value=logic_eq_transitive(value,natural_unary_branch(minus,successor_number(number)));
  return logic_eq_transitive(guarded_exact(guard,opened(prev,un(negative,n),un(negative,n))),value);
}
static Theorem previous_negative_schema(Symbol n,Symbol unused,Symbol unused2) {
  (void)unused; (void)unused2;
  return previous_negative_raw(logic_assume(un(nat,n)));
}
static Theorem previous_negative(Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x;
  const ProofRecipe r={.name="arithmetic predecessor negative natural.v1",.arity=3,.derive=previous_negative_schema};
  Theorem law=proof_recipe_apply(&r,n,Y,Y);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(number,law);
}
static Theorem previous_successor_natural(Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x,guard=get_thm(number)->x;
  Symbol next=require_integer_successor(state),minus=require_integer_neg(state),prev=require_integer_predecessor(state);
  Theorem value=named_congruence(minus,natural_unary_branch(next,number));
  value=logic_eq_transitive(value,natural_unary_branch(minus,successor_number(number)));
  value=named_congruence(next,value);
  value=logic_eq_transitive(value,successor_negative(number));
  value=named_congruence(minus,value);
  value=logic_eq_transitive(value,negate_negative(number));
  return logic_eq_transitive(guarded_exact(guard,opened(prev,un(next,n),un(next,n))),value);
}
static Theorem prev_succ(void) {
  prepare_set_theory("nat-predecessor");
  Symbol next=require_integer_successor(state),prev=require_integer_predecessor(state),negative=require_negative_natural(state),succ=require_successor(state);
  Symbol i=un(to_int,X),c=un(nat,i),guard=neg(c),n=set_bigunion(i),p=set_bigunion(n);
  Theorem first=previous_successor_natural(logic_assume(c));
  Theorem parts=negative_parts(X),number=logic_and_left(parts),nonzero=logic_and_left(logic_and_right(parts));
  Theorem representation=logic_and_right(logic_and_right(parts));
  Theorem negative_form=negative_positive(number,nonzero);
  representation=logic_eq_transitive(representation,logic_eq_symmetry(negative_form));
  Theorem predecessor=set_law("nat-predecessor",n,n);
  predecessor=proof_as_application(predecessor,boolean.Impl,and(un(nat,n),neg(eq_value(n,boolean.False))),
    and(un(nat,p),eq_value(un(succ,p),n)));
  predecessor=bool_implication_transitive(bool_implications_conjoin(number,nonzero),predecessor);
  Theorem p_number=logic_and_left(predecessor),pn=logic_and_right(predecessor);
  Theorem second=named_congruence(next,representation);
  second=logic_eq_transitive(second,named_congruence(next,named_congruence(negative,logic_eq_symmetry(pn))));
  second=logic_eq_transitive(second,successor_negative(p_number));
  second=named_congruence(prev,second);
  second=logic_eq_transitive(second,previous_negative(p_number));
  second=logic_eq_transitive(second,named_congruence(negative,pn));
  second=logic_eq_transitive(second,logic_eq_symmetry(representation));
  theory_require(get_thm(second)->x==guard,"negative cancellation guard");
  Theorem result=both_cases(c,first,second);
  Theorem normalized=normalized_unary(next,X);
  normalized=proof_congruence(prev,normalized,normalized);
  return proof_trans(proof_equation(result),proof_congruence(equality_axioms.Eq,normalized,proof_refl(i)));
}
static Theorem build_exact_arithmetic(void *data) {
  const DefinitionChallenge *c=data;
  Theorem law=arith_law(c->name,X,Y);
  ThmBody eq=app(get_thm(law)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(law,equality_axioms.Eq,eq.x,eq.y));
}
static Theorem exact_arithmetic(const char *name,Symbol a,Symbol b) {
  const DefinitionChallenge *c=arithmetic_challenge(name);
  Symbol symbol=definition_require(state,&c->recipe);
  ThmBody d=*get_thm(theory_node(symbol).definition);
  theory_require(d.f==equality_axioms.Eq,"exact arithmetic statement");
  char key[180]; int n=snprintf(key,sizeof(key),"lemma.exact.%s",c->recipe.key);
  theory_require(n>0 && (size_t)n<sizeof(key),"exact arithmetic identifier");
  Theorem law=lemma_require(key,(ThmBody){d.x,d.y,X,Y},build_exact_arithmetic,(void *)c);
  return proof_template_instantiate(law,a,b);
}
static Theorem known_integer_normalized_raw(Symbol value) {
  Theorem law=bool_apply_implication(normalize_case(to_int,integer,value,true),expression_closed(value));
  return eq_eliminate(proof_as_application(law,equality_axioms.Eq,un(to_int,value),value));
}
/* Retain the closure equation itself, so callers need not repeatedly prove
 * integer membership, select the toInt branch and eliminate predicate equality. */
static Theorem known_integer_normalized_derive(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused; return known_integer_normalized_raw(term(op,a,b));
}
static Theorem known_integer_unary_normalized_derive(Symbol op,Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  return known_integer_normalized_raw(un(op,a));
}
static Theorem known_integer_normalized(Symbol value) {
  if (value==boolean.False) return normal_zero(to_int);
  ThmBody h=*get_thm(theory_node(value).definition);
  Symbol ops[]={to_int,to_nat,require_integer_neg(state),require_integer_successor(state),
    require_integer_predecessor(state),require_integer_nat_add(state),require_integer_add(state),
    require_integer_sub(state),require_integer_nat_mul(state),require_integer_mul(state),
    require_integer_min(state),require_integer_max(state)};
  for (size_t j=0;j<sizeof(ops)/sizeof(*ops);++j)
    if (value==ops[j]) { h=app(value,value);break; }
  if (h.f==require_successor(state)) return known_integer_normalized_raw(value);
  /* A diagonal instance needs only one formal argument. In particular, do
   * not turn f(X,X) into bare f before its unary law has been established. */
  bool diagonal=h.x==h.y;
  const ProofRecipe r={.name="arithmetic closed result normalization.v1",.arity=diagonal?1:2,.equation=true,
    .parameter=h.f,.derive_for=diagonal?known_integer_unary_normalized_derive:known_integer_normalized_derive};
  Theorem result=proof_recipe_apply(&r,h.x,h.y,Y);
  /* A recipe can retain an explicit unary application from an earlier
   * definition order.  Promise normalization of the caller's exact node,
   * not merely an equivalent alias of it. */
  Symbol input=un(to_int,value);
  if(get_thm(result)->out!=input)
    result=proof_trans(fol_equal(input,get_thm(result)->out),result);
  if(get_thm(result)->f!=value)
    result=proof_trans(result,fol_equal(get_thm(result)->f,value));
  return result;
}
/* The opposite cancellation follows by conjugating Prev(Succ(x)) with the
 * involution. All normalization is exact equality, without another sign split. */
static Theorem succ_prev(void) {
  Symbol minus=require_integer_neg(state),next=require_integer_successor(state),prev=require_integer_predecessor(state);
  Symbol m=un(minus,X),a=un(next,m),q=un(next,un(minus,a));
  Theorem law=exact_arithmetic("int-prev-succ",m,m);
  law=proof_trans(proof_symm(opened(prev,a,a)),law);
  law=proof_trans(law,known_integer_normalized(m));
  law=proof_congruence(minus,law,law);
  Theorem left=proof_trans(proof_symm(known_integer_normalized(q)),proof_symm(exact_arithmetic("int-neg-involution",q,q)));
  law=proof_trans(proof_trans(left,law),exact_arithmetic("int-neg-involution",X,X));
  Theorem fold=proof_symm(opened(prev,X,X));
  fold=proof_congruence(next,fold,fold);
  return eq_introduce(proof_trans(proof_symm(fold),law));
}
typedef Theorem (*NaturalStep)(Symbol,Theorem,Theorem);
/* Apply weak induction to a body with explicit bvar0/ctxLift binding. The
 * callback receives only guarded theorems for n being natural and P(n). */
static Theorem natural_induction_with_rounding(Symbol predicate,Theorem base,NaturalStep step,Symbol fold_op,bool keep_rounds) {
  Theorem induction=set_law("nat-weak-induction",predicate,predicate);
  ThmBody law=app(get_thm(induction)->f,boolean.Impl),premise=app(law.x,boolean.And);
  ArithmeticFolds scopes; arithmetic_folds_begin(&scopes,fold_op);
  Theorem zero=proof_trans(ite_round_definition(ctx_let(boolean.False,predicate)),fol_evaluate(boolean.False,predicate));
  if(!keep_rounds)zero=proof_trans(zero,remove_rounds(get_thm(zero)->f));
  base=align(base,get_thm(zero)->f);
  base=proof_trans(base,proof_symm(zero));
  Symbol n=fol_witness(premise.y,false);
  Theorem evaluated=fol_evaluate(n,fol_body(premise.y,false));
  Theorem rounded=keep_rounds?proof_refl(get_thm(evaluated)->f):remove_rounds(get_thm(evaluated)->f);
  ThmBody outer=app(get_thm(rounded)->f,boolean.Impl),inner=app(outer.y,boolean.Impl);
  Symbol guard=and(outer.x,inner.x);
  Theorem next=step(n,logic_extract(guard,outer.x),logic_extract(guard,inner.x));
  next=logic_rewrite(next,fol_equal(get_thm(next)->y,inner.y));
  next=logic_from_truth(boolean.True,proof_equation(logic_curry(next)));
  next=logic_rewrite_reverse(next,rounded);
  Theorem all=logic_close(fol_all_intro(premise.y,next));
  Theorem assumptions=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,base),logic_from_truth(boolean.True,all)));
  Theorem result=bool_apply_implication(proof_as_application(induction,boolean.Impl,law.x,law.y),assumptions);
  arithmetic_folds_end(&scopes);
  return result;
}
static Theorem natural_induction(Symbol predicate,Theorem base,NaturalStep step,Symbol fold_op) {
  return natural_induction_with_rounding(predicate,base,step,fold_op,false);
}
Theorem arithmetic_natural_induction_rounded(DefinitionState *s,Symbol predicate,Theorem base,ArithmeticNaturalStep step,Symbol fold_operation) {
  arithmetic_prepare(s);return natural_induction_with_rounding(predicate,base,step,fold_operation,true);
}
Theorem arithmetic_natural_induction(DefinitionState *s,Symbol predicate,Theorem base,ArithmeticNaturalStep step,Symbol fold_operation) {
  arithmetic_prepare(s);return natural_induction(predicate,base,step,fold_operation);
}
#include "prover/arithmetic/intervals.inc"
#include "prover/arithmetic/natural-greatest.inc"
#include "prover/arithmetic/finite-blocks.inc"
#include "linear.h"
#include "prover/arithmetic/finite-sum.inc"

static Theorem natural_add_zero_step(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol op=require_integer_nat_add(state),succ=require_successor(state),next=require_integer_successor(state);
  Symbol guard=get_thm(number)->x;
  Theorem normalized=bool_implication_transitive(number,normalize_case(to_nat,nat,n,true));
  Theorem index=named_congruence(succ,normalized);
  Theorem changing=argument_second(op,index,boolean.False);
  Theorem formula=arith_law("int-nat-add-step",boolean.False,n);
  Theorem fold=proof_symm(opened(op,boolean.False,n));
  formula=proof_trans(formula,simplify(get_thm(formula)->f,1,&fold));
  Theorem result=logic_eq_transitive(logic_eq_symmetry(changing),logic_from_truth(guard,formula));
  result=logic_eq_transitive(result,named_congruence(next,hypothesis));
  return logic_eq_transitive(result,natural_unary_branch(next,number));
}
static Theorem natural_add_zero(void) {
  Symbol op=require_integer_nat_add(state);
  prepare_arithmetic("int-nat-add-step");
  prepare_arithmetic("int-succ-natural");
  Theorem zero=arith_law("int-nat-add-zero",boolean.False,boolean.False);
  Theorem iz=normal_zero(to_int);
  zero=proof_trans(zero,simplify(get_thm(zero)->f,1,&iz));
  Symbol predicate=eq_value(term(op,boolean.False,context.Bvar0),context.Bvar0);
  Theorem all=natural_induction(predicate,zero,natural_add_zero_step,op);
  ArithmeticFolds folds; arithmetic_folds_begin(&folds,op);
  Theorem at=fol_all_eliminate(logic_from_truth(boolean.True,proof_equation(all)),X);
  at=logic_rewrite(at,remove_rounds(get_thm(at)->y));
  at=logic_close(at);
  arithmetic_folds_end(&folds);
  return at;
}
static Theorem normalized_count(Symbol op,Symbol a,Symbol b) {
  Symbol n=un(to_nat,b);
  Theorem id=exact_arithmetic("to-nat-idempotent",b,b);
  Theorem first=opened(op,a,n),second=opened(op,a,b);
  first=proof_trans(first,simplify(get_thm(first)->f,1,&id));
  /* A shared body may also be the folded operator itself. Align that boundary
   * explicitly; a loaded theory need not have the same allocation history. */
  if(get_thm(first)->f!=get_thm(second)->f) {
    FolFold raw;fol_unfold_begin(&raw,op);
    first=proof_trans(first,fol_equal(get_thm(first)->f,get_thm(second)->f));
    fol_fold_end(&raw);
  }
  return proof_trans(first,proof_symm(second));
}
static Theorem natural_add_step_at_raw(Symbol a,Symbol n,Theorem number) {
  Symbol op=require_integer_nat_add(state),succ=require_successor(state);
  Theorem normalized=bool_implication_transitive(number,normalize_case(to_nat,nat,n,true));
  Theorem mapped=argument_second(op,named_congruence(succ,normalized),a);
  Theorem formula=arith_law("int-nat-add-step",a,n);
  Theorem fold=proof_symm(opened(op,a,n));
  formula=proof_trans(formula,simplify(get_thm(formula)->f,1,&fold));
  return logic_eq_transitive(logic_eq_symmetry(mapped),logic_from_truth(get_thm(number)->x,formula));
}
static Theorem natural_add_step_at_schema(Symbol operator,Symbol a,Symbol n,Symbol unused) {
  (void)operator;(void)unused;
  return natural_add_step_at_raw(a,n,logic_assume(un(nat,n)));
}
static Theorem natural_add_step_at(Symbol a,Symbol n,Theorem number) {
  const ProofRecipe r={.name="arithmetic natural addition successor index.v1",.arity=2,.parameter=require_integer_nat_add(state),.derive_for=natural_add_step_at_schema};
  Theorem law=proof_recipe_apply(&r,a,n,Y);
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(number,law);
}
static Theorem add_successor_left_step(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol next=require_integer_successor(state);
  Theorem first=natural_add_step_at(un(next,X),n,number);
  Theorem second=natural_add_step_at(X,n,number);
  first=logic_eq_transitive(first,named_congruence(next,hypothesis));
  return logic_eq_transitive(first,logic_eq_symmetry(named_congruence(next,second)));
}
static Theorem add_successor_left(void) {
  Symbol op=require_integer_nat_add(state),next=require_integer_successor(state),n=un(to_nat,Y);
  prepare_arithmetic("int-nat-add-step");
  prepare_arithmetic("int-succ-closed");
  Theorem number=align(arith_law("to-nat-closed",Y,Y),un(nat,n));
  Theorem first=exact_arithmetic("int-nat-add-zero",un(next,X),un(next,X));
  first=proof_trans(first,known_integer_normalized(un(next,X)));
  Theorem second=exact_arithmetic("int-nat-add-zero",X,X);
  second=proof_congruence(next,second,second);
  Theorem normalization=normalized_unary(next,X);
  if(get_thm(second)->f!=get_thm(normalization)->out) {
    FolFold raw;fol_unfold_begin(&raw,next);
    second=proof_trans(second,fol_equal(get_thm(second)->f,get_thm(normalization)->out));
    fol_fold_end(&raw);
  }
  second=proof_trans(second,normalization);
  if(get_thm(first)->f!=get_thm(second)->f) {
    FolFold raw;fol_unfold_begin(&raw,next);
    first=proof_trans(first,fol_equal(get_thm(first)->f,get_thm(second)->f));
    fol_fold_end(&raw);
  }
  Theorem base=eq_introduce(proof_trans(first,proof_symm(second)));
  Symbol predicate=eq_value(term(op,ctx_lift(un(next,X)),context.Bvar0),un(next,term(op,ctx_lift(X),context.Bvar0)));
  Theorem all=natural_induction(predicate,proof_equation(base),add_successor_left_step,op);
  ArithmeticFolds folds; arithmetic_folds_begin(&folds,op);
  Theorem at=fol_all_eliminate(logic_from_truth(boolean.True,proof_equation(all)),n);
  at=logic_rewrite(at,remove_rounds(get_thm(at)->y));
  at=logic_close(at);
  ThmBody implication=app(get_thm(proof_equation(at))->f,boolean.Impl);
  at=bool_apply_implication(proof_as_application(at,boolean.Impl,implication.x,implication.y),number);
  Theorem left=normalized_count(op,un(next,X),Y),right=normalized_count(op,X,Y);
  right=proof_congruence(next,right,right);
  at=proof_trans(proof_equation(at),proof_congruence(equality_axioms.Eq,left,right));
  arithmetic_folds_end(&folds);
  return at;
}
/* Dependency order: group and multiplication, positive-part/lattice algebra,
 * then order and its applications. Natural-order characterizations are
 * separate consequences; the lattice proofs do not depend on them. */
#include "prover/arithmetic/addition.inc"
#include "prover/arithmetic/group.inc"
#include "prover/arithmetic/multiplication.inc"
#include "prover/arithmetic/group-normalize.inc"
#include "prover/arithmetic/positive-part.inc"
#include "prover/arithmetic/recursion.inc"
#include "prover/arithmetic/parity.inc"
#include "prover/arithmetic/order.inc"
#include "prover/arithmetic/order-translation.inc"
#include "prover/arithmetic/order-signs.inc"
#include "prover/arithmetic/order-multiplication.inc"
#include "prover/arithmetic/numerals.inc"
#include "prover/arithmetic/magnitude.inc"
#include "prover/arithmetic/reflection.inc"

Theorem arithmetic_normalize_inputs(DefinitionState *definitions,Symbol op,Symbol x,Symbol y,bool binary) {
  arithmetic_prepare(definitions);
  if(!binary) return op==to_nat?positive_normalized(x):normalized_unary(op,x);
  Theorem first=normalized_argument(op,x,un(to_int,y),false);
  return proof_trans(first,normalized_argument(op,x,y,true));
}
Theorem arithmetic_difference_as_sum(DefinitionState *definitions,Symbol a,Symbol b) {
  arithmetic_prepare(definitions);
  return difference_as_sum(a,b);
}
Theorem arithmetic_successor_zero(DefinitionState *definitions) {
  arithmetic_prepare(definitions);
  bool second=false;Symbol succ=require_successor(state);
  return lemma_require("lemma.numeral.successor-zero.v1",(ThmBody){un(succ,boolean.False),boolean.True,X,Y},numeral_successor_base,&second);
}
Theorem arithmetic_successor_one(DefinitionState *definitions) {
  arithmetic_prepare(definitions);
  bool second=true;Symbol succ=require_successor(state);
  return lemma_require("lemma.numeral.successor-one.v1",(ThmBody){un(succ,boolean.True),sets.Two,X,Y},numeral_successor_base,&second);
}
Theorem arithmetic_product_exchange(DefinitionState *definitions,Symbol a,Symbol b,Symbol c) {
  arithmetic_prepare(definitions);
  return product_exchange(a,b,c);
}
static Theorem product_shuffle_derive(const Symbol *v) {
  Symbol a=v[0],b=v[1],c=v[2],d=v[3],mul=require_integer_mul(state);
  Theorem t=proof_symm(exact_arithmetic("int-mul-assoc",term(boolean.Pair,term(mul,a,b),c),d));
  t=proof_trans(t,proof_congruence(mul,product_exchange(a,b,c),proof_refl(d)));
  return proof_trans(t,exact_arithmetic("int-mul-assoc",term(boolean.Pair,term(mul,a,c),b),d));
}
Theorem arithmetic_product_shuffle(DefinitionState *definitions,Symbol a,Symbol b,Symbol c,Symbol d) {
  arithmetic_prepare(definitions);
  const ProofRecipe recipe={.name="integer four factor shuffle.v1",.arity=4,.equation=true,.derive_many=product_shuffle_derive};
  Symbol args[]={a,b,c,d};return proof_recipe_apply_many(&recipe,args);
}
Theorem arithmetic_product_distribute_right(DefinitionState *definitions,Symbol a,Symbol b,Symbol c) {
  arithmetic_prepare(definitions);
  return exact_arithmetic("int-mul-add-left",term(boolean.Pair,a,b),c);
}
Theorem arithmetic_product_normalized(DefinitionState *definitions,Symbol a,Symbol b) {
  arithmetic_prepare(definitions);
  return known_integer_normalized(term(require_integer_mul(state),a,b));
}

static Theorem product_add_zero_derive(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol product=term(require_integer_mul(state),a,b);
  return proof_trans(exact_arithmetic("int-add-zero-right",product,product),known_integer_normalized(product));
}
Theorem arithmetic_product_add_zero(DefinitionState *definitions,Symbol a,Symbol b) {
  arithmetic_prepare(definitions);
  static const ProofRecipe r={.name="integer product plus zero.v1",.arity=2,.equation=true,.derive=product_add_zero_derive};
  return proof_recipe_apply(&r,a,b,Y);
}

Theorem arithmetic_congruence_first(DefinitionState *definitions,Symbol operation,Theorem equality,Symbol fixed) {
  arithmetic_prepare(definitions);
  return argument_first(operation,equality,fixed);
}
Theorem arithmetic_equal(DefinitionState *definitions,Symbol first,Symbol second,Symbol operation) {
  arithmetic_prepare(definitions);
  ArithmeticFolds folds;arithmetic_folds_begin(&folds,operation);
  Theorem result=fol_equal(first,second);
  arithmetic_folds_end(&folds);
  return result;
}
Theorem arithmetic_evaluate(DefinitionState *definitions,Symbol witness,Symbol body,Symbol operation) {
  arithmetic_prepare(definitions);
  ArithmeticFolds folds;arithmetic_folds_begin(&folds,operation);
  Theorem result=fol_evaluate(witness,body);
  arithmetic_folds_end(&folds);
  return result;
}
Theorem arithmetic_exists_eliminate(DefinitionState *definitions,Theorem guarded,Symbol operation) {
  arithmetic_prepare(definitions);
  ArithmeticFolds folds;arithmetic_folds_begin(&folds,operation);
  Theorem result=fol_exists_eliminate(guarded);
  arithmetic_folds_end(&folds);
  return result;
}
Theorem arithmetic_exists_intro(DefinitionState *definitions,Symbol quantified,Symbol witness,Theorem at_witness,Symbol operation) {
  arithmetic_prepare(definitions);
  ArithmeticFolds folds;arithmetic_folds_begin(&folds,operation);
  Theorem result=fol_exists_intro(quantified,witness,at_witness);
  arithmetic_folds_end(&folds);
  return result;
}

static Theorem ordered_ring_part(const char *const *names,size_t count) {
  if (count==1) return proof_equation(require_arithmetic_theorem(state,arithmetic_challenge(names[0])));
  size_t half=count/2;
  Theorem a=ordered_ring_part(names,half),b=ordered_ring_part(names+half,count-half);
  return proof_trans(proof_symm(bool_and_idempotent(boolean.True)),proof_congruence(boolean.And,a,b));
}
static Theorem ordered_ring(void) {
  size_t count;const char *const *names=arithmetic_ordered_ring_laws(&count);
  return ordered_ring_part(names,count);
}
static Theorem derive(const char *name) {
  if (!strncmp(name,"integer-finite-sum-",19))return integer_finite_sum_proof(name);
  if (!strcmp(name,"nat-parity-zero")) return parity_zero();
  if (!strcmp(name,"nat-parity-normalize")) return parity_normalize();
  if (!strcmp(name,"nat-parity-step")) return parity_step();
  if (!strcmp(name,"nat-parity-two-steps")) return parity_two_steps();
  if (!strcmp(name,"nat-parity-add")) return parity_add();
  if (!strcmp(name,"nat-parity-rounded")) return parity_rounded();
  if (!strcmp(name,"int-add-cancel-left")) return addition_cancel_left();
  if (!strcmp(name,"natural-add-remainder")) return natural_add_remainder();
  if (!strcmp(name,"natural-add-membership")) return natural_add_membership();
  if (!strcmp(name,"natural-shift-properties")) return natural_shift_properties();
  if (!strcmp(name,"natural-add-interval")) return natural_add_interval();
  if (!strcmp(name,"int-mul-comm")) return multiplication_commutative();
  if (!strcmp(name,"int-mul-assoc")) return multiplication_associative();
  if (!strcmp(name,"int-distributive")) return eq_introduce(product_distribute(boolean.P0,boolean.P1,Y));
  if (!strcmp(name,"int-mul-zero-left")) return multiplication_zero_left();
  if (!strcmp(name,"int-mul-succ-left")) return multiplication_successor_left();
  if (!strcmp(name,"int-mul-succ-right")) return multiplication_successor_right();
  if (!strcmp(name,"int-mul-prev-left")) return multiplication_predecessor(false);
  if (!strcmp(name,"int-mul-prev-right")) return multiplication_predecessor(true);
  if (!strcmp(name,"nat-recursion-congruence")) return recursion_congruence();
  if (!strcmp(name,"nat-recursion-constant")) return recursion_constant();
  if (!strcmp(name,"nat-recursion-fixed-point")) return recursion_fixed_point();
  if (!strcmp(name,"nat-recursion-split")) return recursion_split();
  if (!strcmp(name,"nat-recursion-head")) return recursion_head();
  if (!strcmp(name,"nat-recursion-normalized-step")) return eq_introduce(normalized_recursion(boolean.P0,boolean.P1,Y));
  if (!strcmp(name,"int-mul-one-left")) return multiplication_one_left();
  if (!strcmp(name,"int-nat-mul-one-left")) return natural_mul_one();
  if (!strcmp(name,"int-mul-natural")) return mul_natural(X,logic_assume(un(nat,Y)));
  if (!strcmp(name,"int-mul-negative")) return mul_negative(X,logic_assume(un(nat,Y)));
  if (!strcmp(name,"int-mul-neg-left")) return multiplication_negative();
  if (!strcmp(name,"int-mul-add-left")) return multiplication_sum_left();
  if (!strcmp(name,"int-nat-mul-neg-left")) return natural_mul_negative();
  if (!strcmp(name,"int-nat-mul-add-left")) return natural_mul_sum();
  if (!strcmp(name,"int-neg-add")) return negate_sum();
  if (!strcmp(name,"int-mul-one")) return multiplication_one();
  if (!strcmp(name,"int-add-neg")) return addition_inverse();
  if (!strcmp(name,"int-add-assoc")) return addition_associative();
  if (!strcmp(name,"int-add-comm")) return addition_commutative();
  if (!strcmp(name,"int-add-prev-left")) return signed_add_predecessor(false);
  if (!strcmp(name,"int-add-prev-right")) return signed_add_predecessor(true);
  if (!strcmp(name,"int-add-succ-right")) return signed_add_successor_right();
  if (!strcmp(name,"int-add-natural")) return add_natural(X,logic_assume(un(nat,Y)));
  if (!strcmp(name,"int-add-negative")) return add_negative(X,logic_assume(un(nat,Y)));
  if (!strcmp(name,"int-add-succ-left")) return signed_add_successor_left();
  if (!strcmp(name,"int-neg-succ")) return negate_successor();
  if (!strcmp(name,"int-neg-prev")) return negate_predecessor();
  if (!strcmp(name,"int-nat-add-prev-left")) return add_predecessor_left();
  if (!strcmp(name,"int-nat-add-succ-left")) return add_successor_left();
  if (!strcmp(name,"int-succ-prev")) return succ_prev();
  if (!strcmp(name,"int-prev-succ")) return prev_succ();
  if (!strcmp(name,"int-succ-negative")) return successor_negative(logic_assume(un(nat,X)));
  if (!strcmp(name,"int-add-zero-left")) return add_zero_left();
  if (!strcmp(name,"int-neg-involution")) return neg_involution();
  if (!strcmp(name,"int-nat-add-zero-left")) return natural_add_zero();
  if (!strcmp(name,"int-succ-natural")) return natural_unary_branch(require_integer_successor(state),logic_assume(un(nat,X)));
  if (!strcmp(name,"int-neg-natural")) return natural_unary_branch(require_integer_neg(state),logic_assume(un(nat,X)));
  if (!strcmp(name,"int-nat-add-closed")) return iteration_closed(require_integer_nat_add(state),"int-nat-add-zero","int-nat-add-step","int-succ-closed");
  if (!strcmp(name,"int-nat-mul-closed")) return iteration_closed(require_integer_nat_mul(state),"int-nat-mul-zero","int-nat-mul-step","int-add-closed");
  if (!strcmp(name,"int-pow-closed")) return iteration_closed(require_integer_pow(state),"int-pow-zero","int-pow-step","int-mul-closed");
  if (!strcmp(name,"int-add-closed")) return binary_closed(require_integer_add(state));
  if (!strcmp(name,"int-sub-closed")) return binary_closed(require_integer_sub(state));
  if (!strcmp(name,"int-mul-closed")) return binary_closed(require_integer_mul(state));
  if (!strcmp(name,"int-add-zero-right")) return arithmetic_zero(false);
  if (!strcmp(name,"int-mul-zero")) return arithmetic_zero(true);
  if (!strcmp(name,"int-less-natural")) { Symbol g=and(un(nat,X),un(nat,Y)); return signed_natural_comparison(logic_extract(g,un(nat,X)),logic_extract(g,un(nat,Y)),false,false); }
  if (!strcmp(name,"int-less-negative-negative")) { Symbol g=and(un(nat,X),un(nat,Y)); return signed_natural_comparison(logic_extract(g,un(nat,X)),logic_extract(g,un(nat,Y)),true,true); }
  if (!strcmp(name,"int-less-natural-negative")) { Symbol g=and(un(nat,X),un(nat,Y)); return signed_natural_comparison(logic_extract(g,un(nat,X)),logic_extract(g,un(nat,Y)),false,true); }
  if (!strcmp(name,"int-less-negative-natural")) { Symbol g=and(un(nat,X),un(nat,Y)); return signed_natural_comparison(logic_extract(g,un(nat,X)),logic_extract(g,un(nat,Y)),true,false); }
  if (!strcmp(name,"int-less-negate")) return less_negate();
  if (!strcmp(name,"int-min-translate")) return minimum_translate();
  if (!strcmp(name,"int-max-translate")) return maximum_translate();
  if (!strcmp(name,"int-min-negate")) return eq_introduce(minimum_negated(X,Y));
  if (!strcmp(name,"int-max-negate")) return eq_introduce(maximum_negated(X,Y));
  if (!strcmp(name,"int-less-translate")) return less_translate();
  if (!strcmp(name,"int-less-successor")) return less_successor();
  if (!strcmp(name,"int-positive-part-decomposition")) return eq_introduce(positive_decomposition(X));
  if (!strcmp(name,"int-positive-part-mul")) return eq_introduce(positive_product(X,Y));
  if (!strcmp(name,"int-positive-part-add")) return eq_introduce(positive_add(X,Y));
  if (!strcmp(name,"int-positive-part-normalize")) return eq_introduce(positive_normalized(X));
  if (!strcmp(name,"int-add-neg-left")) return eq_introduce(proof_trans(sum_commute(un(require_integer_neg(state),X),X),exact_arithmetic("int-add-neg",X,X)));
  if (!strcmp(name,"int-le-total")) return nonstrict_total();
  if (!strcmp(name,"int-le-antisymmetric")) return nonstrict_antisymmetric();
  if (!strcmp(name,"int-le-translate")) return nonstrict_translate(false);
  if (!strcmp(name,"int-le-translate-left")) return nonstrict_translate(true);
  if (!strcmp(name,"ordered-ring")) return ordered_ring();
  if (!strcmp(name,"int-nonnegative-natural")) return nonnegative_natural();
  if (!strcmp(name,"int-not-less-mul-nonnegative")) return mul_nonnegative_monotone(false);
  if (!strcmp(name,"int-not-less-mul-nonnegative-left")) return mul_nonnegative_monotone(true);
  if (!strcmp(name,"int-less-mul-positive")) return mul_positive_monotone(false);
  if (!strcmp(name,"int-less-mul-positive-left")) return mul_positive_monotone(true);
  if (!strcmp(name,"int-mul-cancel-positive")) return mul_cancel_positive();
  if (!strcmp(name,"int-positive-mul")) return positive_mul();
  if (!strcmp(name,"int-positive-natural-mul-successor")) return positive_natural_mul();
  if (!strcmp(name,"int-positive-natural")) return positive_natural();
  if (!strcmp(name,"int-max-zero-natural")) return max_zero_natural();
  if (!strcmp(name,"int-mul-natural-monotone")) return natural_mul_monotone();
  if (!strcmp(name,"int-min-mul-nonnegative")) return min_mul_nonnegative();
  if (!strcmp(name,"int-less-zero-one")) return less_zero_one();
  if (!strcmp(name,"int-not-less-transitive")) return not_less_transitive();
  if (!strcmp(name,"int-min-assoc")) return minimum_associative();
  if (!strcmp(name,"int-max-assoc")) return maximum_associative();
  if (!strcmp(name,"int-less-transitive")) return less_transitive();
  if (!strcmp(name,"int-min-comm")) return minimum_commutative();
  if (!strcmp(name,"int-max-comm")) return maximum_commutative();
  if (!strcmp(name,"int-less-comparison")) return less_comparison();
  if (!strcmp(name,"int-less-asymmetric")) return less_asymmetric();
  if (!strcmp(name,"int-less-irreflexive")) return less_irreflexive();
  if (!strcmp(name,"int-min-absorption")) return minimum_absorption();
  if (!strcmp(name,"int-max-absorption")) return maximum_absorption();
  if (!strcmp(name,"int-min-closed")) return binary_closed(require_integer_min(state));
  if (!strcmp(name,"int-max-closed")) return binary_closed(require_integer_max(state));
  if (!strcmp(name,"int-neg-closed") || !strcmp(name,"int-abs-natural") || !strcmp(name,"int-succ-closed")) return int_unary_closed(name);
  if (!strcmp(name,"int-prev-closed")) return prev_closed();
  if (!strcmp(name,"negative-nat-closed")) return negative_closed();
  if (!strcmp(name,"negative-nat-disjoint")) return negative_disjoint();
  if (!strcmp(name,"int-nat-mul-step")) return recursion_step(require_integer_nat_mul(state),require_integer_add(state));
  if (!strcmp(name,"int-pow-step")) return recursion_step(require_integer_pow(state),require_integer_mul(state));
  if (!strcmp(name,"int-nat-add-step")) return recursion_step(require_integer_nat_add(state),require_integer_successor(state));
  if (!strcmp(name,"int-neg-zero")) return neg_zero();
  if (!strcmp(name,"int-nat-add-zero")) return recursion_zero(require_integer_nat_add(state),X);
  if (!strcmp(name,"natural-product-position"))return natural_product_position();
  if (!strcmp(name,"int-nat-mul-zero")) return recursion_zero(require_integer_nat_mul(state),X);
  if (!strcmp(name,"int-pow-zero")) return recursion_zero(require_integer_pow(state),X);
  if (!strcmp(name,"int-min-idempotent")) return minimum_idempotent();
  if (!strcmp(name,"int-max-idempotent")) return maximum_idempotent();
  if (!strcmp(name,"int-natural")) return int_natural_at(X);
  if (!strcmp(name,"int-zero")) return int_zero();
  if (!strcmp(name,"to-nat-identity")) return normalize_case(to_nat,nat,X,true);
  if (!strcmp(name,"to-nat-default")) return normalize_case(to_nat,nat,X,false);
  if (!strcmp(name,"to-nat-member-natural")) return to_nat_member_natural();
  if (!strcmp(name,"natural-bounded-greatest")) return natural_bounded_greatest();
  if (!strcmp(name,"to-nat-closed")) return closed(to_nat,nat,nat_zero());
  if (!strcmp(name,"to-nat-idempotent")) return idempotent(to_nat,nat,"to-nat-closed");
  if (!strcmp(name,"to-int-identity")) return normalize_case(to_int,integer,X,true);
  if (!strcmp(name,"to-int-default")) return normalize_case(to_int,integer,X,false);
  if (!strcmp(name,"to-int-closed")) return closed(to_int,integer,int_zero());
  if (!strcmp(name,"to-int-idempotent")) return idempotent(to_int,integer,"to-int-closed");
  theory_require(false,"arithmetic derivation"); return 0;
}
bool arithmetic_proof_available(const DefinitionChallenge *c) {
  static const char *completed[]={
    "nat-parity-zero", "nat-parity-normalize", "nat-parity-step", "nat-parity-two-steps", "nat-parity-rounded", "nat-parity-add",
    "int-add-cancel-left",
    "natural-add-remainder",
    "natural-add-membership",
    "natural-add-interval",
    "natural-shift-properties",
    "int-positive-part-mul",
    "int-positive-part-add",
    "int-positive-part-normalize",
    "int-positive-part-decomposition",
    "int-add-neg-left",
    "int-le-total",
    "int-le-antisymmetric",
    "int-le-translate",
    "int-le-translate-left",

    "ordered-ring",
    "int-nonnegative-natural",
    "int-not-less-mul-nonnegative",
    "int-not-less-mul-nonnegative-left",
    "int-less-mul-positive",
    "int-less-mul-positive-left",
    "int-mul-cancel-positive",
    "int-positive-mul",
    "int-positive-natural-mul-successor",
    "int-positive-natural",
    "int-max-zero-natural",
    "int-mul-natural-monotone",
    "int-min-mul-nonnegative",
    "int-less-negate",
    "int-min-translate",
    "int-max-translate",
    "int-min-negate",
    "int-max-negate",
    "int-less-translate",
    "int-less-successor",
    "int-less-natural",
    "int-less-negative-negative",
    "int-less-natural-negative",
    "int-less-negative-natural",

    "int-less-zero-one",
    "int-not-less-transitive",
    "int-min-assoc",
    "int-max-assoc",
    "int-less-transitive",
    "int-min-comm",
    "int-max-comm",
    "int-less-comparison",
    "int-less-asymmetric",
    "int-less-irreflexive",
    "int-min-absorption",
    "int-max-absorption",
    "int-mul-comm",
    "int-mul-assoc",
    "int-distributive",
    "int-mul-zero-left",
    "int-mul-succ-left",
    "int-mul-succ-right",
    "int-mul-prev-left",
    "int-mul-prev-right",
    "to-nat-closed",
    "to-nat-identity",
    "to-nat-default",
    "to-nat-member-natural",
    "natural-bounded-greatest",
    "to-nat-idempotent",
    "int-zero",
    "int-natural",
    "negative-nat-closed",
    "negative-nat-disjoint",
    "to-int-closed",
    "to-int-identity",
    "to-int-default",
    "to-int-idempotent",
    "int-neg-closed",
    "int-neg-zero",
    "int-neg-involution",
    "int-neg-succ",
    "int-neg-prev",
    "int-nat-add-prev-left",
    "int-abs-natural",
    "int-succ-closed",
    "int-succ-natural",
    "int-succ-negative",
    "int-neg-natural",
    "int-prev-closed",
    "int-prev-succ",
    "int-succ-prev",
    "int-nat-add-zero",
    "int-nat-add-zero-left",
    "int-nat-add-succ-left",
    "int-add-succ-left",
    "int-add-succ-right",
    "int-add-prev-left",
    "int-add-prev-right",
    "int-add-comm",
    "int-add-assoc",
    "int-add-neg",
    "int-add-natural",
    "int-add-negative",
    "int-nat-add-closed",
    "int-nat-mul-closed",
    "int-pow-closed",
    "int-add-closed",
    "int-sub-closed",
    "int-mul-closed",
    "int-nat-add-step",
    "int-add-zero-right",
    "int-add-zero-left",
    "integer-finite-sum-zero",
    "integer-finite-sum-step",
    "integer-finite-sum-constant",
    "integer-finite-sum-constant-zero",
    "integer-finite-sum-closed",
    "integer-finite-sum-add",
    "integer-finite-sum-scale",
    "integer-finite-sum-congruence",
    "integer-finite-sum-delta",
    "integer-finite-sum-interchange",
    "integer-finite-sum-reindex",
    "integer-finite-sum-injection",
    "integer-finite-sum-groups",
    "integer-finite-sum-transfers",
    "integer-finite-sum-monotone",
    "natural-product-position",
    "int-nat-mul-zero",
    "int-nat-mul-step",
    "int-pow-step",
    "int-mul-zero",
    "int-mul-one",
    "int-neg-add",
    "int-nat-mul-neg-left",
    "int-nat-mul-add-left",
    "int-mul-neg-left",
    "int-mul-add-left",
    "int-mul-one-left",
    "int-nat-mul-one-left",
    "int-mul-natural",
    "int-mul-negative",
    "nat-recursion-congruence",
    "nat-recursion-constant",
    "nat-recursion-fixed-point",
    "nat-recursion-split",
    "nat-recursion-head",
    "nat-recursion-normalized-step",
    "int-pow-zero",
    "int-min-closed",
    "int-min-idempotent",
    "int-max-closed",
    "int-max-idempotent",
  };
  if (!c) return false;
  for (size_t i=0;i<sizeof(completed)/sizeof(*completed);++i)
    if (!strcmp(c->name,completed[i])) return true;
  return false;
}
typedef struct { DefinitionState *state; const DefinitionChallenge *challenge; Symbol symbol; } Request;
static Theorem build(void *data) {
  Request *r=data;arithmetic_prepare(r->state);
  proof_profile_enter(r->challenge->name);
  Theorem proof=proof_equation(derive(r->challenge->name));
  bool interval=!strcmp(r->challenge->name,"natural-shift-properties")||!strcmp(r->challenge->name,"natural-add-remainder")||!strcmp(r->challenge->name,"natural-add-interval")||!strcmp(r->challenge->name,"natural-add-membership");
  ArithmeticFolds interval_scopes;FolFold interval_disjoint;
  if(interval){arithmetic_folds_begin(&interval_scopes,require_integer_add(state));fol_fold_begin(&interval_disjoint,sets.Disjoint);}
  Theorem statement=opened(r->symbol,X,Y);
  proof=proof_trans(proof,fol_equal(get_thm(proof)->f,get_thm(statement)->f));
  proof=proof_trans(proof,proof_symm(statement));
  if(interval){fol_fold_end(&interval_disjoint);arithmetic_folds_end(&interval_scopes);}
  proof_profile_leave();
  return proof;
}
Theorem require_arithmetic_theorem(DefinitionState *s,const DefinitionChallenge *c) {
  theory_require(arithmetic_proof_available(c),"arithmetic proof not implemented");
  Request r={s,c,definition_require(s,&c->recipe)};
  char key[160]; int n=snprintf(key,sizeof(key),"theorem.arithmetic.%s.%s",c->name,strrchr(c->recipe.key,'.')+1);
  theory_require(n>0 && (size_t)n<sizeof(key),"arithmetic theorem identifier");
  return lemma_require(key,(ThmBody){boolean.True,r.symbol,X,Y},build,&r);
}

/* Positive-part identities used when transporting arithmetic to fractions. */
Theorem arithmetic_positive_sum(DefinitionState *definitions,Symbol x,Symbol y) {
  arithmetic_prepare(definitions);
  Theorem a=logic_from_truth(boolean.True,align(arith_law("to-nat-closed",x,x),un(nat,un(to_nat,x))));
  Theorem b=logic_from_truth(boolean.True,align(arith_law("to-nat-closed",y,y),un(nat,un(to_nat,y))));
  return positive_exact(logic_close(positive_fixed(natural_sum(a,b))));
}
static Theorem positive_disjoint_derive(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol mul=require_integer_mul(state),minus=require_integer_neg(state);
  Symbol px=un(to_nat,x),nx=un(minus,x),pn=un(to_nat,nx),i=un(to_int,x),c=un(nat,i);
  Theorem z=natural_negative_part(logic_assume(c));
  Theorem normalized=normalized_unary(minus,x);
  normalized=proof_congruence(to_nat,normalized,normalized);
  z=logic_eq_transitive(guarded_exact(c,proof_symm(normalized)),z);
  Theorem yes=argument_second(mul,z,px);
  yes=logic_eq_transitive(yes,guarded_exact(c,exact_arithmetic("int-mul-zero",px,px)));
  Theorem no=argument_first(mul,positive_branch(x,logic_assume(neg(c)),true),pn);
  no=logic_eq_transitive(no,guarded_exact(neg(c),exact_arithmetic("int-mul-zero-left",pn,pn)));
  return positive_exact(both_cases(c,yes,no));
}
Theorem arithmetic_positive_disjoint(DefinitionState *definitions,Symbol x) {
  arithmetic_prepare(definitions);
  static const ProofRecipe recipe={.library=true,.name="integer positive parts disjoint.v1",.arity=1,.equation=true,.derive=positive_disjoint_derive};
  proof_recipe_library_template(&recipe);
  return proof_recipe_apply(&recipe,x,Y,Y);
}
Theorem arithmetic_minimum_positive_scale(DefinitionState *definitions,Symbol a,Symbol b,Symbol c) {
  arithmetic_prepare(definitions);
  return minimum_product(a,b,c);
}
Theorem arithmetic_minimum_cases(DefinitionState *definitions,Symbol a,Symbol b) {
  arithmetic_prepare(definitions);
  return minimum_total(a,b);
}


/* Endpoint selection is a consequence of the lattice laws, not a second
 * definition of order. Keep the case split here, outside range consumers. */
static Theorem maximum_endpoint_law(const char *name,Symbol a,Symbol b) {
  Symbol max=require_integer_max(state),min=require_integer_min(state);
  bool comm=!strcmp(name,"int-max-comm");
  Theorem t=exact_arithmetic(name,a,b);
  Symbol left=term(max,a,comm?b:term(min,a,b)),right=comm?term(max,b,a):un(to_int,a);
  t=proof_trans(fol_equal(left,get_thm(t)->out),t);
  return proof_trans(t,fol_equal(get_thm(t)->f,right));
}
static Theorem maximum_normalized_second(Symbol a,Symbol b) {
  Symbol max=require_integer_max(state),min=require_integer_min(state),minus=require_integer_neg(state);
  Theorem t=opened(max,a,un(to_int,b));
  Theorem inside=proof_congruence(min,proof_refl(un(minus,a)),normalized_unary(minus,b));
  Theorem rewrite=negate_equation(inside);
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(rewrite)->out));
  t=proof_trans(t,rewrite);
  Theorem right=opened(max,a,b);
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(right)->f));
  return proof_trans(t,proof_symm(right));
}
static Theorem extremum_selection_derive(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol min=require_integer_min(state),max=require_integer_max(state);
  Symbol c=term(require_integer_less(state),a,b),nc=neg(c);
  Symbol na=un(to_int,a),nb=un(to_int,b);
  Theorem yes=minimum_selected(a,b,logic_assume(c),true);
  Theorem no=minimum_selected(a,b,logic_assume(nc),false);
  if(op==max) {
    /* max(b,min(b,a))=N(b), and max(a,min(a,b))=N(a). */
    Theorem comm=minimum_law("int-min-comm",b,a);
    Theorem inner=logic_eq_transitive(guarded_exact(c,comm),yes);
    Theorem first=argument_second(max,inner,b);
    first=logic_eq_transitive(first,guarded_exact(c,maximum_normalized_second(b,a)));
    first=logic_eq_transitive(first,guarded_exact(c,maximum_endpoint_law("int-max-comm",b,a)));
    yes=logic_eq_transitive(logic_eq_symmetry(first),guarded_exact(c,maximum_endpoint_law("int-max-absorption",b,a)));
    Theorem second=argument_second(max,no,a);
    second=logic_eq_transitive(second,guarded_exact(nc,maximum_normalized_second(a,b)));
    no=logic_eq_transitive(logic_eq_symmetry(second),guarded_exact(nc,maximum_endpoint_law("int-max-absorption",a,b)));
  } else theory_require(op==min,"integer extremum selection operation");
  Symbol left=op==min?na:nb,right=op==min?nb:na;
  yes=logic_eq_transitive(yes,logic_eq_symmetry(selected(c,c,left,right,true)));
  no=logic_eq_transitive(no,logic_eq_symmetry(selected(nc,c,left,right,false)));
  return positive_exact(both_cases(c,yes,no));
}
Theorem arithmetic_extremum_selection(DefinitionState *definitions,Symbol a,Symbol b,bool maximum) {
  arithmetic_prepare(definitions);
  const ProofRecipe recipe={.library=true,.name="integer extremum selection.v1",.arity=2,.equation=true,
    .parameter=maximum?require_integer_max(state):require_integer_min(state),.derive_for=extremum_selection_derive};
  return proof_recipe_apply(&recipe,a,b,Y);
}


static Theorem natural_extremum_selection_derive(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol x=un(to_nat,a),y=un(to_nat,b);
  Theorem nx=logic_from_truth(boolean.True,align(arith_law("to-nat-closed",a,a),un(nat,x)));
  Theorem ny=logic_from_truth(boolean.True,align(arith_law("to-nat-closed",b,b),un(nat,y)));
  Theorem comparison=positive_exact(logic_close(natural_less_comparison(nx,ny)));
  Theorem ix=known_integer_normalized(x),iy=known_integer_normalized(y);
  Theorem t=arithmetic_extremum_selection(state,x,y,op==require_integer_max(state));
  Theorem rewrite=ite_rewrite(comparison,op==require_integer_min(state)?ix:iy,
                                        op==require_integer_min(state)?iy:ix);
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(rewrite)->out));
  return proof_trans(t,rewrite);
}
Theorem arithmetic_natural_extremum_selection(DefinitionState *definitions,Symbol a,Symbol b,bool maximum) {
  arithmetic_prepare(definitions);
  const ProofRecipe recipe={.library=true,.name="natural extremum membership selection.v1",.arity=2,.equation=true,
    .parameter=maximum?require_integer_max(state):require_integer_min(state),.derive_for=natural_extremum_selection_derive};
  return proof_recipe_apply(&recipe,a,b,Y);
}

#include "linear.h"
#include "linear.inc"
#include "linear-chain.inc"
