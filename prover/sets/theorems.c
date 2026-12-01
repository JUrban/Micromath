#include <string.h>
#include "prover/sets/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/core/load-axioms.h"
#include "prover/core/library.h"
#include "prover/core/setup.h"
#include "prover/logic/fol.h"
#include "prover/sets/context.h"
#include "prover/sets/algebra.h"
#include "prover/core/profile.h"
#include "prover/core/recipes.h"
#include "prover/sets/graphs.h"

static Symbol folded_natural;
static bool opening_named;
static Theorem named_natural_app(Symbol x, Symbol y);

/* Translate the minimal definition builder's applications into the prover's
 * normalization conventions. Every translation is a kernel substitution.
 * Keep the standard set operations available to the existing proving tools. */
static bool atomic(Symbol s) {
  Symbol ops[]={boolean.Not,boolean.And,boolean.Or,boolean.Impl,boolean.True,boolean.False,
    boolean.Pair,boolean.P0,boolean.P1,context.Id,context.Comp,context.Let,context.Bvar0,context.Tail,context.Lift,
    conditional.Ite,conditional.RoundBool,equality_axioms.Eq,quantifiers.Choice,quantifiers.Exists,
    quantifiers.All,quantifiers.ExistsAnd,quantifiers.AllImpl,sets.In,sets.Upair,sets.Iunion,sets.Powerset,
    sets.Subset,sets.Singleton,sets.Bigunion,sets.Image,sets.Union2,sets.Two,sets.CartProd};
  if (s<=Y || prover_library_constructor(s)) return true;
  for (size_t i=0;i<sizeof(ops)/sizeof(*ops);++i) if (s==ops[i]) return true;
  return false;
}
static Theorem normalize_at(Symbol s, Symbol x, Symbol y) {
  if (folded_natural && s==folded_natural && !opening_named) return named_natural_app(x,y);
  if (atomic(s)) return proof_app(s,x,y);
  ScratchMark mark=theory_scratch_mark();
  Theorem d=theory_node(s).definition;
  theory_require(d!=0,"library definition");
  ThmBody h=*get_thm(d);
  Theorem a=normalize_at(h.x,x,y), b=h.x==h.y ? a : normalize_at(h.y,x,y);
  Theorem applied=atomic(h.f) ? proof_app(h.f,get_thm(a)->out,get_thm(b)->out) :
    normalize_at(h.f,get_thm(a)->out,get_thm(b)->out);
  Theorem result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(d,a,b,applied,result),"library definition normalization");
  Symbol out=get_thm(result)->out, values=term(boolean.Pair,boolean.True,boolean.False);
  Theorem outer=theory_node(out).definition;
  if (outer && get_thm(outer)->f==conditional.Ite && get_thm(outer)->y==values) {
    Theorem inner=theory_node(get_thm(outer)->x).definition;
    if (inner && get_thm(inner)->f==conditional.Ite && get_thm(inner)->y==values) {
      Theorem reduce=ite_round_idempotent(get_thm(inner)->x);
      result=proof_as_application(proof_trans(proof_symm(reduce),proof_equation(result)),s,x,y);
    }
  }
  return theory_scratch_return(mark,result);
}
Theorem set_theory_definition(Symbol operation,Symbol x,Symbol y) {
  return proof_equation_symm(normalize_at(operation,x,y));
}
static Symbol and(Symbol a, Symbol b) { return term(boolean.And,a,b); }
static Symbol transitive(Symbol a) { return set_subset(set_bigunion(a),a); }
static Symbol all_in(Symbol a, Symbol body) {
  return quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),body);
}
static Symbol ordinal(Symbol a) {
  return and(transitive(a),all_in(a,transitive(context.Bvar0)));
}
static Symbol successor(Symbol a) { return set_union2(a,set_singleton(a)); }

static DefinitionState *active_definitions;
static bool prepared;
static Theorem normalize_truth(Theorem);
static Theorem property(const char *name, Symbol a, Symbol b) {
  const SetTheoryChallenge *c=set_theory_challenge(name);
  Theorem t=require_set_theory_theorem(active_definitions,c);
  return normalize_truth(proof_instantiate(t,a,b));
}

static Theorem successor_membership(void) {
  Theorem result=set_union2_membership(Y,X,set_singleton(X));
  result=proof_trans(result,proof_congruence(boolean.Or,proof_refl(set_in(Y,X)),set_singleton_membership(Y,X)));
  return eq_introduce(result);
}

static Symbol closure_predicate(Symbol a) {
  Symbol cover=and(set_subset(ctx_lift(ctx_lift(a)),context.Bvar0),transitive(context.Bvar0));
  return quant_all_implies(cover,set_in(ctx_bvar(1),context.Bvar0));
}
static Symbol cover(Symbol a) {
  return quant_choice(and(set_subset(ctx_lift(a),context.Bvar0),transitive(context.Bvar0)));
}
static Symbol closure(Symbol a) { return set_select(cover(a),closure_predicate(a)); }
static Theorem normalize_truth(Theorem t) {
  t=proof_equation(t);
  Theorem normalized=proof_equation(normalize_at(get_thm(t)->f,X,Y));
  return proof_trans(t,proof_symm(normalized));
}
static Theorem cover_properties(Symbol a) {
  Theorem existence=normalize_truth(set_transitive_cover(a));
  return fol_exists_eliminate(logic_from_truth(boolean.True,existence));
}
static Theorem union_membership(Symbol element, Symbol a) {
  Theorem result=proof_congruence(sets.In,proof_refl(element),set_definition(sets.Bigunion,a,a));
  return proof_trans(result,set_iunion_membership(element,a,context.Bvar0));
}
/* Three guarded hypotheses, with one common guard. */
static Theorem transitive_member_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=v[0],b=v[1],c=v[2],guard=and(transitive(a),and(set_in(b,a),set_in(c,b)));
  Theorem trans=logic_extract(guard,transitive(a)),outer=logic_extract(guard,set_in(b,a)),inner=logic_extract(guard,set_in(c,b));
  Theorem membership=union_membership(c,a);
  Symbol existence=get_thm(membership)->f;
  Theorem both=bool_implications_conjoin(outer,inner);
  Theorem united=fol_exists_intro(existence,b,both);
  united=logic_rewrite_reverse(united,membership);
  Theorem subset=bool_implication_transitive(trans,set_subset_eliminate(c,set_bigunion(a),a));
  theory_require(get_thm(united)->x==guard,"transitive membership guard");
  return theory_scratch_return(mark,logic_apply(subset,united));
}
static Theorem transitive_member(Symbol a, Symbol b, Symbol c, Theorem trans, Theorem outer, Theorem inner) {
  static const ProofRecipe r={.name="transitive set contains members of members.v1",.arity=3,.derive_many=transitive_member_derive};
  const Symbol args[]={a,b,c};
  Theorem law=proof_recipe_apply_many(&r,args);
  return bool_implication_transitive(bool_implications_conjoin(trans,bool_implications_conjoin(outer,inner)),law);
}
Theorem set_theory_transitive_member(Symbol a,Symbol b,Symbol c,Theorem trans,Theorem outer,Theorem inner) {
  return transitive_member(a,b,c,trans,outer,inner);
}
/* A member of a transitive set is a subset of it. */
static Theorem transitive_subset_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=v[0],b=v[1],guard=and(transitive(a),set_in(b,a));
  Symbol w=set_subset_witness(b,a),local=and(guard,set_in(w,b));
  Theorem member=transitive_member(a,b,w,logic_extract(local,transitive(a)),
    logic_extract(local,set_in(b,a)),logic_extract(local,set_in(w,b)));
  return theory_scratch_return(mark,set_subset_intro(b,a,logic_curry(member)));
}
static Theorem transitive_subset(Symbol a,Symbol b,Theorem trans,Theorem member) {
  static const ProofRecipe r={.name="member of transitive set is subset.v1",.arity=3,.derive_many=transitive_subset_derive};
  const Symbol args[]={a,b,Y};
  Theorem law=proof_recipe_apply_many(&r,args);
  return bool_implication_transitive(bool_implications_conjoin(trans,member),law);
}

static Theorem tc_contains(void) {
  Symbol tc=closure(X), w=set_subset_witness(X,tc), guard=set_in(w,X);
  Theorem properties=cover_properties(X);
  Theorem covers=logic_close(logic_and_left(properties));
  Theorem bound=bool_implication_transitive(logic_from_truth(guard,covers),set_subset_eliminate(w,X,cover(X)));
  bound=logic_apply(bound,logic_assume(guard));
  Symbol predicate=closure_predicate(X);
  Theorem evaluated=fol_evaluate(w,predicate);
  Symbol every=get_thm(evaluated)->f, c=fol_witness(every,false);
  Symbol condition=and(set_subset(X,c),transitive(c)), local=and(guard,condition);
  Theorem inclusion=logic_extract(local,set_subset(X,c));
  Theorem contains=bool_implication_transitive(inclusion,set_subset_eliminate(w,X,c));
  Theorem member=logic_apply(contains,logic_extract(local,guard));
  Theorem all=fol_all_intro(every,logic_curry(member));
  all=logic_rewrite_reverse(all,evaluated);
  Theorem result=bool_implications_conjoin(bound,all);
  result=logic_rewrite_reverse(result,set_select_membership(w,cover(X),predicate));
  return logic_close(set_subset_intro(X,tc,logic_from_truth(boolean.True,proof_equation(result))));
}
static Theorem successor_equation(Symbol a, Symbol element) {
  Theorem result=set_union2_membership(element,a,set_singleton(a));
  return proof_trans(result,proof_congruence(boolean.Or,proof_refl(set_in(element,a)),set_singleton_membership(element,a)));
}
static Theorem successor_left(Symbol a, Symbol element, Theorem member) {
  Theorem either=logic_or_intro(member,eq_value(element,a),false);
  return logic_rewrite_reverse(either,successor_equation(a,element));
}
/* Union closure uses only transitivity and hereditary transitivity;
 * it also covers the empty family without a separate case. */
static Theorem ordinal_union(void) {
  Symbol a=X,u=set_bigunion(a),guard=all_in(a,ordinal(context.Bvar0));
  Symbol z=set_subset_witness(set_bigunion(u),u),local=and(guard,set_in(z,set_bigunion(u)));
  Theorem outer=logic_rewrite(logic_extract(local,set_in(z,set_bigunion(u))),union_membership(z,u));
  Symbol y=fol_witness(get_thm(outer)->y,true);Theorem yp=fol_exists_eliminate(outer);
  Theorem inner=logic_rewrite(logic_and_left(yp),union_membership(y,a));
  Symbol b=fol_witness(get_thm(inner)->y,true);Theorem bp=fol_exists_eliminate(inner);
  Theorem ob=logic_apply(fol_all_eliminate(logic_extract(local,guard),b),logic_and_left(bp));
  Theorem zb=transitive_member(b,y,z,logic_and_left(ob),logic_and_right(bp),logic_and_right(yp));
  Symbol target=get_thm(union_membership(z,a))->f;
  Theorem member=fol_exists_intro(target,b,bool_implications_conjoin(logic_and_left(bp),zb));
  member=logic_rewrite_reverse(member,union_membership(z,a));
  Theorem trans=set_subset_intro(set_bigunion(u),u,logic_curry(member));
  target=all_in(u,transitive(context.Bvar0));z=fol_witness(target,false);local=and(guard,set_in(z,u));
  outer=logic_rewrite(logic_extract(local,set_in(z,u)),union_membership(z,a));
  b=fol_witness(get_thm(outer)->y,true);bp=fol_exists_eliminate(outer);
  ob=logic_apply(fol_all_eliminate(logic_extract(local,guard),b),logic_and_left(bp));
  Theorem tz=logic_apply(fol_all_eliminate(logic_and_right(ob),z),logic_and_right(bp));
  return bool_implications_conjoin(trans,fol_all_intro(target,logic_curry(tz)));
}

static Theorem ordinal_successor(void) {
  Symbol guard=ordinal(X), next=successor(X), w=set_subset_witness(set_bigunion(next),next);
  Symbol local=and(guard,set_in(w,set_bigunion(next)));
  Theorem ord=logic_extract(local,guard), trans=logic_and_left(ord);
  Theorem exists=logic_rewrite(logic_extract(local,set_in(w,set_bigunion(next))),union_membership(w,next));
  Symbol b=fol_witness(get_thm(exists)->y,true);
  Theorem pair=fol_exists_eliminate(exists), inner=logic_and_right(pair);
  Theorem cases=logic_rewrite(logic_and_left(pair),successor_equation(X,b));
  Symbol first=and(local,set_in(b,X)), second=and(local,eq_value(b,X));
  Theorem left=transitive_member(X,b,w,logic_weaken(first,trans),logic_extract(first,set_in(b,X)),logic_weaken(first,inner));
  Theorem equal=logic_eq_argument(sets.In,logic_extract(second,eq_value(b,X)),w,true);
  Theorem right=logic_eq_rewrite(logic_weaken(second,inner),equal);
  Theorem in_x=logic_or_cases(cases,left,right);
  Theorem in_next=successor_left(X,w,in_x);
  Theorem trans_next=set_subset_intro(set_bigunion(next),next,logic_curry(in_next));
  Symbol target=all_in(next,transitive(context.Bvar0)), c=fol_witness(target,false);
  local=and(guard,set_in(c,next));
  cases=logic_rewrite(logic_extract(local,set_in(c,next)),successor_equation(X,c));
  first=and(local,set_in(c,X)); second=and(local,eq_value(c,X));
  Theorem all=logic_and_right(logic_extract(first,guard));
  left=logic_apply(fol_all_eliminate(all,c),logic_extract(first,set_in(c,X)));
  equal=fol_predicate_congruence(logic_extract(second,eq_value(c,X)),transitive(context.Bvar0));
  right=logic_eq_rewrite(logic_and_left(logic_extract(second,guard)),logic_eq_symmetry(equal));
  Theorem each=logic_or_cases(cases,left,right);
  return bool_implications_conjoin(trans_next,fol_all_intro(target,logic_curry(each)));
}

static Theorem ordinal_member(void) {
  Symbol guard=and(ordinal(X),set_in(Y,X));
  Theorem ord=logic_extract(guard,ordinal(X));
  Theorem trans_x=logic_and_left(ord), all=logic_and_right(ord);
  Theorem trans_y=logic_apply(fol_all_eliminate(all,Y),logic_extract(guard,set_in(Y,X)));
  Symbol target=all_in(Y,transitive(context.Bvar0)), w=fol_witness(target,false);
  Symbol local=and(guard,set_in(w,Y));
  Theorem in_x=transitive_member(X,Y,w,logic_weaken(local,trans_x),
    logic_extract(local,set_in(Y,X)),logic_extract(local,set_in(w,Y)));
  Theorem member=logic_apply(fol_all_eliminate(logic_weaken(local,all),w),in_x);
  return bool_implications_conjoin(trans_y,fol_all_intro(target,logic_curry(member)));
}

static Theorem tc_least(void) {
  Symbol guard=and(set_subset(X,Y),transitive(Y)), tc=closure(X);
  Symbol w=set_subset_witness(tc,Y), local=and(guard,set_in(w,tc));
  Theorem selected=logic_rewrite(logic_extract(local,set_in(w,tc)),set_select_membership(w,cover(X),closure_predicate(X)));
  Theorem every=logic_and_right(selected);
  every=logic_rewrite(every,fol_evaluate(w,closure_predicate(X)));
  Theorem contains=fol_all_eliminate(every,Y);
  Theorem hypothesis=logic_extract(local,guard);
  Theorem member=logic_apply(contains,hypothesis);
  return set_subset_intro(tc,Y,logic_curry(member));
}

static Theorem tc_transitive(void) {
  Symbol tc=closure(X), w=set_subset_witness(set_bigunion(tc),tc), guard=set_in(w,set_bigunion(tc));
  Theorem member=logic_rewrite(logic_assume(guard),union_membership(w,tc));
  Symbol z=fol_witness(get_thm(member)->y,true);
  Theorem pair=fol_exists_eliminate(member);
  Theorem outer=logic_and_left(pair), inner=logic_and_right(pair);
  Theorem selected=logic_rewrite(outer,set_select_membership(z,cover(X),closure_predicate(X)));
  Theorem trans=logic_close(logic_and_right(cover_properties(X)));
  Theorem bound=transitive_member(cover(X),z,w,logic_from_truth(guard,trans),logic_and_left(selected),inner);
  Theorem every=logic_rewrite(logic_and_right(selected),fol_evaluate(z,closure_predicate(X)));
  Theorem evaluated=fol_evaluate(w,closure_predicate(X));
  Symbol target=get_thm(evaluated)->f, c=fol_witness(target,false);
  Symbol condition=and(set_subset(X,c),transitive(c)), local=and(guard,condition);
  Theorem in_c=logic_apply(fol_all_eliminate(logic_weaken(local,every),c),logic_extract(local,condition));
  Theorem minimal=transitive_member(c,z,w,logic_extract(local,transitive(c)),in_c,logic_weaken(local,inner));
  Theorem all=fol_all_intro(target,logic_curry(minimal));
  all=logic_rewrite_reverse(all,evaluated);
  Theorem result=bool_implications_conjoin(bound,all);
  result=logic_rewrite_reverse(result,set_select_membership(w,cover(X),closure_predicate(X)));
  return logic_close(set_subset_intro(set_bigunion(tc),tc,logic_from_truth(boolean.True,proof_equation(result))));
}
static Theorem tc_monotone(void) {
  Symbol guard=set_subset(X,Y), right=closure(Y);
  Theorem covers=logic_from_truth(guard,property("tc-contains",Y,Y));
  Theorem chain=bool_implications_conjoin(logic_assume(guard),covers);
  Theorem inclusion=bool_implication_transitive(chain,set_subset_transitive(X,Y,right));
  Theorem trans=logic_from_truth(guard,property("tc-transitive",Y,Y));
  Theorem least=property("tc-least",X,right);
  return bool_implication_transitive(bool_implications_conjoin(inclusion,trans),
    proof_as_application(least,boolean.Impl,and(set_subset(X,right),transitive(right)),set_subset(closure(X),right)));
}
static Theorem tc_idempotent(void) {
  Symbol a=closure(X), b=closure(a);
  Theorem reflexive=logic_from_truth(boolean.True,set_subset_reflexive(a));
  Theorem trans=logic_from_truth(boolean.True,property("tc-transitive",X,X));
  Theorem least=property("tc-least",a,a);
  Theorem back=logic_apply(logic_from_truth(boolean.True,least),bool_implications_conjoin(reflexive,trans));
  Theorem forward=logic_from_truth(boolean.True,property("tc-contains",a,a));
  return logic_close(logic_rewrite(bool_implications_conjoin(back,forward),set_extensionality(b,a)));
}
static Theorem explode(Theorem falsehood, Symbol result) {
  Symbol guard=get_thm(falsehood)->x;
  Theorem negative=proof_symm(bool_evaluate(unary(boolean.Not,boolean.False)));
  return logic_contradiction(falsehood,logic_from_truth(guard,negative),result);
}
static Theorem ordinal_empty(void) {
  Symbol empty=boolean.False, w=set_subset_witness(set_bigunion(empty),empty);
  Symbol guard=set_in(w,set_bigunion(empty));
  Theorem exists=logic_rewrite(logic_assume(guard),union_membership(w,empty));
  Symbol z=fol_witness(get_thm(exists)->y,true);
  Theorem impossible=logic_rewrite(logic_and_left(fol_exists_eliminate(exists)),set_empty(z));
  Theorem member=logic_rewrite_reverse(impossible,set_empty(w));
  Theorem trans=set_subset_intro(set_bigunion(empty),empty,logic_from_truth(boolean.True,proof_equation(member)));
  Symbol target=all_in(empty,transitive(context.Bvar0)), c=fol_witness(target,false);
  Theorem vacuous=explode(logic_rewrite(logic_assume(set_in(c,empty)),set_empty(c)),transitive(c));
  Theorem all=fol_all_intro(target,logic_from_truth(boolean.True,proof_equation(vacuous)));
  return logic_close(bool_implications_conjoin(trans,all));
}

static ThmBody app(Symbol s, Symbol f) {
  if (s==f) return (ThmBody){s,f,X,theory_node(f).unary ? X : Y};
  Theorem d=theory_node(s).definition;
  theory_require(d!=0,"set-theory formula shape");
  ThmBody h=*get_thm(d);
  theory_require(h.f==f,"set-theory formula operation"); return h;
}
static Theorem false_implication(Symbol a) {
  return proof_trans(proof_expand(boolean.Impl,a,boolean.False),bool_or_false(unary(boolean.Not,a)));
}
static Theorem classical(Symbol guard, Symbol goal, Theorem positive, Theorem negative) {
  Theorem negated=logic_refute(positive,negative);
  Theorem result=proof_trans(negated,proof_symm(bool_implies_not_and(guard,goal)));
  return proof_as_application(result,boolean.Impl,guard,goal);
}
static Theorem select_intro(Symbol a, Symbol body, Symbol element, Theorem member, Theorem predicate) {
  predicate=logic_rewrite_reverse(predicate,fol_evaluate(element,body));
  return logic_rewrite_reverse(bool_implications_conjoin(member,predicate),set_select_membership(element,a,body));
}
static Theorem selected_predicate(Symbol a, Symbol body, Symbol element, Theorem member) {
  Theorem parts=logic_rewrite(member,set_select_membership(element,a,body));
  return logic_rewrite(logic_and_right(parts),fol_evaluate(element,body));
}
static Symbol minimum(Symbol predicate) {
  Symbol function=require_membership_minimum(active_definitions);
  return get_thm(normalize_at(function,predicate,predicate))->out;
}
Theorem set_theory_minimum_context(DefinitionState *definitions,Symbol predicate,Symbol environment) {
  Symbol operation=require_membership_minimum(definitions);
  fol_prove_unary(operation);
  Symbol left=ctx_comp(unary(operation,predicate),environment);
  Symbol right=unary(operation,quant_rebase(predicate,environment));
  FolFold fold;
  fol_fold_binder_begin(&fold,operation,1);
  Theorem result=fol_equal(left,right);
  fol_fold_end(&fold);
  return result;
}
static Theorem membership_minimum(void) {
  Symbol guard=quant_exists(X), a=fol_witness(guard,true);
  Symbol next=successor(a), bound=closure(next), bad=set_select(bound,X);
  Theorem pa=fol_exists_eliminate(logic_assume(guard));
  Theorem a_successor=set_union2_membership(a,a,set_singleton(a));
  a_successor=proof_trans(a_successor,proof_congruence(boolean.Or,proof_refl(set_in(a,a)),set_singleton_contains(a)));
  a_successor=proof_symm(proof_trans(a_successor,bool_or_true(set_in(a,a))));
  Theorem in_bound=logic_from_truth(guard,property("tc-contains",next,next));
  in_bound=bool_implication_transitive(in_bound,set_subset_eliminate(a,next,bound));
  in_bound=logic_apply(in_bound,logic_from_truth(guard,a_successor));
  Theorem a_bad=select_intro(bound,X,a,in_bound,pa);
  Theorem nonempty=set_member_nonempty(bad,a,a_bad);
  Theorem regular=logic_from_truth(guard,normalize_truth(set_regularity(bad)));
  Theorem exists=logic_apply(regular,nonempty);
  Symbol b=fol_witness(get_thm(exists)->y,true);
  Theorem minimal=fol_exists_eliminate(exists);
  Theorem b_bad=logic_and_left(minimal), disjoint=logic_and_right(minimal);
  Theorem b_bound=logic_and_left(logic_rewrite(b_bad,set_select_membership(b,bound,X)));
  Theorem pb=selected_predicate(bound,X,b,b_bad);
  Symbol chosen=minimum(X), body=app(chosen,quantifiers.Choice).x;
  Symbol evaluated=get_thm(fol_evaluate(b,body))->f;
  Symbol predecessors=app(evaluated,boolean.And).y, c=fol_witness(predecessors,false);
  Symbol pc=get_thm(fol_evaluate(c,X))->f;
  Symbol local=and(guard,set_in(c,b)), failed=and(local,pc);
  Theorem trans=logic_from_truth(failed,property("tc-transitive",next,next));
  Theorem c_bound=transitive_member(bound,b,c,trans,logic_weaken(failed,b_bound),logic_extract(failed,set_in(c,b)));
  Theorem c_bad=select_intro(bound,X,c,c_bound,logic_extract(failed,pc));
  Symbol intersection=app(get_thm(disjoint)->y,boolean.Not).x;
  Theorem intersection_witness=bool_implications_conjoin(logic_extract(failed,set_in(c,b)),c_bad);
  Theorem meets=fol_exists_intro(intersection,c,intersection_witness);
  Theorem impossible=logic_contradiction(meets,logic_weaken(failed,disjoint),boolean.False);
  Theorem c_fails=logic_rewrite(logic_curry(impossible),false_implication(pc));
  Theorem all_predecessors=fol_all_intro(predecessors,logic_curry(c_fails));
  Theorem witness=bool_implications_conjoin(pb,all_predecessors);
  Theorem has_minimum=fol_exists_intro(quant_exists(body),b,witness);
  Theorem result=fol_exists_eliminate(has_minimum);
  Symbol target=require_set_theory_challenge(active_definitions,set_theory_challenge("membership-minimum"));
  target=app(get_thm(normalize_at(target,X,Y))->out,boolean.Impl).y;
  ThmBody from=app(get_thm(result)->y,boolean.And), to=app(target,boolean.And);
  Theorem first=proof_trans(ite_round_definition(ctx_let(chosen,X)),fol_evaluate(chosen,X));
  theory_require(get_thm(first)->out==to.x && get_thm(first)->f==from.x,"minimum witness evaluation");
  Theorem second=fol_equal(from.y,to.y);
  return logic_rewrite(result,proof_congruence(boolean.And,proof_symm(first),second));
}
static Theorem membership_minimum_context(void) {
  return eq_introduce(set_theory_minimum_context(active_definitions,X,Y));
}
static Theorem minimum_value(void) {
  require_set_theory_theorem(active_definitions,set_theory_challenge("membership-minimum"));
  Symbol rebase=ctx_keep(context.Tail),p=ctx_comp(X,rebase),value=ctx_comp(Y,rebase);
  Symbol predicate=quant_exists_and(p,eq_value(value,ctx_lift(context.Bvar0))),guard=quant_exists(X);
  Symbol initial=fol_witness(guard,true),initialValue=ctx_let(initial,Y);
  Theorem initialProof=fol_exists_eliminate(logic_assume(guard));
  Symbol atValue=get_thm(fol_evaluate(initialValue,predicate))->f;
  Theorem witness=fol_exists_intro(atValue,initial,bool_implications_conjoin(initialProof,logic_from_truth(guard,proof_equation(eq_reflexive(initialValue)))));
  Theorem exists=fol_exists_intro(quant_exists(predicate),initialValue,witness);
  Theorem parts=logic_apply(logic_from_truth(guard,property("membership-minimum",predicate,predicate)),exists);
  Symbol m=minimum(predicate);
  Theorem selected=logic_rewrite(logic_and_left(parts),proof_trans(ite_round_definition(ctx_let(m,predicate)),fol_evaluate(m,predicate)));
  Symbol w=fol_witness(get_thm(selected)->y,true);Theorem chosen=fol_exists_eliminate(selected),pw=logic_and_left(chosen),count=logic_and_right(chosen);
  Symbol target=require_set_theory_challenge(active_definitions,set_theory_challenge("minimum-value"));
  Symbol goal=app(get_thm(normalize_at(target,X,Y))->out,boolean.Impl).y;
  Symbol at=get_thm(fol_evaluate(w,fol_body(goal,true)))->f,all=app(at,boolean.And).y,y=fol_witness(all,false);
  ThmBody condition=app(get_thm(fol_evaluate(y,fol_body(all,false)))->f,boolean.Impl);
  Symbol local=and(guard,condition.x),positive=app(condition.y,boolean.Not).x,failed=and(local,positive);
  Theorem lower=logic_and_right(logic_assume(failed));
  Theorem equality=fol_align_conclusion_bounded(logic_weaken(failed,count),eq_value(ctx_let(w,Y),m),NULL);
  lower=fol_eq_rewrite_bounded(lower,logic_eq_argument(sets.In,equality,ctx_let(y,Y),true),NULL);
  Theorem noLower=fol_apply_bounded(fol_all_eliminate(logic_weaken(failed,logic_and_right(parts)),ctx_let(y,Y)),lower,NULL);
  Symbol atY=get_thm(fol_evaluate(ctx_let(y,Y),predicate))->f;
  Theorem yes=fol_exists_intro(atY,y,bool_implications_conjoin(logic_weaken(failed,logic_and_right(logic_assume(local))),logic_from_truth(failed,proof_equation(eq_reflexive(ctx_let(y,Y))))));
  noLower=fol_align_conclusion_bounded(noLower,unary(boolean.Not,get_thm(yes)->y),NULL);
  Theorem impossible=logic_contradiction(yes,noLower,boolean.False);
  Theorem denied=logic_rewrite(logic_curry(impossible),false_implication(positive));
  Theorem every=fol_all_intro(all,logic_curry(denied));
  return fol_exists_intro(goal,w,bool_implications_conjoin(pw,every));
}
static Theorem membership_induction(void) {
  Symbol p=require_membership_progressive(active_definitions);
  Symbol progressive=get_thm(normalize_at(p,X,X))->out;
  Symbol all=quant_all(X), a=fol_witness(all,false);
  Symbol pa=get_thm(fol_evaluate(a,X))->f, guard=and(progressive,unary(boolean.Not,pa));
  Symbol negative=unary(boolean.Not,X), exists=quant_exists(negative);
  Theorem witness=fol_exists_intro(exists,a,logic_extract(guard,unary(boolean.Not,pa)));
  Theorem law=logic_from_truth(guard,property("membership-minimum",negative,negative));
  Theorem minimal=logic_apply(law,witness);
  Symbol b=minimum(negative);
  Theorem not_pb=logic_and_left(minimal), excluded=logic_and_right(minimal);
  not_pb=logic_rewrite(not_pb,proof_trans(ite_round_definition(ctx_let(b,negative)),fol_evaluate(b,negative)));
  Theorem step=fol_all_eliminate(logic_extract(guard,progressive),b);
  Symbol predecessors=app(get_thm(step)->y,boolean.Impl).x, c=fol_witness(predecessors,false);
  Symbol pc=get_thm(fol_evaluate(c,X))->f, local=and(guard,set_in(c,b));
  Theorem double_negation=logic_apply(fol_all_eliminate(logic_weaken(local,excluded),c),logic_extract(local,set_in(c,b)));
  Theorem cancel=proof_equation(proof_instantiate(boolean.involution,pc,pc));
  Theorem c_holds=logic_rewrite(double_negation,proof_symm(cancel));
  Theorem all_predecessors=fol_all_intro(predecessors,logic_curry(c_holds));
  Theorem pb=logic_apply(step,all_predecessors);
  return fol_all_intro(all,classical(progressive,pa,pb,not_pb));
}

static Theorem natural_definition(Symbol a) {
  Symbol n=require_natural(active_definitions);
  bool previous=opening_named; opening_named=true;
  Theorem result=proof_equation_symm(normalize_at(n,a,a));
  opening_named=previous;
  return result;
}
static Theorem natural_round_derive(Symbol op, Symbol a, Symbol unused, Symbol unused2) {
  (void)op; (void)unused; (void)unused2;
  Theorem expansion=natural_definition(a);
  Theorem result=proof_trans(expansion,logic_proposition(get_thm(expansion)->f));
  return proof_trans(result,ite_rewrite(proof_symm(expansion),proof_refl(boolean.True),proof_refl(boolean.False)));
}
static Theorem natural_round(Symbol a) {
  ProofRecipe recipe={.name="set theory natural proposition.v1",.arity=1,.equation=true,
    .parameter=folded_natural,.derive_for=natural_round_derive};
  return proof_recipe_apply(&recipe,a,Y,Y);
}
static Theorem named_natural_app(Symbol x, Symbol y) {
  return proof_as_application(proof_symm(natural_round(x)),folded_natural,x,y);
}
static Theorem natural_open(Symbol a) {
  return proof_trans(proof_symm(natural_round(a)),natural_definition(a));
}
static Symbol natural(Symbol a) {
  return ite_round(unary(folded_natural,a));
}
static Theorem self_successor(Symbol a) {
  Theorem result=successor_equation(a,a);
  result=proof_trans(result,proof_congruence(boolean.Or,proof_refl(set_in(a,a)),proof_equation_symm(eq_reflexive(a))));
  return proof_symm(proof_trans(result,bool_or_true(set_in(a,a))));
}
static Theorem nat_zero(void) {
  Theorem opened=natural_open(boolean.False);
  Symbol n=get_thm(opened)->f, all=app(n,boolean.And).y, w=fol_witness(all,false);
  ThmBody point=app(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol goal=point.y, guard=point.x;
  ThmBody cases=app(goal,boolean.Or);
  Theorem either=logic_rewrite(logic_assume(guard),successor_equation(boolean.False,w));
  Symbol left=and(guard,set_in(w,boolean.False)), right=and(guard,eq_value(w,boolean.False));
  Theorem impossible=logic_rewrite(logic_extract(left,set_in(w,boolean.False)),set_empty(w));
  Theorem first=explode(impossible,goal);
  Theorem second=logic_or_intro(logic_extract(right,cases.x),cases.y,false);
  Theorem each=logic_or_cases(either,first,second);
  Theorem quantified=fol_all_intro(all,logic_from_truth(boolean.True,proof_equation(each)));
  Theorem zero=logic_from_truth(boolean.True,property("ordinal-empty",X,Y));
  return proof_trans(logic_close(bool_implications_conjoin(zero,quantified)),proof_symm(opened));
}
static Theorem nat_member(void) {
  Symbol guard=and(natural(X),set_in(Y,X));
  Theorem n=logic_rewrite(logic_extract(guard,natural(X)),natural_open(X)), ox=logic_and_left(n), facts=logic_and_right(n);
  Theorem ordinal_member_law=logic_from_truth(guard,property("ordinal-member",X,Y));
  Theorem oy=logic_apply(ordinal_member_law,bool_implications_conjoin(ox,logic_extract(guard,set_in(Y,X))));
  Theorem opened=natural_open(Y);
  Symbol target=app(get_thm(opened)->f,boolean.And).y, w=fol_witness(target,false);
  ThmBody point=app(get_thm(fol_evaluate(w,fol_body(target,false)))->f,boolean.Impl);
  Symbol local=and(guard,point.x);
  Theorem cases=logic_rewrite(logic_extract(local,point.x),successor_equation(Y,w));
  Symbol first=and(local,set_in(w,Y)), second=and(local,eq_value(w,Y));
  Theorem left=transitive_member(X,Y,w,logic_weaken(first,logic_and_left(ox)),
    logic_extract(first,set_in(Y,X)),logic_extract(first,set_in(w,Y)));
  Theorem equality=logic_eq_argument(sets.In,logic_extract(second,eq_value(w,Y)),X,false);
  Theorem right=logic_eq_rewrite(logic_extract(second,set_in(Y,X)),logic_eq_symmetry(equality));
  Theorem member=logic_or_cases(cases,left,right);
  member=successor_left(X,w,member);
  Theorem conclusion=logic_apply(fol_all_eliminate(logic_weaken(local,facts),w),member);
  conclusion=logic_rewrite(conclusion,fol_equal(get_thm(conclusion)->y,point.y));
  return logic_rewrite_reverse(bool_implications_conjoin(oy,fol_all_intro(target,logic_curry(conclusion))),opened);
}
static Theorem nat_successor(void) {
  Symbol guard=natural(X), next=successor(X);
  Theorem opened=natural_open(next);
  Symbol target=app(get_thm(opened)->f,boolean.And).y;
  Theorem n=logic_rewrite(logic_assume(guard),natural_open(X)), ox=logic_and_left(n), facts=logic_and_right(n);
  Theorem ordinal_next=logic_apply(logic_from_truth(guard,property("ordinal-successor",X,X)),ox);
  Symbol w=fol_witness(target,false);
  ThmBody point=app(get_thm(fol_evaluate(w,fol_body(target,false)))->f,boolean.Impl);
  Symbol local=and(guard,point.x);
  Theorem cases=logic_rewrite(logic_extract(local,point.x),successor_equation(next,w));
  Symbol first=and(local,set_in(w,next)), second=and(local,eq_value(w,next));
  Theorem left=logic_apply(fol_all_eliminate(logic_weaken(first,facts),w),logic_extract(first,set_in(w,next)));
  left=logic_rewrite(left,fol_equal(get_thm(left)->y,point.y));
  ThmBody goal=app(point.y,boolean.Or);
  Theorem witness=bool_implications_conjoin(logic_weaken(second,ox),logic_extract(second,eq_value(w,next)));
  Symbol evaluated=get_thm(fol_evaluate(X,fol_body(goal.y,true)))->f;
  witness=logic_rewrite(witness,fol_equal(get_thm(witness)->y,evaluated));
  Theorem exists=fol_exists_intro(goal.y,X,witness);
  Theorem right=logic_or_intro(exists,goal.x,true);
  Theorem each=logic_or_cases(cases,left,right);
  return logic_rewrite_reverse(bool_implications_conjoin(ordinal_next,fol_all_intro(target,logic_curry(each))),opened);
}
static Theorem nat_cases(void) {
  Symbol guard=natural(X);
  Theorem all=logic_and_right(logic_rewrite(logic_assume(guard),natural_open(X)));
  Theorem cases=logic_apply(fol_all_eliminate(all,X),logic_from_truth(guard,self_successor(X)));
  ThmBody parts=app(get_thm(cases)->y,boolean.Or);
  Symbol statement=require_set_theory_challenge(active_definitions,set_theory_challenge("nat-cases"));
  Symbol target=app(get_thm(normalize_at(statement,X,Y))->out,boolean.Impl).y;
  ThmBody goal=app(target,boolean.Or);
  Symbol first=and(guard,parts.x), second=and(guard,parts.y);
  Theorem left=logic_or_intro(logic_extract(first,parts.x),goal.y,false);
  Theorem exists=logic_extract(second,parts.y);
  Symbol p=fol_witness(parts.y,true);
  Theorem witness=fol_exists_eliminate(exists), equality=logic_and_right(witness);
  Theorem member=logic_from_truth(second,self_successor(p));
  Theorem equal_membership=logic_eq_argument(sets.In,equality,p,true);
  member=logic_eq_rewrite(member,logic_eq_symmetry(equal_membership));
  Theorem inherited=logic_from_truth(second,property("nat-member",X,p));
  inherited=logic_apply(inherited,bool_implications_conjoin(logic_extract(second,guard),member));
  Theorem combined=bool_implications_conjoin(inherited,equality);
  Symbol evaluated=get_thm(fol_evaluate(p,fol_body(goal.y,true)))->f;
  combined=logic_rewrite(combined,fol_equal(get_thm(combined)->y,evaluated));
  Theorem result=fol_exists_intro(goal.y,p,combined);
  Theorem right=logic_or_intro(result,goal.x,true);
  return logic_or_cases(cases,left,right);
}

static Symbol statement(const char *name) {
  Symbol challenge=require_set_theory_challenge(active_definitions,set_theory_challenge(name));
  return get_thm(normalize_at(challenge,X,Y))->out;
}
static Theorem match(Theorem proof, Symbol target) {
  return logic_rewrite(proof,fol_equal(get_thm(proof)->y,target));
}
static Symbol restricted_predecessors(Symbol predicate) {
  return quant_all_implies(set_in(context.Bvar0,ctx_lift(context.Bvar0)),
    ctx_comp(predicate,ctx_keep(context.Tail)));
}
static Symbol restricted_closed(Symbol domain) {
  return quant_all_implies(domain,restricted_predecessors(domain));
}
static Symbol restricted_step(Symbol domain, Symbol predicate) {
  /* Use the same explicit predicate application as the challenge builder:
   * under a,b, evaluate P at b while discarding both temporary bindings.
   * Keeping the rounding here avoids a quantified equivalence conversion
   * each time this general lemma is applied to a concrete domain. */
  Symbol tail=ctx_comp(context.Tail,context.Tail);
  Symbol at_member=ctx_let(context.Bvar0,ctx_comp(predicate,ctx_keep(tail)));
  Symbol predecessors=quant_all_implies(set_in(context.Bvar0,ctx_lift(context.Bvar0)),
    unary(conditional.RoundBool,at_member));
  return quant_all_implies(domain,term(boolean.Impl,predecessors,unary(conditional.RoundBool,predicate)));
}
static Theorem restricted_induction_derive(const Symbol *args) {
  proof_profile_enter("prepare restricted membership induction");
  Symbol domain=args[0], body=args[1];
  Symbol closed=restricted_closed(domain), strong_premise=restricted_step(domain,body);
  Symbol guard=and(closed,strong_premise);
  Symbol predicate=term(boolean.Impl,ite_round(domain),ite_round(body));
  Theorem induction=property("membership-induction",predicate,predicate);
  ThmBody law=app(get_thm(induction)->f,boolean.Impl);
  Symbol a=fol_witness(law.x,false);
  ThmBody step=app(get_thm(fol_evaluate(a,fol_body(law.x,false)))->f,boolean.Impl);
  ThmBody conclusion=app(step.y,boolean.Impl);
  Symbol local=and(and(guard,step.x),conclusion.x);
  Theorem na=logic_extract(local,conclusion.x);
  Theorem strong=fol_all_eliminate(logic_extract(local,strong_premise),a);
  ThmBody strong_at=app(get_thm(strong)->y,boolean.Impl);
  strong=logic_apply(strong,match(na,strong_at.x));
  ThmBody point=app(get_thm(strong)->y,boolean.Impl);
  Symbol c=fol_witness(point.x,false);
  ThmBody inner=app(get_thm(fol_evaluate(c,fol_body(point.x,false)))->f,boolean.Impl);
  Symbol inner_guard=and(local,inner.x);
  Theorem nc=fol_all_eliminate(logic_extract(inner_guard,closed),a);
  nc=logic_apply(nc,match(logic_weaken(inner_guard,na),app(get_thm(nc)->y,boolean.Impl).x));
  nc=fol_all_eliminate(nc,c);
  nc=logic_apply(nc,logic_extract(inner_guard,inner.x));
  Theorem smaller=fol_all_eliminate(logic_extract(inner_guard,step.x),c);
  smaller=logic_apply(smaller,logic_extract(inner_guard,inner.x));
  ThmBody smaller_at=app(get_thm(smaller)->y,boolean.Impl);
  Theorem pc=logic_apply(smaller,match(nc,smaller_at.x));
  pc=match(pc,inner.y);
  Theorem all=fol_all_intro(point.x,logic_curry(pc));
  Theorem pa=match(logic_apply(strong,all),conclusion.y);
  Theorem progressive=fol_all_intro(law.x,logic_curry(logic_curry(pa)));
  Theorem result=logic_apply(logic_from_truth(guard,induction),progressive);
  result=match(result,quant_all_implies(domain,body));
  proof_profile_leave();
  return result;
}
Theorem set_theory_restricted_induction(DefinitionState *definitions, Symbol domain, Symbol predicate) {
  if (!prepared) { axioms_prove_metadata(); prepared=true; }
  DefinitionState *previous=active_definitions; active_definitions=definitions;
  proof_profile_enter("restricted membership induction");
  static const ProofRecipe recipe={.name="set theory restricted membership induction.v2",
    .arity=2,.equation=false,.derive_many=restricted_induction_derive};
  const Symbol args[]={domain,predicate};
  Theorem result=proof_recipe_apply_many(&recipe,args);
  proof_profile_leave();
  active_definitions=previous;
  return result;
}
static Theorem nat_induction(void) {
  ThmBody challenge=app(statement("nat-induction"),boolean.Impl);
  Symbol guard=challenge.x, domain=natural(context.Bvar0);
  Theorem law=set_theory_restricted_induction(active_definitions,domain,X);
  ThmBody premises=app(get_thm(law)->x,boolean.And);
  Symbol a=fol_witness(premises.x,false);
  ThmBody point=app(get_thm(fol_evaluate(a,fol_body(premises.x,false)))->f,boolean.Impl);
  Symbol local=and(guard,point.x), b=fol_witness(point.y,false);
  ThmBody inner=app(get_thm(fol_evaluate(b,fol_body(point.y,false)))->f,boolean.Impl);
  Symbol both=and(local,inner.x);
  Theorem na=match(logic_extract(both,point.x),natural(a));
  Theorem nb=logic_from_truth(both,property("nat-member",a,b));
  nb=logic_apply(nb,bool_implications_conjoin(na,logic_extract(both,inner.x)));
  Theorem closed=fol_all_intro(point.y,logic_curry(match(nb,inner.y)));
  closed=fol_all_intro(premises.x,logic_curry(closed));
  proof_profile_enter("restricted induction premise conversion");
  theory_require(guard==premises.y,"restricted induction premise matches challenge");
  Theorem strong=logic_assume(guard);
  proof_profile_leave();
  Theorem result=logic_apply(logic_from_truth(guard,proof_equation(law)),bool_implications_conjoin(closed,strong));
  proof_profile_enter("restricted induction conclusion conversion");
  result=match(result,challenge.y);
  proof_profile_leave();
  return result;
}
static Theorem nat_weak_induction(void) {
  ThmBody challenge=app(statement("nat-weak-induction"),boolean.Impl);
  Symbol guard=challenge.x;
  Theorem strong_law=property("nat-induction",X,X);
  ThmBody strong=app(get_thm(strong_law)->f,boolean.Impl);
  Symbol a=fol_witness(strong.x,false);
  ThmBody point=app(get_thm(fol_evaluate(a,fol_body(strong.x,false)))->f,boolean.Impl);
  ThmBody step=app(point.y,boolean.Impl);
  Symbol local=and(and(guard,point.x),step.x);
  Theorem na=match(logic_extract(local,point.x),natural(a));
  Theorem cases=logic_apply(logic_from_truth(local,property("nat-cases",a,a)),na);
  ThmBody alternatives=app(get_thm(cases)->y,boolean.Or);
  Symbol first=and(local,alternatives.x), second=and(local,alternatives.y);
  Theorem base=logic_and_left(logic_extract(first,guard));
  base=logic_rewrite(base,proof_trans(ite_round_definition(ctx_let(boolean.False,X)),fol_evaluate(boolean.False,X)));
  Theorem equal=fol_predicate_congruence(logic_extract(first,alternatives.x),X);
  Theorem left=match(logic_eq_rewrite(base,logic_eq_symmetry(equal)),step.y);
  Symbol p=fol_witness(alternatives.y,true);
  Theorem witness=fol_exists_eliminate(logic_extract(second,alternatives.y));
  Theorem np=logic_and_left(witness), successor_eq=logic_and_right(witness);
  Theorem member=logic_from_truth(second,self_successor(p));
  equal=logic_eq_argument(sets.In,successor_eq,p,true);
  member=logic_eq_rewrite(member,logic_eq_symmetry(equal));
  Theorem pp=logic_apply(fol_all_eliminate(logic_extract(second,step.x),p),member);
  Theorem next=fol_all_eliminate(logic_and_right(logic_extract(second,guard)),p);
  ThmBody at=app(get_thm(next)->y,boolean.Impl);
  next=logic_apply(next,match(np,at.x));
  next=logic_apply(next,pp);
  equal=fol_predicate_congruence(successor_eq,X);
  Theorem right=match(logic_eq_rewrite(next,logic_eq_symmetry(equal)),step.y);
  Theorem pa=logic_or_cases(cases,left,right);
  Theorem premise=fol_all_intro(strong.x,logic_curry(logic_curry(pa)));
  Theorem result=logic_apply(logic_from_truth(guard,strong_law),premise);
  return match(result,challenge.y);
}

static Theorem pair_contains(Symbol a, Symbol b, bool second) {
  Symbol value=second ? b : a;
  Theorem result=set_upair_membership(value,a,b), reflexive=proof_equation_symm(eq_reflexive(value));
  Theorem first=second ? proof_refl(eq_value(value,a)) : reflexive;
  Theorem last=second ? reflexive : proof_refl(eq_value(value,b));
  result=proof_trans(result,proof_congruence(boolean.Or,first,last));
  Symbol other=second ? eq_value(value,a) : eq_value(value,b);
  if (!second) result=proof_trans(result,bool_or_commutative(boolean.True,other));
  return proof_symm(proof_trans(result,bool_or_true(other)));
}
static Theorem membership_asymmetric(void) {
  Symbol guard=and(set_in(X,Y),set_in(Y,X)), pair=set_upair(X,Y);
  Theorem member=logic_from_truth(guard,pair_contains(X,Y,false));
  Theorem nonempty=set_member_nonempty(pair,X,member);
  Theorem regular=logic_from_truth(guard,normalize_truth(set_regularity(pair)));
  Theorem exists=logic_apply(regular,nonempty);
  Symbol w=fol_witness(get_thm(exists)->y,true);
  Theorem witness=fol_exists_eliminate(exists);
  Theorem cases=logic_rewrite(logic_and_left(witness),set_upair_membership(w,X,Y));
  Theorem disjoint=logic_and_right(witness);
  Symbol intersection=app(get_thm(disjoint)->y,boolean.Not).x;
  Theorem branches[2];
  for (unsigned i=0;i<2;++i) {
    Symbol equals=i ? Y : X, element=i ? X : Y;
    Symbol local=and(guard,eq_value(w,equals));
    Theorem eq=logic_eq_argument(sets.In,logic_extract(local,eq_value(w,equals)),element,true);
    Theorem inside=logic_eq_rewrite(logic_extract(local,set_in(element,equals)),logic_eq_symmetry(eq));
    Theorem in_pair=logic_from_truth(local,pair_contains(X,Y,!i));
    Theorem meets=fol_exists_intro(intersection,element,bool_implications_conjoin(inside,in_pair));
    branches[i]=logic_contradiction(meets,logic_weaken(local,disjoint),boolean.False);
  }
  Theorem impossible=logic_or_cases(cases,branches[0],branches[1]);
  return proof_trans(proof_equation(impossible),false_implication(guard));
}
static Theorem membership_irreflexive(void) {
  Theorem result=property("membership-asymmetric",X,X);
  Theorem collapse=bool_and_idempotent(set_in(X,X));
  return proof_trans(result,proof_congruence(boolean.Not,collapse,collapse));
}
/* Remove a disjunct contradicted by another guarded fact. */
static Theorem exclude_right(Theorem either, Theorem denied) {
  Symbol guard=get_thm(either)->x;
  ThmBody parts=app(get_thm(either)->y,boolean.Or);
  Theorem left=logic_extract(and(guard,parts.x),parts.x);
  Symbol local=and(guard,parts.y);
  Theorem right=logic_contradiction(logic_extract(local,parts.y),logic_weaken(local,denied),parts.x);
  return logic_or_cases(either,left,right);
}
static Theorem successor_injective(void) {
  Symbol guard=eq_value(successor(X),successor(Y)), goal=eq_value(X,Y);
  Symbol local=and(guard,unary(boolean.Not,goal));
  Theorem equality=logic_extract(local,guard), denied=logic_extract(local,unary(boolean.Not,goal));
  Theorem x=logic_from_truth(local,self_successor(X));
  Theorem rewrite=logic_eq_argument(sets.In,equality,X,true);
  x=logic_eq_rewrite(x,rewrite);
  x=logic_rewrite(x,successor_equation(Y,X));
  x=exclude_right(x,denied);
  Theorem y=logic_from_truth(local,self_successor(Y));
  rewrite=logic_eq_argument(sets.In,logic_eq_symmetry(equality),Y,true);
  y=logic_eq_rewrite(y,rewrite);
  y=logic_rewrite(y,successor_equation(X,Y));
  Theorem reverse=proof_congruence(boolean.Not,eq_symmetric_values(X,Y),eq_symmetric_values(X,Y));
  y=exclude_right(y,logic_rewrite(denied,reverse));
  Theorem cycle=bool_implications_conjoin(x,y);
  Theorem impossible=logic_from_truth(local,property("membership-asymmetric",X,Y));
  return classical(guard,goal,cycle,impossible);
}

typedef Theorem (*InductionStep)(Symbol guard, Symbol value, Theorem smaller, void *data);
static Theorem induct_by(const char *name,Symbol guard, Symbol predicate, InductionStep prove, void *data) {
  Theorem law=property(name,predicate,predicate);
  ThmBody schema=app(get_thm(law)->f,boolean.Impl);
  Symbol value=fol_witness(schema.x,false);
  ThmBody step=app(get_thm(fol_evaluate(value,fol_body(schema.x,false)))->f,boolean.Impl);
  Symbol local=and(guard,step.x);
  Theorem result=prove(local,value,logic_extract(local,step.x),data);
  result=match(result,step.y);
  Theorem progressive=fol_all_intro(schema.x,logic_curry(result));
  return logic_apply(logic_from_truth(guard,law),progressive);
}
static Theorem induct(Symbol guard,Symbol predicate,InductionStep prove,void *data) {
  return induct_by("membership-induction",guard,predicate,prove,data);
}
static Theorem apply_match(Theorem implication, Theorem argument) {
  ThmBody step=app(get_thm(implication)->y,boolean.Impl);
  return logic_apply(implication,match(argument,step.x));
}
static Symbol comparison(Symbol a, Symbol b) {
  return term(boolean.Or,set_in(a,b),term(boolean.Or,eq_value(a,b),set_in(b,a)));
}
typedef struct { Symbol a; Theorem smaller; } CompareOuter;
static Theorem compare_inner(Symbol local, Symbol b, Theorem smaller_b, void *data) {
  CompareOuter *outer=data; Symbol a=outer->a;
  Symbol guard=and(local,ordinal(b)), goal=comparison(a,b), bad=and(guard,unary(boolean.Not,goal));
  Theorem negative=logic_rewrite(logic_extract(bad,unary(boolean.Not,goal)),
    bool_not_or(set_in(a,b),term(boolean.Or,eq_value(a,b),set_in(b,a))));
  Theorem not_ab=logic_and_left(negative);
  negative=logic_rewrite(logic_and_right(negative),bool_not_or(eq_value(a,b),set_in(b,a)));
  Theorem not_eq=logic_and_left(negative), not_ba=logic_and_right(negative);
  Theorem inclusions[2];
  for (unsigned direction=0;direction<2;++direction) {
    Symbol source=direction ? b : a, target=direction ? a : b;
    Symbol w=set_subset_witness(source,target), member=set_in(w,source), g=and(bad,member);
    Theorem ow=logic_from_truth(g,property("ordinal-member",source,w));
    ow=logic_apply(ow,bool_implications_conjoin(logic_extract(g,ordinal(source)),logic_extract(g,member)));
    Theorem hypothesis=logic_weaken(g,direction ? smaller_b : outer->smaller);
    hypothesis=logic_apply(fol_all_eliminate(hypothesis,w),logic_extract(g,member));
    hypothesis=apply_match(hypothesis,ow);
    if (!direction) {
      hypothesis=fol_all_eliminate(hypothesis,b);
      hypothesis=apply_match(hypothesis,logic_extract(g,ordinal(b)));
    }
    hypothesis=match(hypothesis,direction ? comparison(a,w) : comparison(w,b));
    ThmBody tri=app(get_thm(hypothesis)->y,boolean.Or), rest=app(tri.y,boolean.Or);
    Symbol left_guard=and(g,tri.x), right_guard=and(g,tri.y);
    Theorem left, right;
    Symbol eq_guard=and(right_guard,rest.x), last_guard=and(right_guard,rest.y);
    Theorem middle,last;
    if (!direction) {
      left=logic_extract(left_guard,tri.x);
      Theorem equality=logic_eq_argument(sets.In,logic_extract(eq_guard,rest.x),a,false);
      Theorem in_ba=logic_eq_rewrite(logic_extract(eq_guard,member),equality);
      middle=logic_contradiction(in_ba,logic_weaken(eq_guard,not_ba),set_in(w,b));
      in_ba=transitive_member(a,w,b,logic_and_left(logic_extract(last_guard,ordinal(a))),
        logic_extract(last_guard,member),logic_extract(last_guard,rest.y));
      last=logic_contradiction(in_ba,logic_weaken(last_guard,not_ba),set_in(w,b));
    } else {
      Theorem in_ab=transitive_member(b,w,a,logic_and_left(logic_extract(left_guard,ordinal(b))),
        logic_extract(left_guard,member),logic_extract(left_guard,tri.x));
      left=logic_contradiction(in_ab,logic_weaken(left_guard,not_ab),set_in(w,a));
      Theorem equality=logic_eq_argument(sets.In,logic_extract(eq_guard,rest.x),b,false);
      in_ab=logic_eq_rewrite(logic_extract(eq_guard,member),logic_eq_symmetry(equality));
      middle=logic_contradiction(in_ab,logic_weaken(eq_guard,not_ab),set_in(w,a));
      last=logic_extract(last_guard,rest.y);
    }
    right=logic_or_cases(logic_extract(right_guard,tri.y),middle,last);
    Theorem result=logic_or_cases(hypothesis,left,right);
    inclusions[direction]=set_subset_intro(source,target,logic_curry(result));
  }
  Theorem equal=logic_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(a,b));
  return logic_curry(classical(guard,goal,equal,not_eq));
}
static Theorem compare_outer(Symbol local, Symbol a, Theorem smaller, void *data) {
  (void)data;
  Symbol guard=and(local,ordinal(a));
  Symbol body=term(boolean.Impl,ordinal(context.Bvar0),comparison(ctx_lift(a),context.Bvar0));
  CompareOuter outer={a,smaller};
  return logic_curry(induct(guard,body,compare_inner,&outer));
}
static Theorem ordinal_comparison(void) {
  Symbol body=term(boolean.Impl,ordinal(context.Bvar0),
    quant_all_implies(ordinal(context.Bvar0),comparison(ctx_bvar(1),context.Bvar0)));
  Theorem universal=logic_close(induct(boolean.True,body,compare_outer,NULL));
  Symbol guard=and(ordinal(X),ordinal(Y));
  Theorem result=fol_all_eliminate(logic_from_truth(guard,universal),X);
  result=apply_match(result,logic_extract(guard,ordinal(X)));
  result=fol_all_eliminate(result,Y);
  return match(apply_match(result,logic_extract(guard,ordinal(Y))),comparison(X,Y));
}

static Theorem transitive_successor_subset(void) {
  Symbol guard=transitive(Y),sx=successor(X),sub=set_subset(sx,Y),mem=set_in(X,Y),local=and(guard,sub);
  Theorem forward=logic_apply(bool_implication_transitive(logic_extract(local,sub),set_subset_eliminate(X,sx,Y)),logic_from_truth(local,self_successor(X)));
  Symbol z=set_subset_witness(sx,Y);local=and(and(guard,mem),set_in(z,sx));
  Theorem cases=logic_rewrite(logic_extract(local,set_in(z,sx)),successor_equation(X,z));
  Symbol g1=and(local,set_in(z,X)),g2=and(local,eq_value(z,X));
  Theorem left=transitive_member(Y,X,z,logic_extract(g1,guard),logic_extract(g1,mem),logic_extract(g1,set_in(z,X)));
  Theorem right=logic_eq_rewrite(logic_extract(g2,mem),logic_eq_symmetry(logic_eq_argument(sets.In,logic_extract(g2,eq_value(z,X)),Y,false)));
  Theorem backward=set_subset_intro(sx,Y,logic_curry(logic_or_cases(cases,left,right)));
  return logic_equivalence(logic_curry(forward),logic_curry(backward));
}
static Theorem ordinal_successor_subset(void){
  Symbol g=and(ordinal(X),ordinal(Y)),sy=successor(Y);
  Theorem order=logic_apply(logic_from_truth(g,property("ordinal-subset-order",X,Y)),logic_assume(g));
  Theorem next=logic_apply(logic_from_truth(g,property("ordinal-successor",Y,Y)),logic_and_right(logic_assume(g)));
  Theorem end=logic_apply(logic_from_truth(g,property("transitive-successor-subset",X,sy)),logic_and_left(next));
  Theorem middle=logic_from_truth(g,proof_equation(eq_introduce(proof_symm(successor_equation(Y,X)))));
  return logic_eq_transitive(logic_eq_transitive(order,middle),logic_eq_symmetry(end));
}
static Theorem ordinal_subset_order(void) {
  Symbol guard=and(ordinal(X),ordinal(Y)),sub=set_subset(X,Y),mem=set_in(X,Y),eq=eq_value(X,Y),either=term(boolean.Or,mem,eq),local=and(guard,sub);
  Theorem cases=logic_apply(logic_from_truth(local,property("ordinal-comparison",X,Y)),logic_extract(local,guard));
  Symbol tail=term(boolean.Or,eq,set_in(Y,X)),g1=and(local,mem),g2=and(local,tail),g3=and(g2,eq),g4=and(g2,set_in(Y,X));
  Theorem first=logic_or_intro(logic_extract(g1,mem),eq,false),middle=logic_or_intro(logic_extract(g3,eq),mem,true);
  Theorem diagonal=logic_apply(bool_implication_transitive(logic_extract(g4,sub),set_subset_eliminate(Y,X,Y)),logic_extract(g4,set_in(Y,X)));
  Theorem last=logic_contradiction(diagonal,logic_from_truth(g4,property("membership-irreflexive",Y,Y)),either);
  Theorem forward=logic_or_cases(cases,first,logic_or_cases(logic_extract(g2,tail),middle,last));
  local=and(guard,either);g1=and(local,mem);g2=and(local,eq);
  Symbol z=set_subset_witness(X,Y),inner=and(g1,set_in(z,X));
  Theorem inside=transitive_member(Y,X,z,logic_and_left(logic_extract(inner,ordinal(Y))),logic_extract(inner,mem),logic_extract(inner,set_in(z,X)));
  first=set_subset_intro(X,Y,logic_curry(inside));
  /* Extensionality already equates equality with the two inclusions. */
  middle=logic_and_left(logic_rewrite_reverse(logic_extract(g2,eq),set_extensionality(X,Y)));
  Theorem backward=logic_or_cases(logic_extract(local,either),first,middle);
  return logic_equivalence(logic_curry(forward),logic_curry(backward));
}

static Theorem ordinal_zero_order(void) {
  Symbol zero=boolean.False,guard=ordinal(X),member=set_in(zero,X),equal=eq_value(X,zero);
  Symbol local=and(guard,member),bad=and(local,equal);
  Theorem transported=logic_eq_rewrite(logic_extract(bad,member),logic_eq_argument(sets.In,logic_extract(bad,equal),zero,true));
  Theorem impossible=logic_rewrite(transported,set_empty(zero));
  Theorem forward=logic_curry(logic_rewrite(logic_curry(impossible),false_implication(equal)));
  local=and(guard,unary(boolean.Not,equal));
  Theorem ordinals=bool_implications_conjoin(logic_from_truth(local,property("ordinal-empty",X,Y)),logic_extract(local,guard));
  Theorem compare=logic_apply(logic_from_truth(local,property("ordinal-comparison",zero,X)),ordinals);
  Symbol tail=term(boolean.Or,eq_value(zero,X),set_in(X,zero));
  Symbol g1=and(local,member),g2=and(local,tail),g3=and(g2,eq_value(zero,X)),g4=and(g2,set_in(X,zero));
  Theorem middle=logic_contradiction(logic_eq_symmetry(logic_extract(g3,eq_value(zero,X))),logic_extract(g3,unary(boolean.Not,equal)),member);
  Theorem last=explode(logic_rewrite(logic_extract(g4,set_in(X,zero)),set_empty(X)),member);
  Theorem rest=logic_or_cases(logic_extract(g2,tail),middle,last);
  Theorem backward=logic_curry(logic_or_cases(compare,logic_extract(g1,member),rest));
  return logic_equivalence(forward,backward);
}

/* Ordinal positivity agrees with removing its zero member, including X=0. */
static Theorem ordinal_positive_tail(void) {
  Symbol p=set_in(boolean.False,context.Bvar0),q=unary(boolean.Not,set_in(context.Bvar0,boolean.True));
  Symbol all=all_in(X,eq_value(p,q)),w=fol_witness(all,false);
  Symbol g=ordinal(X),h=and(g,set_in(w,X));
  Theorem ow=logic_apply(logic_from_truth(h,property("ordinal-member",X,w)),logic_assume(h));
  Theorem positive=logic_apply(logic_from_truth(h,property("ordinal-zero-order",w,w)),ow);
  Theorem one=proof_trans(proof_congruence(sets.In,proof_refl(w),set_truth()),set_singleton_membership(w,boolean.False));
  positive=logic_rewrite(positive,proof_congruence(equality_axioms.Eq,proof_refl(set_in(boolean.False,w)),
    proof_diagonal_congruence(boolean.Not,proof_symm(one))));
  Theorem every=fol_all_intro(all,logic_curry(positive));
  return logic_apply(logic_from_truth(g,proof_equation(set_select_congruence(X,p,q))),every);
}
static Theorem ordinal_difference_separation(void) {
  Symbol g=and(ordinal(X),ordinal(Y)),rest=set_difference(Y,X),p=unary(boolean.P0,context.Bvar0),q=unary(boolean.P1,context.Bvar0);
  Symbol all=quant_all_implies(and(set_in(p,ctx_lift(X)),set_in(q,ctx_lift(rest))),set_in(p,q));
  Symbol w=fol_witness(all,false),a=unary(boolean.P0,w),b=unary(boolean.P1,w);
  Symbol h=and(g,and(set_in(a,X),set_in(b,rest)));
  Theorem given=logic_assume(h),am=logic_and_left(logic_and_right(given));
  Theorem bm=logic_rewrite(logic_and_right(logic_and_right(given)),set_difference_membership(b,Y,X));
  Theorem oa=logic_apply(logic_from_truth(h,property("ordinal-member",X,a)),bool_implications_conjoin(logic_extract(h,ordinal(X)),am));
  Theorem ob=logic_apply(logic_from_truth(h,property("ordinal-member",Y,b)),bool_implications_conjoin(logic_extract(h,ordinal(Y)),logic_and_left(bm)));
  Theorem comparison=logic_apply(logic_from_truth(h,property("ordinal-comparison",a,b)),bool_implications_conjoin(oa,ob));
  Symbol wanted=set_in(a,b),tail=term(boolean.Or,eq_value(a,b),set_in(b,a));
  Symbol k=and(h,tail),eqCase=and(k,eq_value(a,b)),inCase=and(k,set_in(b,a));
  Theorem eqMember=logic_eq_rewrite(logic_weaken(eqCase,am),logic_eq_argument(sets.In,logic_and_right(logic_assume(eqCase)),X,false));
  Theorem noEq=logic_contradiction(eqMember,logic_weaken(eqCase,logic_and_right(bm)),wanted);
  Theorem trans=logic_and_left(logic_extract(inCase,ordinal(X)));
  Theorem inMember=set_theory_transitive_member(X,a,b,trans,logic_weaken(inCase,am),logic_and_right(logic_assume(inCase)));
  Theorem noIn=logic_contradiction(inMember,logic_weaken(inCase,logic_and_right(bm)),wanted);
  Theorem noTail=logic_or_cases(logic_and_right(logic_assume(k)),noEq,noIn);
  Theorem conclusion=logic_or_cases(comparison,logic_and_right(logic_assume(and(h,wanted))),noTail);
  return fol_all_intro(all,logic_curry(conclusion));
}

/* A nonzero ordinal is partitioned into zero and its positive members. */
static Theorem ordinal_zero_partition(void) {
  Symbol z=boolean.False,p=set_in(z,context.Bvar0),a=set_select(X,p),joined=set_union2(a,set_singleton(z));
  Symbol guard=and(ordinal(X),unary(boolean.Not,eq_value(X,z)));
  Theorem ord=logic_and_left(logic_assume(guard));
  Theorem law=logic_apply(logic_from_truth(guard,property("ordinal-zero-order",X,X)),ord);
  Theorem zero=logic_eq_rewrite(logic_and_right(logic_assume(guard)),logic_eq_symmetry(law));
  Theorem selected=logic_from_truth(guard,proof_equation(set_select_subset(X,p)));
  Theorem single=bool_implication_transitive(zero,set_singleton_subset_member(z,X));
  Theorem forward=bool_implication_transitive(bool_implications_conjoin(selected,single),set_union_subset(a,set_singleton(z),X));
  Symbol w=set_subset_witness(X,joined),h=and(guard,set_in(w,X)),eq=eq_value(w,z);
  Theorem member=logic_and_right(logic_assume(h));
  Theorem ow=logic_apply(logic_from_truth(h,property("ordinal-member",X,w)),bool_implications_conjoin(logic_weaken(h,ord),member));
  Symbol eqCase=and(h,eq),neCase=and(h,unary(boolean.Not,eq));
  Theorem yes=logic_rewrite_reverse(logic_and_right(logic_assume(eqCase)),set_singleton_membership(w,z));
  yes=logic_or_intro(yes,set_in(w,a),true);
  Theorem positive=logic_apply(logic_from_truth(neCase,property("ordinal-zero-order",w,w)),logic_weaken(neCase,ow));
  positive=logic_eq_rewrite(logic_and_right(logic_assume(neCase)),logic_eq_symmetry(positive));
  Theorem selectedAt=proof_trans(set_select_membership(w,X,p),proof_congruence(boolean.And,proof_refl(set_in(w,X)),fol_evaluate(w,p)));
  Theorem no=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(neCase,member),positive),selectedAt);
  no=logic_or_intro(no,set_in(w,set_singleton(z)),false);
  Theorem cases=logic_from_truth(h,proof_symm(bool_or_complement(eq)));
  Theorem inside=logic_rewrite_reverse(logic_or_cases(cases,yes,no),set_union2_membership(w,a,set_singleton(z)));
  Theorem backward=set_subset_intro(X,joined,logic_curry(inside));
  return logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(joined,X));
}

/* Ordinal successor is a strict-order embedding. Comparison is used only
 * once, in the forward direction; the reverse uses transitivity of Y. */
static Theorem ordinal_successor_comparison(void) {
  Symbol sx=successor(X),sy=successor(Y),before=set_in(X,Y),after=set_in(sx,sy);
  Symbol guard=and(ordinal(X),ordinal(Y)),local=and(guard,before);
  Theorem ox=logic_extract(local,ordinal(X)),oy=logic_extract(local,ordinal(Y));
  Theorem osx=logic_apply(logic_from_truth(local,property("ordinal-successor",X,X)),ox);
  Theorem compare=logic_apply(logic_from_truth(local,property("ordinal-comparison",sx,Y)),bool_implications_conjoin(osx,oy));
  Symbol tail=term(boolean.Or,eq_value(sx,Y),set_in(Y,sx));
  Symbol g1=and(local,set_in(sx,Y)),g2=and(local,tail),g3=and(g2,eq_value(sx,Y)),g4=and(g2,set_in(Y,sx));
  Theorem first=logic_or_intro(logic_extract(g1,set_in(sx,Y)),eq_value(sx,Y),false);
  first=logic_rewrite_reverse(first,successor_equation(Y,sx));
  Theorem middle=logic_or_intro(logic_extract(g3,eq_value(sx,Y)),set_in(sx,Y),true);
  middle=logic_rewrite_reverse(middle,successor_equation(Y,sx));
  Theorem reversed=logic_rewrite(logic_extract(g4,set_in(Y,sx)),successor_equation(X,Y));
  Symbol h1=and(g4,set_in(Y,X)),h2=and(g4,eq_value(Y,X));
  Theorem cycle=bool_implications_conjoin(logic_extract(h1,before),logic_extract(h1,set_in(Y,X)));
  Theorem denied=logic_from_truth(h1,property("membership-asymmetric",X,Y));
  Theorem bad1=logic_contradiction(cycle,denied,after);
  Theorem diagonal=logic_eq_rewrite(logic_extract(h2,before),logic_eq_argument(sets.In,logic_extract(h2,eq_value(Y,X)),X,true));
  Theorem bad2=logic_contradiction(diagonal,logic_from_truth(h2,property("membership-irreflexive",X,X)),after);
  Theorem last=logic_or_cases(reversed,bad1,bad2);
  Theorem rest=logic_or_cases(logic_extract(g2,tail),middle,last);
  Theorem forward=logic_curry(logic_or_cases(compare,first,rest));

  local=and(guard,after);
  Theorem split=logic_rewrite(logic_extract(local,after),successor_equation(Y,sx));
  g1=and(local,set_in(sx,Y));g2=and(local,eq_value(sx,Y));
  Theorem inner=logic_from_truth(g1,self_successor(X));
  first=transitive_member(Y,sx,X,logic_and_left(logic_extract(g1,ordinal(Y))),logic_extract(g1,set_in(sx,Y)),inner);
  Theorem equal=logic_eq_argument(sets.In,logic_extract(g2,eq_value(sx,Y)),X,true);
  Theorem second=logic_eq_rewrite(logic_from_truth(g2,self_successor(X)),equal);
  Theorem backward=logic_curry(logic_or_cases(split,first,second));
  return logic_equivalence(backward,forward);
}

static Theorem nat_successor_union(void) {
  Symbol guard=natural(X);
  Theorem opened=logic_rewrite(logic_assume(guard),natural_open(X));
  Theorem trans=logic_and_left(logic_and_left(opened));
  return logic_apply(logic_from_truth(guard,property("transitive-successor-union",X,X)),trans);
}
static Theorem nat_predecessor(void) {
  Symbol guard=and(natural(X),unary(boolean.Not,eq_value(X,boolean.False))),pred=set_bigunion(X);
  Symbol target=and(natural(pred),eq_value(successor(pred),X));
  Theorem cases=logic_apply(logic_from_truth(guard,property("nat-cases",X,X)),logic_extract(guard,natural(X)));
  ThmBody either=app(get_thm(cases)->y,boolean.Or);
  Symbol left=and(guard,either.x),right=and(guard,either.y);
  Theorem first=logic_contradiction(logic_extract(left,either.x),logic_extract(left,unary(boolean.Not,eq_value(X,boolean.False))),target);
  Symbol p=fol_witness(either.y,true);
  Theorem witness=fol_exists_eliminate(logic_extract(right,either.y));
  Theorem number=logic_and_left(witness),xp=logic_and_right(witness);
  Theorem equal=fol_object_congruence(xp,set_bigunion(context.Bvar0));
  Theorem union_law=logic_apply(logic_from_truth(right,property("nat-successor-union",p,p)),number);
  equal=logic_eq_transitive(equal,union_law);
  Theorem inherited=fol_predicate_congruence(equal,natural(context.Bvar0));
  inherited=logic_eq_rewrite(number,logic_eq_symmetry(inherited));
  Theorem next=fol_object_congruence(equal,successor(context.Bvar0));
  next=logic_eq_transitive(next,logic_eq_symmetry(xp));
  Theorem second=bool_implications_conjoin(inherited,next);
  return logic_or_cases(cases,first,second);
}
static Theorem successor_nonzero(void) {
  Symbol guard=eq_value(successor(X),boolean.False);
  Theorem member=logic_from_truth(guard,self_successor(X));
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_assume(guard),X,true));
  Theorem impossible=logic_rewrite(member,set_empty(X));
  return proof_trans(proof_equation(impossible),false_implication(guard));
}
static Theorem transitive_successor_union(void) {
  Symbol a=X,next=successor(a),u=set_bigunion(next),guard=transitive(a);
  Symbol w=set_subset_witness(u,a),local=and(guard,set_in(w,u));
  Theorem witness=logic_rewrite(logic_extract(local,set_in(w,u)),union_membership(w,next));
  Symbol b=fol_witness(get_thm(witness)->y,true);
  witness=fol_exists_eliminate(witness);
  Theorem inner=logic_and_right(witness);
  Theorem cases=logic_rewrite(logic_and_left(witness),successor_equation(a,b));
  Symbol left=and(local,set_in(b,a)),right=and(local,eq_value(b,a));
  Theorem first=transitive_member(a,b,w,logic_extract(left,guard),logic_extract(left,set_in(b,a)),logic_weaken(left,inner));
  Theorem second=logic_eq_rewrite(logic_weaken(right,inner),logic_eq_argument(sets.In,logic_extract(right,eq_value(b,a)),w,true));
  Theorem forward=set_subset_intro(u,a,logic_curry(logic_or_cases(cases,first,second)));
  w=set_subset_witness(a,u);local=and(guard,set_in(w,a));
  Theorem law=union_membership(w,next);
  Theorem both=bool_implications_conjoin(logic_from_truth(local,self_successor(a)),logic_extract(local,set_in(w,a)));
  Theorem member=fol_exists_intro(get_thm(law)->f,a,both);
  member=logic_rewrite_reverse(member,law);
  Theorem reverse=set_subset_intro(a,u,logic_curry(member));
  return logic_rewrite(bool_implications_conjoin(forward,reverse),set_extensionality(u,a));
}
static Theorem singleton_union(void) {
  Symbol a=X,single=set_singleton(a),u=set_bigunion(single);
  Theorem inclusions[2];
  Symbol w=set_subset_witness(u,a),guard=set_in(w,u);
  Theorem law=union_membership(w,single),parts=logic_rewrite(logic_assume(guard),law);
  Symbol z=fol_witness(get_thm(parts)->y,true); parts=fol_exists_eliminate(parts);
  Theorem equality=logic_rewrite(logic_and_left(parts),set_singleton_membership(z,a));
  Theorem member=logic_eq_rewrite(logic_and_right(parts),logic_eq_argument(sets.In,equality,w,true));
  inclusions[0]=set_subset_intro(u,a,logic_from_truth(boolean.True,proof_equation(member)));
  w=set_subset_witness(a,u); guard=set_in(w,a);
  law=union_membership(w,single);
  member=fol_exists_intro(get_thm(law)->f,a,bool_implications_conjoin(
    logic_from_truth(guard,proof_symm(set_singleton_contains(a))),logic_assume(guard)));
  member=logic_rewrite_reverse(member,law);
  inclusions[1]=set_subset_intro(a,u,logic_from_truth(boolean.True,proof_equation(member)));
  return logic_close(logic_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(u,a)));
}
static Theorem singleton_transitive(void) {
  Symbol a=X,single=set_singleton(a),guard=transitive(single),w=set_subset_witness(a,boolean.False),local=and(guard,set_in(w,a));
  Theorem below=transitive_subset(single,a,logic_assume(guard),logic_from_truth(guard,proof_symm(set_singleton_contains(a))));
  Theorem member=logic_apply(bool_implication_transitive(logic_weaken(local,below),set_subset_eliminate(w,a,single)),logic_extract(local,set_in(w,a)));
  Theorem equal=logic_rewrite(member,set_singleton_membership(w,a));
  member=logic_eq_rewrite(logic_extract(local,set_in(w,a)),logic_eq_argument(sets.In,equal,a,false));
  Theorem denied=logic_from_truth(local,property("membership-irreflexive",a,a));
  Theorem empty=set_subset_intro(a,boolean.False,logic_curry(logic_contradiction(member,denied,set_in(w,boolean.False))));
  w=set_subset_witness(boolean.False,a);local=and(guard,set_in(w,boolean.False));
  Theorem impossible=logic_rewrite(logic_extract(local,set_in(w,boolean.False)),set_empty(w));
  Theorem reverse=set_subset_intro(boolean.False,a,logic_curry(explode(impossible,set_in(w,a))));
  return logic_rewrite(bool_implications_conjoin(empty,reverse),set_extensionality(a,boolean.False));
}

#include "prover/sets/closure.inc"
#include "prover/sets/recursion.inc"

typedef Theorem (*Derivation)(void);
static Theorem graph_disjoint_union(void) {return normalize_truth(fun_disjoint_union_function(X,Y));}
static Theorem graph_conjugate_round_trip(void) {return normalize_truth(fun_conjugate_round_trip(X,Y));}
static Theorem graph_conjugate_image_round_trip(void) {return normalize_truth(fun_conjugate_image_round_trip(X,Y));}
static Theorem graph_restriction_union(void) {return proof_equation(eq_introduce(fun_restrict_union(unary(boolean.P0,X),unary(boolean.P1,X),Y)));}
static Theorem graph_restriction_full(void) {return proof_equation(eq_introduce(fun_restrict_full(X)));}
static Theorem graph_restriction_singleton(void) {return fun_restrict_singleton(X,Y);}
static Theorem graph_union_projections(void) {
  return logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,proof_equation(eq_introduce(fun_union_projection(X,Y,false)))),
    logic_from_truth(boolean.True,proof_equation(eq_introduce(fun_union_projection(X,Y,true))))));
}
static Theorem graph_insertion(void) {
  return fun_insert_function(X,unary(boolean.P0,Y),unary(boolean.P1,Y));
}
static Theorem graph_application(void) {
  return fun_apply_value(X,unary(boolean.P0,Y),unary(boolean.P1,Y));
}
static Theorem graph_restriction(void) {
  Symbol g=boolean.P0,a=boolean.P1;
  return bool_implications_conjoin(fun_restrict_function(g,a),fun_restrict_domain(g,a,Y));
}
static Derivation derivation(const char *name) {
  if (!strcmp(name,"graph-disjoint-union")) return graph_disjoint_union;
  if (!strcmp(name,"graph-union-projections")) return graph_union_projections;
  if (!strcmp(name,"graph-conjugate-round-trip")) return graph_conjugate_round_trip;
  if (!strcmp(name,"graph-conjugate-image-round-trip")) return graph_conjugate_image_round_trip;
  if (!strcmp(name,"graph-restriction-union")) return graph_restriction_union;
  if (!strcmp(name,"graph-restriction-full")) return graph_restriction_full;
  if (!strcmp(name,"graph-restriction-singleton")) return graph_restriction_singleton;
  if (!strcmp(name,"ordinal-zero-partition")) return ordinal_zero_partition;
  if (!strcmp(name,"ordinal-zero-order")) return ordinal_zero_order;
  if (!strcmp(name,"ordinal-positive-tail")) return ordinal_positive_tail;
  if (!strcmp(name,"ordinal-difference-separation")) return ordinal_difference_separation;
  if (!strcmp(name,"ordinal-successor-comparison")) return ordinal_successor_comparison;
  if (!strcmp(name,"nat-successor-union")) return nat_successor_union;
  if (!strcmp(name,"nat-predecessor")) return nat_predecessor;
  if (!strcmp(name,"successor-nonzero")) return successor_nonzero;
  if (!strcmp(name,"transitive-successor-union")) return transitive_successor_union;
  if (!strcmp(name,"singleton-union")) return singleton_union;
  if (!strcmp(name,"singleton-transitive")) return singleton_transitive;
  if (!strcmp(name,"tc-recursion-agreement")) return recursion_agreement;
  if (!strcmp(name,"recursion-agreement")) return recursion_agreement;
  if (!strcmp(name,"graph-insertion")) return graph_insertion;
  if (!strcmp(name,"tc-recursion-union")) return recursion_union;
  if (!strcmp(name,"recursion-union")) return recursion_union;
  if (!strcmp(name,"tc-recursion-extension")) return recursion_extension;
  if (!strcmp(name,"recursion-extension")) return recursion_extension;
  if (!strcmp(name,"tc-recursion-existence")) return recursion_existence;
  if (!strcmp(name,"recursion-existence")) return recursion_existence;
  if (!strcmp(name,"membership-recursion")) return membership_recursion;
  if (!strcmp(name,"nat-recursion-zero")) return nat_recursion_zero;
  if (!strcmp(name,"nat-recursion-successor")) return nat_recursion_successor;
  if (!strcmp(name,"graph-application")) return graph_application;
  if (!strcmp(name,"graph-restriction")) return graph_restriction;
  if (!strcmp(name,"membership-asymmetric")) return membership_asymmetric;
  if (!strcmp(name,"membership-irreflexive")) return membership_irreflexive;
  if (!strcmp(name,"successor-injective")) return successor_injective;
  if (!strcmp(name,"successor-membership")) return successor_membership;
  if (!strcmp(name,"kuratowski-descendants")) return kuratowski_descendants;
  if (!strcmp(name,"tc-singleton")) return tc_singleton;
  if (!strcmp(name,"tc-recursion-domain")) return tc_recursion_domain;
  if (!strcmp(name,"tc-induction")) return tc_induction;
  if (!strcmp(name,"tc-members")) return tc_members;
  if (!strcmp(name,"tc-successor")) return tc_successor;
  if (!strcmp(name,"tc-least")) return tc_least;
  if (!strcmp(name,"tc-contains")) return tc_contains;
  if (!strcmp(name,"nat-induction")) return nat_induction;
  if (!strcmp(name,"nat-weak-induction")) return nat_weak_induction;
  if (!strcmp(name,"nat-zero")) return nat_zero;
  if (!strcmp(name,"nat-member")) return nat_member;
  if (!strcmp(name,"nat-successor")) return nat_successor;
  if (!strcmp(name,"nat-cases")) return nat_cases;
  if (!strcmp(name,"ordinal-comparison")) return ordinal_comparison;
  if (!strcmp(name,"ordinal-subset-order")) return ordinal_subset_order;
  if (!strcmp(name,"ordinal-successor-subset")) return ordinal_successor_subset;
  if (!strcmp(name,"transitive-successor-subset")) return transitive_successor_subset;
  if (!strcmp(name,"ordinal-union")) return ordinal_union;
  if (!strcmp(name,"ordinal-successor")) return ordinal_successor;
  if (!strcmp(name,"ordinal-member")) return ordinal_member;
  if (!strcmp(name,"ordinal-empty")) return ordinal_empty;
  if (!strcmp(name,"membership-minimum")) return membership_minimum;
  if (!strcmp(name,"membership-minimum-context")) return membership_minimum_context;
  if (!strcmp(name,"minimum-value")) return minimum_value;
  if (!strcmp(name,"membership-induction")) return membership_induction;
  if (!strcmp(name,"tc-transitive")) return tc_transitive;
  if (!strcmp(name,"tc-monotone")) return tc_monotone;
  if (!strcmp(name,"tc-idempotent")) return tc_idempotent;
  return NULL;
}
bool set_theory_proof_available(const SetTheoryChallenge *c) { return c && derivation(c->name); }
typedef struct { Symbol challenge; Derivation derive; DefinitionState *definitions; const char *name; } Request;
static Theorem build(void *data) {
  Request *r=data;
  if (!prepared) {
    proof_profile_enter("set theory library preparation");
    axioms_prove_metadata(); prepared=true;
    proof_profile_leave();
  }
  proof_profile_enter(r->name);
  DefinitionState *previous=active_definitions; active_definitions=r->definitions;
  bool saved_descendants=rec_descendants;rec_descendants=!strncmp(r->name,"tc-recursion-",13);
  FolFold fold;
  bool start_fold=!folded_natural && !strncmp(r->name,"nat-",4);
  if (start_fold) {
    Symbol n=require_natural(active_definitions);
    if (!theory_node(n).unary) {
      Theorem a=normalize_at(n,X,X), b=normalize_at(n,X,Y);
      theory_require(get_thm(a)->out==get_thm(b)->out,"natural diagonal definition");
      Theorem diagonal=proof_trans(proof_equation_symm(b),proof_equation(a));
      diagonal=proof_as_application(diagonal,n,X,X);
      theory_unary(n,theory_keep(diagonal));
    }
    folded_natural=n;
    fol_fold_begin(&fold,n);
  }
  proof_profile_enter("set theory statement normalization");
  Theorem normalized=normalize_at(r->challenge,X,Y);
  proof_profile_leave();
  Theorem proven=r->derive();
  Theorem equation=proof_equation(proven);
  if(!strcmp(r->name,"membership-minimum-context") && get_thm(equation)->f!=get_thm(normalized)->out) {
    Theorem canonical=proof_equation(normalize_at(get_thm(equation)->f,X,Y));
    equation=proof_trans(equation,proof_symm(canonical));
  }
  theory_require(get_thm(equation)->f==get_thm(normalized)->out,"matching set-theory statement");
  active_definitions=previous;rec_descendants=saved_descendants;
  Theorem result=proof_trans(equation,proof_equation(normalized));
  if (start_fold) { fol_fold_end(&fold); folded_natural=0; }
  proof_profile_leave();
  return result;
}
Theorem require_set_theory_theorem(DefinitionState *s, const SetTheoryChallenge *c) {
  Request r={require_set_theory_challenge(s,c),derivation(c->name),s,c->name};
  theory_require(r.derive!=NULL,"set-theory proof is not implemented yet");
  char key[160]; int n=snprintf(key,sizeof(key),"theorem.set-theory.%s.v1",c->name);
  theory_require(n>0 && (size_t)n<sizeof(key),"theorem identifier");
  return lemma_require(key,(ThmBody){boolean.True,r.challenge,X,Y},build,&r);
}
static Theorem successor_equality_build(void*data){
  DefinitionState*s=data;Symbol op=require_successor(s),a=eq_value(unary(op,X),unary(op,Y)),b=eq_value(X,Y);
  const SetTheoryChallenge*c=set_theory_challenge("successor-injective");
  Theorem forward=proof_equation(require_set_theory_theorem(s,c));
  forward=proof_trans(forward,fol_equal(get_thm(forward)->f,term(boolean.Impl,a,b)));
  forward=proof_as_application(forward,boolean.Impl,a,b);
  FolOperator operator={op,0,1};FolFold fold;fol_operators_begin(&fold,1,&operator);
  Theorem backward=fol_object_congruence(logic_assume(b),unary(op,context.Bvar0));
  backward=fol_align_conclusion(backward,a);
  Theorem result=bool_implies_antisymm(forward,backward);fol_operators_end(&fold,1);return result;
}
Theorem set_theory_successor_equality(DefinitionState*s,Symbol a,Symbol b){
  Symbol op=require_successor(s);
  Theorem t=lemma_require("lemma.set-theory.successor-equality.v1",
    (ThmBody){eq_value(unary(op,X),unary(op,Y)),eq_value(X,Y),X,Y},successor_equality_build,s);
  return proof_equation(proof_template_instantiate(t,a,b));
}

static Symbol rank_descent_condition(Symbol a,Symbol rank){
 Symbol aa=ctx_lift(ctx_lift(a)),rr=ctx_lift(ctx_lift(rank));
 Symbol lower=quant_exists_and(set_in(context.Bvar0,aa),set_in(fun_apply(rr,context.Bvar0),fun_apply(rr,ctx_bvar(1))));
 return all_in(a,lower);
}
static Theorem rank_descent_build(void*data){
 DefinitionState*s=data;const SetTheoryChallenge*c=set_theory_challenge("minimum-value");
 Theorem minimum=require_set_theory_theorem(s,c);
 minimum=proof_trans(proof_equation(minimum),set_theory_definition(require_set_theory_challenge(s,c),X,Y));
 Symbol predicate=set_in(context.Bvar0,ctx_lift(X)),body=fun_apply(ctx_lift(Y),context.Bvar0),g=rank_descent_condition(X,Y),
  z=set_subset_witness(X,boolean.False),h=and(g,set_in(z,X));
 minimum=proof_template_instantiate(minimum,predicate,body);
 Theorem exists=fol_exists_intro(quant_exists(predicate),z,logic_and_right(logic_assume(h)));
 Theorem law=logic_from_truth(h,proof_equation(minimum));
 ThmBody implication=app(get_thm(law)->y,boolean.Impl);
 Theorem chosen=logic_apply(law,fol_align_conclusion(exists,implication.x));
 Symbol x=fol_witness(get_thm(chosen)->y,true);chosen=fol_exists_eliminate(chosen);
 Symbol minimal=all_in(X,unary(boolean.Not,set_in(fun_apply(ctx_lift(Y),context.Bvar0),ctx_lift(fun_apply(Y,x)))));
 chosen=fol_align_conclusion(chosen,and(set_in(x,X),minimal));
 Theorem lower=fol_apply_bounded(fol_all_eliminate(logic_and_left(logic_assume(h)),x),logic_and_left(chosen),NULL);
 Symbol y=fol_witness(get_thm(lower)->y,true);lower=fol_exists_eliminate(lower);
 lower=fol_align_conclusion(lower,and(set_in(y,X),set_in(fun_apply(Y,y),fun_apply(Y,x))));
 Theorem denied=fol_apply_bounded(fol_all_eliminate(logic_and_right(chosen),y),logic_and_left(lower),NULL);
 denied=fol_align_conclusion(denied,unary(boolean.Not,set_in(fun_apply(Y,y),fun_apply(Y,x))));
 Theorem impossible=logic_contradiction(logic_and_right(lower),denied,set_in(z,boolean.False));
 Theorem forward=set_subset_intro(X,boolean.False,logic_curry(impossible));
 Theorem backward=logic_from_truth(g,proof_equation(set_empty_subset(X)));
 Theorem result=fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(X,boolean.False));
 return proof_equation(result);
}
Theorem set_theory_rank_descent(DefinitionState*s,Symbol a,Symbol rank){
 Symbol target=term(boolean.Impl,rank_descent_condition(X,Y),eq_value(X,boolean.False));
 Theorem law=lemma_require("lemma.set-theory.rank-descent-empty.v1",(ThmBody){boolean.True,target,X,Y},rank_descent_build,s);
 return proof_equation(proof_template_instantiate(law,a,rank));
}
