#include <string.h>
#include "cardinals.h"
#include "prover/sets/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/arithmetic/linear.h"
#include "definitions/functions.h"
#include "definitions/auxiliary.h"
#include "prover/sets/graphs.h"
#include "prover/sets/algebra.h"
#include "prover/core/setup.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/boolean-prover.h"

static DefinitionState *state;
static Symbol and(Symbol a,Symbol b) { return term(boolean.And,a,b); }
static Symbol not(Symbol a) { return unary(boolean.Not,a); }
static Symbol transitive(Symbol a) { return set_subset(set_bigunion(a),a); }
static Symbol O(Symbol a) { return and(transitive(a),quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),transitive(context.Bvar0))); }
static Symbol enumeration(Symbol a,Symbol b) { return term(require_choice_enumeration(state),a,b); }
static Symbol graph(Symbol a,Symbol b) { return term(require_choice_enumeration_graph(state),a,b); }
static Theorem opened(Symbol f,Symbol x,Symbol y) {
  ScratchMark mark=theory_scratch_mark();Theorem def=theory_node(f).definition;
  theory_require(def!=0,"cardinal definition");ThmBody d=*get_thm(def);
  Theorem a=proof_template_substitute(d.x,x,y),b=d.x==d.y?a:proof_template_substitute(d.y,x,y);
  Theorem applied=proof_app(d.f,get_thm(a)->out,get_thm(b)->out),result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(def,a,b,applied,result),"cardinal definition expansion");
  return theory_scratch_return(mark,proof_equation_symm(result));
}
static Theorem matched(Theorem t,Symbol target) {
  return get_thm(t)->y==target?t:logic_rewrite(t,fol_equal(get_thm(t)->y,target));
}
static Theorem apply(Theorem law,Theorem argument) {
  ThmBody h=*get_thm(theory_node(get_thm(law)->y).definition);
  theory_require(h.f==boolean.Impl,"cardinal guarded implication");
  return logic_apply(law,matched(argument,h.x));
}
static Theorem select_equation(Symbol x,Symbol a,Symbol predicate) {
  return proof_trans(set_select_membership(x,a,predicate),proof_congruence(boolean.And,proof_refl(set_in(x,a)),fol_evaluate(x,predicate)));
}
static Theorem rewrite_back(Theorem t,Theorem equation) {
  return logic_rewrite_reverse(matched(t,get_thm(equation)->f),equation);
}
typedef Theorem (*TheoremLoader)(DefinitionState *,const DefinitionChallenge *);
typedef struct { const DefinitionChallenge *challenge;TheoremLoader load; } FormulaRequest;
/* Cache the exposed formula once, then specialize it with shared template
 * substitution. The public challenge theorem remains available unchanged. */
static Theorem formula_build(void *data) {
  FormulaRequest *r=data;
  Theorem law=r->load(state,r->challenge);
  Symbol symbol=definition_require(state,&r->challenge->recipe);
  Theorem result=theory_scratch_reserve(3);
  eq_unfold(proof_equation(law),theory_node(symbol).definition,result,result+1);
  return result;
}
static Theorem formula_fact(const DefinitionChallenge *c,TheoremLoader load,Symbol x,Symbol y,Symbol target) {
  Symbol symbol=definition_require(state,&c->recipe);
  ThmBody d=*get_thm(theory_node(symbol).definition);
  char key[180];int n=snprintf(key,sizeof(key),"lemma.formula.%s",c->recipe.key);
  theory_require(n>0 && (size_t)n<sizeof(key),"library formula identifier");
  FormulaRequest request={c,load};
  Theorem t=lemma_require(key,(ThmBody){boolean.True,d.f,d.x,d.y},formula_build,&request);
  t=proof_template_instantiate(proof_equation(t),x,y);
  return proof_trans(t,fol_equal(get_thm(t)->f,target));
}
static Theorem set_fact(const char *name,Symbol x,Symbol y,Symbol target) {
  return formula_fact(set_theory_challenge(name),require_set_theory_theorem,x,y,target);
}
static Theorem ordinal_member(Theorem ordinal,Theorem member,Symbol a,Symbol b) {
  Symbol target=term(boolean.Impl,and(O(a),set_in(b,a)),O(b));
  Theorem law=set_fact("ordinal-member",a,b,target);
  return bool_implication_transitive(bool_implications_conjoin(ordinal,member),
    proof_as_application(law,boolean.Impl,and(O(a),set_in(b,a)),O(b)));
}
static Theorem select_member(Theorem membership,Symbol a,Symbol predicate,Symbol x) {
  Theorem t=logic_rewrite(membership,set_select_membership(x,a,predicate));
  return logic_rewrite(t,proof_congruence(boolean.And,proof_refl(set_in(x,a)),fol_evaluate(x,predicate)));
}
static Theorem no_ordinal_container(void) {
  Symbol predicate=O(context.Bvar0),s=set_select(X,predicate);
  Symbol guard=quant_all_implies(predicate,set_in(context.Bvar0,ctx_lift(X)));
  Symbol w=set_subset_witness(set_bigunion(s),s),local=and(guard,set_in(w,set_bigunion(s)));
  Theorem law=proof_trans(proof_congruence(sets.In,proof_refl(w),set_definition(sets.Bigunion,s,s)),set_iunion_membership(w,s,context.Bvar0));
  Theorem origin=logic_rewrite(logic_extract(local,set_in(w,set_bigunion(s))),law);
  Symbol b=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
  Theorem sb=select_member(logic_and_left(origin),X,predicate,b);
  Theorem ob=matched(logic_and_right(sb),O(b));
  Theorem ow=ordinal_member(ob,logic_and_right(origin),b,w);
  Theorem in_x=apply(fol_all_eliminate(logic_extract(local,guard),w),ow);
  Theorem in_s=rewrite_back(bool_implications_conjoin(in_x,ow),select_equation(w,X,predicate));
  Theorem trans=set_subset_intro(set_bigunion(s),s,logic_curry(in_s));
  Symbol every=quant_all_implies(set_in(context.Bvar0,ctx_lift(s)),set_is_transitive(context.Bvar0));
  w=fol_witness(every,false);local=and(guard,set_in(w,s));
  ow=matched(logic_and_right(select_member(logic_extract(local,set_in(w,s)),X,predicate,w)),O(w));
  Theorem tw=logic_and_left(ow);
  Theorem all=fol_all_intro(every,logic_curry(matched(tw,set_is_transitive(w))));
  Theorem os=matched(bool_implications_conjoin(trans,all),O(s));
  in_x=apply(fol_all_eliminate(logic_assume(guard),s),os);
  in_s=rewrite_back(bool_implications_conjoin(in_x,os),select_equation(s,X,predicate));
  Theorem irreflexive=logic_from_truth(guard,set_fact("membership-irreflexive",s,s,not(set_in(s,s))));
  return logic_refute(in_s,irreflexive);
}
static Theorem enumeration_recursion(void) {
  Symbol step=require_choice_step(state);
  Symbol body=term(step,ctx_lift(X),unary(boolean.P1,context.Bvar0));
  Symbol target=eq_value(enumeration(X,Y),term(step,X,graph(X,Y)));
  Theorem t=require_set_theory_theorem(state,set_theory_challenge("membership-recursion"));
  t=proof_equation(proof_instantiate(t,Y,body));
  t=proof_trans(t,opened(definition_require(state,&set_theory_challenge("membership-recursion")->recipe),Y,body));
  ThmBody eq=*get_thm(theory_node(get_thm(t)->f).definition);
  ThmBody rhs=*get_thm(theory_node(eq.y).definition);
  theory_require(rhs.f==context.Let,"recursion let result");
  t=proof_trans(t,proof_congruence(equality_axioms.Eq,proof_refl(eq.x),fol_value(rhs.x,rhs.y)));
  Theorem graph_open=opened(require_choice_enumeration_graph(state),X,Y);
  Theorem value_open=opened(require_choice_enumeration(state),ctx_lift(X),context.Bvar0);
  Theorem map_open=proof_congruence(sets.Image,proof_refl(Y),
    proof_congruence(boolean.Pair,proof_refl(context.Bvar0),value_open));
  graph_open=proof_trans(proof_trans(graph_open,fol_equal(get_thm(graph_open)->f,get_thm(map_open)->out)),map_open);
  Theorem expanded=proof_congruence(equality_axioms.Eq,opened(require_choice_enumeration(state),X,Y),
    proof_congruence(step,proof_refl(X),graph_open));
  Theorem result=proof_trans(proof_trans(t,fol_equal(get_thm(t)->f,get_thm(expanded)->f)),proof_symm(expanded));
  theory_require(get_thm(result)->f==target,"choice enumeration recursion statement");
  return result;
}
/* Named graph laws: no local functionality or domain derivation. */
static Theorem enumeration_graph(void) {
  Symbol body=enumeration(ctx_lift(X),context.Bvar0);
  Theorem function=proof_equation(fun_graph_function(state,Y,body));
  Theorem domain=fun_graph_domain(state,Y,body);
  return logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,function),logic_from_truth(boolean.True,domain)));
}

static Theorem cardinal_fact(const char *name,Symbol x,Symbol y,Symbol target) {
  return formula_fact(cardinal_challenge(name),require_cardinal_theorem,x,y,target);
}
static Theorem ite_selection(Symbol c,Symbol a,Symbol b,bool yes) {
  Symbol guard=yes?c:not(c);ConditionalEquation selection;
  if(yes) {
    Theorem t=proof_trans(ite_same_then(c,a,b,a),ite_diagonal(c,a));
    selection=conditional_selection(c,ite(c,a,b),a,t);
  } else {
    Theorem t=ite_rewrite(proof_refl(guard),proof_symm(ite_swap(c,b,a)),proof_refl(b));
    t=proof_trans(t,ite_same_then(guard,b,a,b));t=proof_trans(t,ite_diagonal(guard,b));
    selection=conditional_selection(guard,ite(c,a,b),b,t);
  }
  return conditional_predicate_with_round(selection,logic_proposition(guard));
}
static Theorem step_fresh_derive(Symbol a,Symbol g,Symbol unused) {
  (void)unused;Symbol operation=require_choice_step(state),remainder=require_choice_remainder(state);
  Symbol r=term(remainder,a,g),empty=eq_value(r,boolean.False);
  Symbol predicate=set_in(context.Bvar0,ctx_lift(r)),chosen=quant_choice(predicate);
  Symbol value=term(operation,a,g),guard=not(eq_value(value,a));
  Symbol target=and(set_in(value,a),not(set_in(value,fun_image(g))));
  Theorem def=opened(operation,a,g);
  Symbol raw=ite(empty,a,chosen);
  def=proof_trans(def,fol_equal(get_thm(def)->f,raw));
  Theorem cases=logic_from_truth(guard,proof_symm(bool_or_complement(empty)));
  Symbol left=and(guard,empty),right=and(guard,not(empty));
  Theorem eq=logic_weaken(left,ite_selection(empty,a,chosen,true));
  eq=logic_rewrite(eq,proof_congruence(equality_axioms.Eq,proof_symm(def),proof_refl(a)));
  Theorem first=logic_contradiction(eq,logic_extract(left,guard),target);
  Theorem exists=bool_implication_transitive(logic_extract(right,not(empty)),set_regularity(r));
  Symbol member=fol_witness(get_thm(exists)->y,true);
  Theorem parts=fol_exists_eliminate(exists);
  exists=fol_exists_intro(quant_exists(predicate),member,logic_and_left(parts));
  Theorem in_r=fol_exists_eliminate(exists);
  Theorem rem=set_theory_definition(remainder,a,g);
  Symbol body=not(set_in(context.Bvar0,ctx_lift(fun_image(g))));
  rem=proof_trans(rem,fol_equal(get_thm(rem)->f,set_select(a,body)));
  in_r=logic_rewrite(in_r,proof_congruence(sets.In,proof_refl(chosen),rem));
  parts=select_member(in_r,a,body,chosen);
  parts=matched(parts,and(set_in(chosen,a),not(set_in(chosen,fun_image(g)))));
  eq=logic_weaken(right,ite_selection(empty,a,chosen,false));
  eq=logic_rewrite(eq,proof_congruence(equality_axioms.Eq,proof_symm(def),proof_refl(chosen)));
  Theorem in_a=logic_eq_rewrite(logic_and_left(parts),logic_eq_argument(sets.In,logic_eq_symmetry(eq),a,false));
  Theorem absent=fol_predicate_congruence(logic_eq_symmetry(eq),not(set_in(context.Bvar0,ctx_lift(fun_image(g)))));
  Theorem second=bool_implications_conjoin(in_a,logic_eq_rewrite(logic_and_right(parts),absent));
  return logic_or_cases(cases,first,second);
}
static Theorem enumeration_fresh(void) {
  Symbol e=enumeration(X,Y),g=graph(X,Y),step=term(require_choice_step(state),X,g);
  Symbol guard=and(O(Y),not(eq_value(e,X)));
  Theorem rec=cardinal_fact("choice-enumeration-recursion",X,Y,eq_value(e,step));
  Theorem exact=eq_eliminate(proof_as_application(rec,equality_axioms.Eq,e,step));
  Theorem premise=logic_rewrite(logic_extract(guard,not(eq_value(e,X))),
    proof_congruence(boolean.Not,proof_congruence(equality_axioms.Eq,exact,proof_refl(X)),
                                  proof_congruence(equality_axioms.Eq,exact,proof_refl(X))));
  static const ProofRecipe recipe={.name="choice enumeration fresh step.v1",.arity=2,.derive=step_fresh_derive};
  Theorem result=bool_implication_transitive(premise,proof_recipe_apply(&recipe,X,g,Y));
  Theorem inside=proof_congruence(sets.In,exact,proof_refl(X));
  Theorem old=proof_congruence(sets.In,exact,proof_refl(fun_image(g)));
  Theorem changed=proof_congruence(boolean.And,inside,proof_congruence(boolean.Not,old,old));
  return rewrite_back(result,changed);
}

static Theorem enumeration_range_member(Symbol a,Symbol stage,Symbol index,Theorem member) {
  Symbol body=enumeration(ctx_lift(a),context.Bvar0);
  Symbol value=enumeration(a,index);
  Symbol edge=term(boolean.Pair,index,value),g=graph(a,stage),raw=fun_graph(state,stage,body);
  Symbol guard=get_thm(member)->x;
  Theorem law=fun_graph_membership(state,stage,body,edge);
  Theorem equal=logic_from_truth(guard,proof_equation(eq_reflexive(edge)));
  Theorem result=fol_exists_intro(get_thm(law)->f,index,bool_implications_conjoin(member,equal));
  result=rewrite_back(result,law);
  result=logic_rewrite(result,proof_congruence(sets.In,proof_refl(edge),fol_equal(raw,g)));
  return matched(fun_projection_member(g,edge,true,result),set_in(value,fun_image(g)));
}
static Theorem fresh_at(Symbol a,Symbol stage,Theorem ordinal,Theorem nonexhausted) {
  Symbol value=enumeration(a,stage),g=graph(a,stage);
  Symbol premise=and(O(stage),not(eq_value(value,a)));
  Symbol result=and(set_in(value,a),not(set_in(value,fun_image(g))));
  Theorem law=cardinal_fact("choice-enumeration-fresh",a,stage,term(boolean.Impl,premise,result));
  return bool_implication_transitive(matched(bool_implications_conjoin(ordinal,nonexhausted),premise),
    proof_as_application(law,boolean.Impl,premise,result));
}
/* A non-marker value has at most one ordinal preimage. */
static Theorem enumeration_unique_derive(Symbol a,Symbol x,Symbol y) {
  Symbol ex=enumeration(a,x),ey=enumeration(a,y),equal=eq_value(ex,ey);
  Symbol guard=and(and(O(x),O(y)),and(not(eq_value(ex,a)),equal)),target=eq_value(x,y);
  Symbol xy=set_in(x,y),yx=set_in(y,x),rest=term(boolean.Or,target,yx);
  Symbol ordered=term(boolean.Or,xy,rest),ordinals=and(O(x),O(y));
  Theorem law=set_fact("ordinal-comparison",x,y,term(boolean.Impl,ordinals,ordered));
  Theorem cases=bool_implication_transitive(logic_extract(guard,ordinals),
    proof_as_application(law,boolean.Impl,ordinals,ordered));
  Symbol left=and(guard,xy);
  Theorem eq=logic_extract(left,equal);
  Theorem neq=logic_extract(left,not(eq_value(ex,a)));
  Theorem neqy=fol_predicate_congruence(eq,not(eq_value(context.Bvar0,ctx_lift(a))));
  neqy=logic_eq_rewrite(neq,neqy);
  Theorem fresh=fresh_at(a,y,logic_extract(left,O(y)),neqy);
  Theorem old=enumeration_range_member(a,y,x,logic_extract(left,xy));
  old=logic_eq_rewrite(old,logic_eq_argument(sets.In,eq,fun_image(graph(a,y)),false));
  Theorem first=logic_contradiction(old,logic_and_right(fresh),target);
  Symbol right=and(guard,rest),same=and(right,target),greater=and(right,yx);
  Theorem second=logic_extract(same,target);
  fresh=fresh_at(a,x,logic_extract(greater,O(x)),logic_extract(greater,not(eq_value(ex,a))));
  old=enumeration_range_member(a,x,y,logic_extract(greater,yx));
  old=logic_eq_rewrite(old,logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(greater,equal)),fun_image(graph(a,x)),false));
  Theorem third=logic_contradiction(old,logic_and_right(fresh),target);
  return logic_or_cases(cases,first,logic_or_cases(logic_extract(right,rest),second,third));
}
static Theorem enumeration_unique(Symbol a,Symbol x,Symbol y,Theorem ox,Theorem oy,Theorem neq,Theorem equality) {
  static const ProofRecipe recipe={.name="choice enumeration unique ordinal preimage.v1",.arity=3,.derive=enumeration_unique_derive};
  Theorem premises=bool_implications_conjoin(bool_implications_conjoin(ox,oy),bool_implications_conjoin(neq,equality));
  return bool_implication_transitive(premises,proof_recipe_apply(&recipe,a,x,y));
}
static Symbol inverse_stage_predicate(Symbol a,Symbol value) {
  return and(O(context.Bvar0),eq_value(enumeration(ctx_lift(a),context.Bvar0),ctx_lift(value)));
}
static Symbol inverse_stage(Symbol a,Symbol value) { return quant_choice(inverse_stage_predicate(a,value)); }
static Theorem not_exists_and(Symbol a,Symbol b) {
  Symbol nb=not(b),imp=term(boolean.Impl,a,nb),atoms[]={a,b};
  Theorem t=proof_trans(quant_all_implies_definition(a,nb),quant_all_definition(imp));
  Theorem body=boolean_equation(not(imp),and(a,b),2,atoms);
  Theorem ex=proof_diagonal_congruence(quantifiers.Exists,body);
  ex=proof_trans(ex,proof_symm(quant_exists_and_definition(a,b)));
  return proof_symm(proof_trans(t,proof_diagonal_congruence(boolean.Not,ex)));
}
static Theorem enumeration_exhaustion(void) {
  Symbol existence=quant_exists_and(O(context.Bvar0),eq_value(enumeration(ctx_lift(X),context.Bvar0),ctx_lift(X)));
  Symbol guard=not(existence),body=inverse_stage(ctx_lift(X),context.Bvar0),range=set_image(X,body);
  Symbol every=quant_all_implies(O(context.Bvar0),set_in(context.Bvar0,ctx_lift(range)));
  Symbol alpha=fol_witness(every,false),local=and(guard,O(alpha)),value=enumeration(X,alpha);
  Theorem all=logic_rewrite(logic_extract(local,guard),not_exists_and(O(context.Bvar0),eq_value(enumeration(ctx_lift(X),context.Bvar0),ctx_lift(X))));
  Theorem neq=apply(fol_all_eliminate(all,alpha),logic_extract(local,O(alpha)));
  Theorem fresh=fresh_at(X,alpha,logic_extract(local,O(alpha)),neq);
  Symbol p=inverse_stage_predicate(X,value),chosen=inverse_stage(X,value);
  Theorem witness=bool_implications_conjoin(logic_extract(local,O(alpha)),
    logic_from_truth(local,proof_equation(eq_reflexive(value))));
  Theorem candidate=fol_exists_intro(quant_exists(p),alpha,witness);
  Theorem properties=fol_exists_eliminate(candidate);
  properties=matched(properties,and(O(chosen),eq_value(enumeration(X,chosen),value)));
  Theorem same=enumeration_unique(X,alpha,chosen,logic_extract(local,O(alpha)),logic_and_left(properties),neq,logic_eq_symmetry(logic_and_right(properties)));
  Theorem member=fol_exists_intro(get_thm(set_image_membership(alpha,X,body))->f,value,
    bool_implications_conjoin(logic_and_left(fresh),same));
  member=rewrite_back(member,set_image_membership(alpha,X,body));
  Theorem contains=fol_all_intro(every,logic_curry(member));
  Theorem denied=logic_from_truth(guard,cardinal_fact("ordinal-no-containing-set",range,range,not(every)));
  Theorem result=logic_refute(contains,denied);
  return proof_trans(result,proof_equation_symm(proof_instantiate(boolean.involution,existence,existence)));
}

static Theorem minimum_parts(Symbol predicate,Theorem existence) {
  Symbol challenge=definition_require(state,&set_theory_challenge("membership-minimum")->recipe);
  Symbol statement=get_thm(opened(challenge,predicate,predicate))->f;
  ThmBody h=*get_thm(theory_node(statement).definition);
  Theorem law=set_fact("membership-minimum",predicate,predicate,statement);
  return bool_implication_transitive(matched(existence,h.x),proof_as_application(law,boolean.Impl,h.x,h.y));
}
static Theorem length_valid(void) {
  Symbol length=unary(require_choice_length(state),X);
  Theorem def=opened(require_choice_length(state),X,X);
  ThmBody h=*get_thm(theory_node(get_thm(def)->f).definition);
  theory_require(h.f==require_membership_minimum(state),"choice length minimum");
  ThmBody predicate_parts=*get_thm(theory_node(h.x).definition);
  Theorem canonical=proof_congruence(boolean.And,set_theory_definition(require_ordinal(state),context.Bvar0,context.Bvar0),proof_refl(predicate_parts.y));
  canonical=proof_trans(fol_equal(h.x,get_thm(canonical)->out),canonical);
  Symbol predicate=get_thm(canonical)->f;
  def=proof_trans(def,proof_diagonal_congruence(require_membership_minimum(state),canonical));
  length=get_thm(def)->f;
  Theorem exists=cardinal_fact("choice-enumeration-exhaustion",X,X,quant_exists(predicate));
  Theorem parts=minimum_parts(predicate,logic_from_truth(boolean.True,exists));
  Theorem witness=logic_and_left(parts);
  Theorem evaluated=proof_trans(ite_round_definition(ctx_let(length,predicate)),fol_evaluate(length,predicate));
  witness=logic_rewrite(witness,evaluated);
  witness=matched(witness,and(O(length),eq_value(enumeration(X,length),X)));
  Symbol every=quant_all_implies(set_in(context.Bvar0,ctx_lift(length)),not(eq_value(enumeration(ctx_lift(X),context.Bvar0),ctx_lift(X))));
  Symbol b=fol_witness(every,false),guard=and(boolean.True,set_in(b,length)),equality=eq_value(enumeration(X,b),X);
  Theorem ob=ordinal_member(logic_weaken(guard,logic_and_left(witness)),logic_extract(guard,set_in(b,length)),length,b);
  Theorem denied=apply(fol_all_eliminate(logic_weaken(guard,logic_and_right(parts)),b),logic_extract(guard,set_in(b,length)));
  denied=matched(denied,not(and(O(b),equality)));
  Symbol atoms[]={O(b),equality};
  Symbol premise=and(O(b),not(and(O(b),equality)));
  Theorem cancel=boolean_tautology(term(boolean.Impl,premise,not(equality)),2,atoms);
  Theorem absent=bool_implication_transitive(bool_implications_conjoin(ob,denied),
    proof_as_application(cancel,boolean.Impl,premise,not(equality)));
  Theorem all=fol_all_intro(every,logic_curry(absent));
  return logic_close(bool_implications_conjoin(logic_and_left(witness),bool_implications_conjoin(logic_and_right(witness),all)));
}

/* Decode a graph edge once, retaining its index and value equation. */
static Theorem enumeration_edge(Symbol a,Symbol stage,Symbol edge,Theorem member,Symbol *index) {
  Symbol body=enumeration(ctx_lift(a),context.Bvar0);
  Theorem expansion=fol_equal(graph(a,stage),fun_graph(state,stage,body));
  member=logic_rewrite(member,proof_congruence(sets.In,proof_refl(edge),expansion));
  return fun_graph_witness(state,stage,body,edge,member,index);
}
static Symbol stages_nonexhausted(Symbol a,Symbol stage) {
  return quant_all_implies(set_in(context.Bvar0,ctx_lift(stage)),not(eq_value(enumeration(ctx_lift(a),context.Bvar0),ctx_lift(a))));
}
static Theorem enumeration_injective_before_derive(Symbol a,Symbol stage,Symbol unused) {
  (void)unused;
  Symbol assumption=and(O(stage),stages_nonexhausted(a,stage));
  Theorem ordinal=logic_extract(assumption,O(stage)),all=logic_extract(assumption,stages_nonexhausted(a,stage));
  Symbol g=graph(a,stage),conditions=fun_injective_conditions(g);
  ThmBody parts=*get_thm(theory_node(conditions).definition),uniqueness=*get_thm(theory_node(parts.y).definition);
  Symbol goal=uniqueness.y,w=fol_witness(goal,false),e=unary(boolean.P0,w),d=unary(boolean.P1,w);
  Symbol members=and(set_in(e,g),set_in(d,g)),key=eq_value(unary(boolean.P1,e),unary(boolean.P1,d));
  Symbol guard=and(and(get_thm(ordinal)->x,members),key),x,y;
  Theorem first=enumeration_edge(a,stage,e,logic_extract(guard,set_in(e,g)),&x);
  Theorem second=enumeration_edge(a,stage,d,logic_extract(guard,set_in(d,g)),&y);
  Theorem ox=ordinal_member(logic_weaken(guard,ordinal),logic_and_left(first),stage,x);
  Theorem oy=ordinal_member(logic_weaken(guard,ordinal),logic_and_left(second),stage,y);
  Theorem neq=apply(fol_all_eliminate(logic_weaken(guard,all),x),logic_and_left(first));
  Theorem ex=matched(logic_eq_argument(boolean.P1,logic_and_right(first),e,false),eq_value(unary(boolean.P1,e),enumeration(a,x)));
  Theorem ey=matched(logic_eq_argument(boolean.P1,logic_and_right(second),d,false),eq_value(unary(boolean.P1,d),enumeration(a,y)));
  Theorem equal=logic_eq_transitive(logic_eq_symmetry(ex),logic_extract(guard,key));
  equal=logic_eq_transitive(equal,ey);
  Theorem same=enumeration_unique(a,x,y,ox,oy,neq,equal);
  ex=matched(logic_eq_argument(boolean.P0,logic_and_right(first),e,false),eq_value(unary(boolean.P0,e),x));
  ey=matched(logic_eq_argument(boolean.P0,logic_and_right(second),d,false),eq_value(unary(boolean.P0,d),y));
  same=logic_eq_transitive(logic_eq_transitive(ex,same),logic_eq_symmetry(ey));
  Theorem injective=fol_all_intro(goal,logic_curry(logic_curry(same)));
  Symbol body=enumeration(ctx_lift(a),context.Bvar0);
  Theorem function=logic_from_truth(get_thm(ordinal)->x,proof_equation(fun_graph_function(state,stage,body)));
  function=matched(function,fun_function(g));
  Theorem result=bool_implications_conjoin(logic_and_left(function),bool_implications_conjoin(logic_and_right(function),injective));
  return logic_rewrite_reverse(result,fun_injective_criteria(g));
}
static Theorem enumeration_injective_before(Symbol a,Symbol stage,Theorem ordinal,Theorem all) {
  static const ProofRecipe recipe={.name="choice enumeration injective before exhaustion.v1",.arity=2,.derive=enumeration_injective_before_derive};
  return bool_implication_transitive(bool_implications_conjoin(ordinal,all),proof_recipe_apply(&recipe,a,stage,Y));
}
/* Discharge only the last conjunct of a guarded contradiction. */
static Theorem refute_last(Theorem positive,Theorem negative) {
  ThmBody guard=*get_thm(theory_node(get_thm(positive)->x).definition);
  theory_require(guard.f==boolean.And,"refute final assumption");
  Symbol atoms[]={guard.x,guard.y},result=term(boolean.Impl,guard.x,not(guard.y));
  Theorem equation=boolean_equation(not(and(guard.x,guard.y)),result,2,atoms);
  return proof_as_application(proof_trans(proof_equation(logic_refute(positive,negative)),equation),boolean.Impl,guard.x,not(guard.y));
}
/* A missing member forces a nonempty remainder and a selected value in a,
 * contradicting the exhaustion marker a (regularity gives a not in a). */
static Theorem exhausted_range_derive(Symbol a,Symbol g,Symbol unused) {
  (void)unused;
  Theorem exhausted=logic_assume(eq_value(term(require_choice_step(state),a,g),a));
  Symbol guard=get_thm(exhausted)->x,range=fun_image(g),w=set_subset_witness(a,range),local=and(guard,set_in(w,a));
  Symbol missing=not(set_in(w,range)),bad=and(local,missing);
  Symbol body=not(set_in(context.Bvar0,ctx_lift(range))),rem=term(require_choice_remainder(state),a,g);
  Theorem remdef=set_theory_definition(require_choice_remainder(state),a,g);
  remdef=proof_trans(remdef,fol_equal(get_thm(remdef)->f,set_select(a,body)));
  Theorem member=rewrite_back(bool_implications_conjoin(logic_extract(bad,set_in(w,a)),logic_extract(bad,missing)),select_equation(w,a,body));
  member=logic_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(w),remdef));
  Symbol empty=eq_value(rem,boolean.False),eg=and(bad,empty);
  Theorem impossible=logic_eq_rewrite(logic_weaken(eg,member),logic_eq_argument(sets.In,logic_extract(eg,empty),w,true));
  Theorem nonempty=refute_last(impossible,logic_from_truth(eg,proof_trans(boolean_tautology(not(boolean.False),0,NULL),proof_symm(proof_diagonal_congruence(boolean.Not,set_empty(w))))));
  Symbol predicate=set_in(context.Bvar0,ctx_lift(rem));
  Theorem exists=fol_exists_intro(quant_exists(predicate),w,member);
  Theorem chosen=fol_exists_eliminate(exists);Symbol c=quant_choice(predicate);
  chosen=matched(chosen,set_in(c,rem));
  Theorem inside=logic_rewrite(chosen,proof_congruence(sets.In,proof_refl(c),remdef));
  inside=logic_and_left(select_member(inside,a,body,c));
  Theorem select=bool_implication_transitive(nonempty,ite_selection(empty,a,c,false));
  select=logic_rewrite(select,proof_congruence(equality_axioms.Eq,proof_symm(opened(require_choice_step(state),a,g)),proof_refl(c)));
  Theorem ca=logic_eq_transitive(logic_eq_symmetry(select),logic_weaken(bad,exhausted));
  inside=logic_eq_rewrite(inside,logic_eq_argument(sets.In,ca,a,false));
  Theorem denied=logic_from_truth(bad,set_fact("membership-irreflexive",a,a,not(set_in(a,a))));
  Theorem nomissing=refute_last(inside,denied);
  Theorem inrange=logic_rewrite(nomissing,proof_equation_symm(proof_instantiate(boolean.involution,set_in(w,range),set_in(w,range))));
  return set_subset_intro(a,range,logic_curry(inrange));
}
static Theorem exhausted_range(Symbol a,Symbol g,Theorem exhausted) {
  static const ProofRecipe recipe={.name="choice exhausted range.v1",.arity=2,.derive=exhausted_range_derive};
  return bool_implication_transitive(exhausted,proof_recipe_apply(&recipe,a,g,Y));
}
static Theorem enumeration_injective(void) {
  Symbol a=X,stage=Y,value=enumeration(a,stage),guard=and(O(stage),not(eq_value(value,a)));
  Theorem ordinal=logic_extract(guard,O(stage));
  Theorem fresh=fresh_at(a,stage,ordinal,logic_extract(guard,not(eq_value(value,a))));
  Symbol every=stages_nonexhausted(a,stage),x=fol_witness(every,false);
  Symbol local=and(guard,set_in(x,stage)),exhausted=eq_value(enumeration(a,x),a),bad=and(local,exhausted);
  Symbol gx=graph(a,x),step=term(require_choice_step(state),a,gx);
  Theorem rec=logic_from_truth(bad,cardinal_fact("choice-enumeration-recursion",a,x,eq_value(enumeration(a,x),step)));
  Theorem done=logic_eq_transitive(logic_eq_symmetry(rec),logic_extract(bad,exhausted));
  Theorem coverage=exhausted_range(a,gx,done);
  Theorem inrange=apply(logic_from_truth(bad,proof_equation(set_subset_eliminate(value,a,fun_image(gx)))),coverage);
  inrange=apply(inrange,logic_weaken(bad,logic_and_left(fresh)));
  Symbol edge,index;
  Theorem origin=fun_projection_witness(gx,value,true,inrange,&edge);
  Theorem decoded=enumeration_edge(a,x,edge,logic_and_left(origin),&index);
  Theorem index_stage=set_theory_transitive_member(stage,x,index,logic_weaken(bad,logic_and_left(ordinal)),logic_extract(bad,set_in(x,stage)),logic_and_left(decoded));
  Theorem old=enumeration_range_member(a,stage,index,index_stage);
  Theorem edge_value=matched(logic_eq_argument(boolean.P1,logic_and_right(decoded),edge,false),eq_value(unary(boolean.P1,edge),enumeration(a,index)));
  Theorem equal=logic_eq_transitive(logic_and_right(origin),edge_value);
  old=logic_eq_rewrite(old,logic_eq_argument(sets.In,logic_eq_symmetry(equal),fun_image(graph(a,stage)),false));
  Theorem absent=refute_last(old,logic_weaken(bad,logic_and_right(fresh)));
  Theorem all=fol_all_intro(every,logic_curry(absent));
  return enumeration_injective_before(a,stage,ordinal,all);
}

static Theorem enumeration_bijection(void) {
  Symbol a=X,l=unary(require_choice_length(state),a),g=graph(a,l),every=stages_nonexhausted(a,l);
  Symbol valid=and(O(l),and(eq_value(enumeration(a,l),a),every));
  Theorem length=logic_from_truth(boolean.True,cardinal_fact("choice-length-valid",a,a,valid));
  Theorem ordinal=logic_and_left(length),rest=logic_and_right(length),all=logic_and_right(rest);
  Theorem injection=enumeration_injective_before(a,l,ordinal,all);
  Symbol range=fun_image(g),w=set_subset_witness(range,a),guard=and(boolean.True,set_in(w,range)),edge,index;
  Theorem origin=fun_projection_witness(g,w,true,logic_extract(guard,set_in(w,range)),&edge);
  Theorem decoded=enumeration_edge(a,l,edge,logic_and_left(origin),&index);
  Theorem oi=ordinal_member(logic_weaken(guard,ordinal),logic_and_left(decoded),l,index);
  Theorem neq=apply(fol_all_eliminate(logic_weaken(guard,all),index),logic_and_left(decoded));
  Theorem fresh=fresh_at(a,index,oi,neq);
  Theorem value=matched(logic_eq_argument(boolean.P1,logic_and_right(decoded),edge,false),eq_value(unary(boolean.P1,edge),enumeration(a,index)));
  value=logic_eq_transitive(logic_and_right(origin),value);
  Theorem member=logic_eq_rewrite(logic_and_left(fresh),logic_eq_argument(sets.In,logic_eq_symmetry(value),a,false));
  Theorem subset=set_subset_intro(range,a,logic_curry(member));
  Symbol step=term(require_choice_step(state),a,g);
  Theorem recursion=logic_from_truth(boolean.True,cardinal_fact("choice-enumeration-recursion",a,l,eq_value(enumeration(a,l),step)));
  Theorem exhausted=logic_eq_transitive(logic_eq_symmetry(recursion),logic_and_left(rest));
  Theorem reverse=exhausted_range(a,g,exhausted);
  Theorem image=logic_rewrite(bool_implications_conjoin(subset,reverse),set_extensionality(range,a));
  Symbol function_domain=and(fun_function(g),eq_value(fun_domain(g),l));
  Theorem domain=logic_and_right(logic_from_truth(boolean.True,cardinal_fact("choice-enumeration-graph",a,l,function_domain)));
  return logic_close(bool_implications_conjoin(injection,bool_implications_conjoin(domain,image)));
}

/* Keep graph witnesses explicit, and share orientation changes independently
 * of the particular enumeration used to establish equipotence. */
static Symbol equipotent(Symbol a,Symbol b) {
  Symbol w=context.Bvar0;
  return quant_exists_and(fun_injective(w),and(eq_value(fun_domain(w),ctx_lift(a)),eq_value(fun_image(w),ctx_lift(b))));
}
static Theorem equipotent_intro(Symbol a,Symbol b,Symbol g,Theorem parts) {
  return fol_exists_intro(equipotent(a,b),g,parts);
}
static Theorem equipotent_symmetry_derive(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol guard=equipotent(a,b),g=fol_witness(guard,true),inv=fun_inverse(g);
  Theorem parts=fol_exists_eliminate(logic_assume(guard));
  parts=matched(parts,and(fun_injective(g),and(eq_value(fun_domain(g),a),eq_value(fun_image(g),b))));
  Theorem inverse_law=fun_inverse_injective(g);
  Theorem injective=bool_implication_transitive(matched(logic_and_left(parts),get_thm(inverse_law)->x),inverse_law);
  Theorem projections=logic_from_truth(guard,fun_inverse_projections(g));
  Theorem sizes=logic_and_right(parts);
  Theorem domain=logic_eq_transitive(logic_and_left(projections),logic_and_right(sizes));
  Theorem image=logic_eq_transitive(logic_and_right(projections),logic_and_left(sizes));
  return equipotent_intro(b,a,inv,bool_implications_conjoin(injective,bool_implications_conjoin(domain,image)));
}
static Theorem equipotent_symmetry(Symbol a,Symbol b,Theorem fact) {
  static const ProofRecipe recipe={.name="equipotence symmetry.v1",.arity=2,.derive=equipotent_symmetry_derive};
  return bool_implication_transitive(matched(fact,equipotent(a,b)),proof_recipe_apply(&recipe,a,b,Y));
}
static Theorem ordinal_representative(void) {
  Symbol a=X,l=unary(require_choice_length(state),a),g=graph(a,l);
  Symbol bijection=and(fun_injective(g),and(eq_value(fun_domain(g),l),eq_value(fun_image(g),a)));
  Theorem parts=logic_from_truth(boolean.True,cardinal_fact("choice-enumeration-bijection",a,a,bijection));
  Theorem equivalent=equipotent_intro(l,a,g,parts);
  equivalent=equipotent_symmetry(l,a,equivalent);
  Symbol valid=and(O(l),and(eq_value(enumeration(a,l),a),stages_nonexhausted(a,l)));
  Theorem ordinal=logic_and_left(logic_from_truth(boolean.True,cardinal_fact("choice-length-valid",a,a,valid)));
  Symbol result=quant_exists_and(O(context.Bvar0),equipotent(ctx_lift(a),context.Bvar0));
  return logic_close(fol_exists_intro(result,l,bool_implications_conjoin(ordinal,equivalent)));
}

typedef struct { Symbol a,b,g;Theorem parts; } Bijection;
static Bijection bijection_witness(Symbol a,Symbol b,Theorem equivalent) {
  equivalent=matched(equivalent,equipotent(a,b));
  Symbol g=fol_witness(get_thm(equivalent)->y,true);
  Theorem parts=fol_exists_eliminate(equivalent);
  parts=matched(parts,and(fun_injective(g),and(eq_value(fun_domain(g),a),eq_value(fun_image(g),b))));
  return (Bijection){a,b,g,parts};
}
static Theorem bijection_at(Bijection f,Symbol x,Theorem member) {
  Symbol guard=get_thm(member)->x;
  Theorem parts=logic_weaken(guard,f.parts),sizes=logic_and_right(parts);
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_left(sizes)),x,true));
  Theorem function=logic_and_left(logic_and_left(parts));
  Theorem edgeLaw=fun_apply_edge(f.g,x);
  Theorem edge=bool_implication_transitive(matched(bool_implications_conjoin(function,member),get_thm(edgeLaw)->x),edgeLaw);
  Symbol value=fun_apply(f.g,x),p=term(boolean.Pair,x,value);
  Theorem range=matched(fun_projection_member(f.g,p,true,edge),set_in(value,fun_image(f.g)));
  range=logic_eq_rewrite(range,logic_eq_argument(sets.In,logic_and_right(sizes),value,true));
  return bool_implications_conjoin(edge,range);
}
static Theorem bijection_preimage(Bijection f,Symbol z,Theorem member,Symbol *x) {
  Symbol guard=get_thm(member)->x,e;
  Theorem parts=logic_weaken(guard,f.parts),sizes=logic_and_right(parts);
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(sizes)),z,true));
  Theorem origin=fun_projection_witness(f.g,z,true,member,&e);
  Theorem function=logic_and_left(logic_and_left(parts));
  Theorem shapeLaw=fun_edge_description(f.g,e);
  Theorem shape=bool_implication_transitive(matched(bool_implications_conjoin(function,logic_and_left(origin)),get_thm(shapeLaw)->x),shapeLaw);
  *x=unary(boolean.P0,e);
  Theorem value=fol_object_congruence(shape,unary(boolean.P1,context.Bvar0));
  value=logic_eq_transitive(logic_and_right(origin),value);
  Theorem domain=fun_projection_member(f.g,e,false,logic_and_left(origin));
  domain=fol_eq_rewrite_bounded(domain,logic_eq_argument(sets.In,logic_and_left(sizes),*x,true),NULL);
  value=matched(value,eq_value(z,fun_apply(f.g,*x)));
  return bool_implications_conjoin(domain,value);
}
static Symbol composed_body(Symbol g,Symbol h) {
  return fun_apply(ctx_lift(h),fun_apply(ctx_lift(g),context.Bvar0));
}
static Bijection compose_bijections(Bijection f,Bijection h) {
  Symbol a=f.a,c=h.b,guard=get_thm(f.parts)->x;
  theory_require(f.b==h.a && get_thm(h.parts)->x==guard,"bijection composition endpoints and guard");
  Symbol body=composed_body(f.g,h.g),g=fun_graph(state,a,body);
  Symbol conditions=fun_injective_conditions(g);
  ThmBody split=*get_thm(theory_node(conditions).definition),u=*get_thm(theory_node(split.y).definition);
  Symbol goal=u.y,w=fol_witness(goal,false),e=unary(boolean.P0,w),d=unary(boolean.P1,w);
  Symbol key=eq_value(unary(boolean.P1,e),unary(boolean.P1,d));
  Symbol local=and(and(guard,and(set_in(e,g),set_in(d,g))),key),x,y;
  Theorem left=fun_graph_witness(state,a,body,e,logic_extract(local,set_in(e,g)),&x);
  Theorem right=fun_graph_witness(state,a,body,d,logic_extract(local,set_in(d,g)),&y);
  Theorem lx=bijection_at(f,x,logic_and_left(left)),ry=bijection_at(f,y,logic_and_left(right));
  Symbol fx=fun_apply(f.g,x),fy=fun_apply(f.g,y);
  Theorem ex=fol_object_congruence(logic_and_right(left),unary(boolean.P1,context.Bvar0));
  Theorem ey=fol_object_congruence(logic_and_right(right),unary(boolean.P1,context.Bvar0));
  Theorem same=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(ex),logic_extract(local,key)),ey);
  Theorem hd=logic_and_left(logic_and_right(logic_weaken(local,h.parts)));
  Theorem hx=logic_eq_rewrite(logic_and_right(lx),logic_eq_argument(sets.In,logic_eq_symmetry(hd),fx,true));
  Theorem hy=logic_eq_rewrite(logic_and_right(ry),logic_eq_argument(sets.In,logic_eq_symmetry(hd),fy,true));
  Theorem hp=bool_implications_conjoin(logic_and_left(logic_weaken(local,h.parts)),bool_implications_conjoin(bool_implications_conjoin(hx,hy),same));
  Theorem cancel=fun_injective_values(h.g,fx,fy);
  same=bool_implication_transitive(matched(hp,get_thm(cancel)->x),cancel);
  Theorem fd=logic_and_left(logic_and_right(logic_weaken(local,f.parts)));
  Theorem dx=logic_eq_rewrite(logic_and_left(left),logic_eq_argument(sets.In,logic_eq_symmetry(fd),x,true));
  Theorem dy=logic_eq_rewrite(logic_and_left(right),logic_eq_argument(sets.In,logic_eq_symmetry(fd),y,true));
  Theorem fp=bool_implications_conjoin(logic_and_left(logic_weaken(local,f.parts)),bool_implications_conjoin(bool_implications_conjoin(dx,dy),same));
  cancel=fun_injective_values(f.g,x,y);
  same=bool_implication_transitive(matched(fp,get_thm(cancel)->x),cancel);
  ex=fol_object_congruence(logic_and_right(left),unary(boolean.P0,context.Bvar0));
  ey=fol_object_congruence(logic_and_right(right),unary(boolean.P0,context.Bvar0));
  same=logic_eq_transitive(logic_eq_transitive(ex,same),logic_eq_symmetry(ey));
  Theorem all=fol_all_intro(goal,logic_curry(logic_curry(same)));
  Theorem function=logic_from_truth(guard,fun_graph_function(state,a,body));
  Theorem injective=bool_implications_conjoin(logic_and_left(function),bool_implications_conjoin(logic_and_right(function),all));
  injective=logic_rewrite_reverse(injective,fun_injective_criteria(g));
  Symbol range=fun_image(g),z=set_subset_witness(range,c);local=and(guard,set_in(z,range));
  Theorem origin=fun_projection_witness(g,z,true,logic_extract(local,set_in(z,range)),&e);
  left=fun_graph_witness(state,a,body,e,logic_and_left(origin),&x);
  lx=bijection_at(f,x,logic_and_left(left));
  Theorem mapped=bijection_at(h,fun_apply(f.g,x),logic_and_right(lx));
  ex=fol_object_congruence(logic_and_right(left),unary(boolean.P1,context.Bvar0));
  ex=matched(ex,eq_value(unary(boolean.P1,e),fun_apply(h.g,fun_apply(f.g,x))));
  ex=logic_eq_transitive(logic_and_right(origin),ex);
  Theorem member=logic_eq_rewrite(logic_and_right(mapped),logic_eq_argument(sets.In,logic_eq_symmetry(ex),c,false));
  Theorem forward=set_subset_intro(range,c,logic_curry(member));
  z=set_subset_witness(c,range);local=and(guard,set_in(z,c));
  Theorem hz=bijection_preimage(h,z,logic_extract(local,set_in(z,c)),&y);
  Theorem fy0=bijection_preimage(f,y,logic_and_left(hz),&x);
  Theorem hyfx=fol_object_congruence(logic_and_right(fy0),fun_apply(ctx_lift(h.g),context.Bvar0));
  hyfx=matched(hyfx,eq_value(fun_apply(h.g,y),fun_apply(h.g,fun_apply(f.g,x))));
  Theorem zfx=logic_eq_transitive(logic_and_right(hz),hyfx);
  Symbol value=fun_apply(h.g,fun_apply(f.g,x));e=term(boolean.Pair,x,value);
  Theorem eq=logic_from_truth(local,proof_equation(eq_reflexive(e)));
  Theorem law=fun_graph_membership(state,a,body,e);
  member=fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(logic_and_left(fy0),eq));
  member=rewrite_back(member,law);
  member=matched(fun_projection_member(g,e,true,member),set_in(value,range));
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(zfx),range,false));
  Theorem backward=set_subset_intro(c,range,logic_curry(member));
  Theorem image=logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(range,c));
  Theorem domain=logic_from_truth(guard,fun_graph_domain(state,a,body));
  return (Bijection){a,c,g,bool_implications_conjoin(injective,bool_implications_conjoin(domain,image))};
}
static Theorem equipotent_transitive_derive(Symbol a,Symbol b,Symbol c) {
  Symbol guard=and(equipotent(a,b),equipotent(b,c));
  Bijection f=bijection_witness(a,b,logic_extract(guard,equipotent(a,b)));
  Bijection h=bijection_witness(b,c,logic_extract(guard,equipotent(b,c)));
  Bijection composed=compose_bijections(f,h);
  return equipotent_intro(a,c,composed.g,composed.parts);
}
static Theorem equipotent_transitive(Symbol a,Symbol b,Symbol c,Theorem ab,Theorem bc) {
  static const ProofRecipe recipe={.name="equipotence transitivity.v1",.arity=3,.derive=equipotent_transitive_derive};
  Theorem premise=bool_implications_conjoin(matched(ab,equipotent(a,b)),matched(bc,equipotent(b,c)));
  return bool_implication_transitive(premise,proof_recipe_apply(&recipe,a,b,c));
}

static Symbol cardinality(Symbol a) { return unary(require_cardinality(state),a); }
static Symbol cardinal_predicate(Symbol a) { return and(O(context.Bvar0),equipotent(context.Bvar0,ctx_lift(a))); }
static Symbol cardinal_minimal(Symbol a,Symbol c) {
  return quant_all_implies(set_in(context.Bvar0,ctx_lift(c)),not(cardinal_predicate(a)));
}
/* The minimum theorem supplies both validity of its witness and exclusion of
 * smaller candidates. Keep the predicate canonical across its binder. */
static Theorem cardinal_minimum_derive(Symbol a,Symbol unused,Symbol ignored) {
  (void)unused;(void)ignored;
  Symbol c=cardinality(a),predicate=cardinal_predicate(a),l=unary(require_choice_length(state),a),g=graph(a,l);
  Symbol bijection=and(fun_injective(g),and(eq_value(fun_domain(g),l),eq_value(fun_image(g),a)));
  Theorem bij=logic_from_truth(boolean.True,cardinal_fact("choice-enumeration-bijection",a,a,bijection));
  Theorem equivalent=equipotent_intro(l,a,g,bij);
  Symbol valid=and(O(l),and(eq_value(enumeration(a,l),a),stages_nonexhausted(a,l)));
  Theorem ordinal=logic_and_left(logic_from_truth(boolean.True,cardinal_fact("choice-length-valid",a,a,valid)));
  Theorem exists=fol_exists_intro(quant_exists(predicate),l,bool_implications_conjoin(ordinal,equivalent));
  Theorem parts=minimum_parts(predicate,exists);
  Symbol minimum=unary(require_membership_minimum(state),predicate);
  Theorem evaluation=proof_trans(ite_round_definition(ctx_let(minimum,predicate)),fol_evaluate(minimum,predicate));
  Theorem witness=logic_rewrite(logic_and_left(parts),evaluation);
  witness=matched(witness,and(O(minimum),equipotent(minimum,a)));
  Theorem all=matched(logic_and_right(parts),cardinal_minimal(a,minimum));
  Theorem result=logic_close(bool_implications_conjoin(witness,all));
  Symbol target=and(and(O(c),equipotent(c,a)),cardinal_minimal(a,c));
  return proof_trans(result,fol_equal(get_thm(result)->f,target));
}
static Theorem cardinal_minimum(Symbol a) {
  static const ProofRecipe recipe={.name="cardinality minimum properties.v1",.arity=1,.equation=true,.derive=cardinal_minimum_derive};
  return proof_recipe_apply(&recipe,a,Y,Y);
}
static Theorem ordinal_member_subset(Symbol a,Symbol b,Theorem ordinal,Theorem member) {
  Symbol guard=get_thm(ordinal)->x,w=set_subset_witness(a,b),local=and(guard,set_in(w,a));
  Theorem result=set_theory_transitive_member(b,a,w,logic_weaken(local,logic_and_left(ordinal)),logic_weaken(local,member),logic_extract(local,set_in(w,a)));
  return set_subset_intro(a,b,logic_curry(result));
}
static Theorem cardinality_least(void) {
  Symbol a=X,b=Y,c=cardinality(a),guard=and(O(b),equipotent(a,b));
  Theorem minimum=logic_from_truth(guard,cardinal_minimum(a));
  Theorem oc=logic_and_left(logic_and_left(minimum)),ob=logic_extract(guard,O(b));
  Symbol ordinals=and(O(c),O(b)),equal=eq_value(c,b),cb=set_in(c,b),bc=set_in(b,c);
  Symbol rest=term(boolean.Or,equal,bc),cases=term(boolean.Or,cb,rest),target=set_subset(c,b);
  Theorem compare=set_fact("ordinal-comparison",c,b,term(boolean.Impl,ordinals,cases));
  Theorem split=bool_implication_transitive(bool_implications_conjoin(oc,ob),proof_as_application(compare,boolean.Impl,ordinals,cases));
  Symbol left=and(guard,cb),right=and(guard,rest),same=and(right,equal),greater=and(right,bc);
  Theorem first=ordinal_member_subset(c,b,logic_weaken(left,ob),logic_extract(left,cb));
  Theorem second=logic_from_truth(same,proof_equation(set_subset_reflexive(b)));
  second=logic_eq_rewrite(second,fol_predicate_congruence(logic_eq_symmetry(logic_extract(same,equal)),set_subset(context.Bvar0,ctx_lift(b))));
  Theorem denied=apply(fol_all_eliminate(logic_weaken(greater,logic_and_right(minimum)),b),logic_extract(greater,bc));
  denied=matched(denied,not(and(O(b),equipotent(b,a))));
  Theorem equivalent=equipotent_symmetry(a,b,logic_extract(greater,equipotent(a,b)));
  Theorem positive=bool_implications_conjoin(logic_weaken(greater,ob),equivalent);
  Theorem third=logic_contradiction(positive,denied,target);
  return logic_or_cases(split,first,logic_or_cases(logic_extract(right,rest),second,third));
}

static Theorem equipotent_reflexive_derive(Symbol a,Symbol unused,Symbol ignored) {
  (void)unused;(void)ignored;
  Symbol body=context.Bvar0,g=fun_graph(state,a,body);
  Symbol conditions=fun_injective_conditions(g);
  ThmBody c=*get_thm(theory_node(conditions).definition),u=*get_thm(theory_node(c.y).definition);
  Symbol goal=u.y,w=fol_witness(goal,false),e=unary(boolean.P0,w),d=unary(boolean.P1,w);
  Symbol key=eq_value(unary(boolean.P1,e),unary(boolean.P1,d));
  Symbol guard=and(and(boolean.True,and(set_in(e,g),set_in(d,g))),key);
  Theorem values[2];Symbol edges[]={e,d};
  for(unsigned i=0;i<2;++i) {
    Theorem origin=logic_rewrite(logic_extract(guard,set_in(edges[i],g)),fun_graph_membership(state,a,body,edges[i]));
    origin=fol_exists_eliminate(origin);
    Theorem eq=logic_and_right(origin);
    Theorem first=fol_object_congruence(eq,unary(boolean.P0,context.Bvar0));
    Theorem second=fol_object_congruence(eq,unary(boolean.P1,context.Bvar0));
    values[i]=logic_eq_transitive(first,logic_eq_symmetry(second));
  }
  Theorem equal=logic_eq_transitive(logic_eq_transitive(values[0],logic_extract(guard,key)),logic_eq_symmetry(values[1]));
  Theorem all=fol_all_intro(goal,logic_curry(logic_curry(equal)));
  Theorem function=logic_from_truth(boolean.True,fun_graph_function(state,a,body));
  Theorem injective=bool_implications_conjoin(logic_and_left(function),bool_implications_conjoin(logic_and_right(function),all));
  injective=logic_rewrite_reverse(injective,fun_injective_criteria(g));
  Theorem domain=logic_from_truth(boolean.True,fun_graph_domain(state,a,body));
  Theorem result=equipotent_intro(a,a,g,bool_implications_conjoin(injective,bool_implications_conjoin(domain,logic_from_truth(boolean.True,fun_graph_identity_range(state,a)))));
  return logic_close(result);
}
static Theorem equipotent_reflexive(Symbol a) {
  static const ProofRecipe recipe={.name="equipotence reflexivity.v1",.arity=1,.equation=true,.derive=equipotent_reflexive_derive};
  return proof_recipe_apply(&recipe,a,Y,Y);
}
static Symbol cardinal(Symbol a) {
  return and(O(a),quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),not(equipotent(context.Bvar0,ctx_lift(a)))));
}
static Theorem cardinality_fixed(void) {
  Symbol a=X,c=cardinality(a),guard=cardinal(a);
  Theorem oa=logic_and_left(logic_assume(guard));
  Theorem minimum=logic_from_truth(guard,cardinal_minimum(a));
  Theorem oc=logic_and_left(logic_and_left(minimum));
  Symbol ordinals=and(O(c),O(a)),equal=eq_value(c,a),ca=set_in(c,a),ac=set_in(a,c);
  Symbol rest=term(boolean.Or,equal,ac),cases=term(boolean.Or,ca,rest);
  Theorem law=set_fact("ordinal-comparison",c,a,term(boolean.Impl,ordinals,cases));
  Theorem split=bool_implication_transitive(bool_implications_conjoin(oc,oa),proof_as_application(law,boolean.Impl,ordinals,cases));
  Symbol left=and(guard,ca),right=and(guard,rest),same=and(right,equal),greater=and(right,ac);
  Theorem denied=apply(fol_all_eliminate(logic_weaken(left,logic_and_right(logic_assume(guard))),c),logic_extract(left,ca));
  denied=matched(denied,not(equipotent(c,a)));
  Theorem first=logic_contradiction(logic_weaken(left,logic_and_right(logic_and_left(minimum))),denied,equal);
  denied=apply(fol_all_eliminate(logic_weaken(greater,logic_and_right(minimum)),a),logic_extract(greater,ac));
  denied=matched(denied,not(and(O(a),equipotent(a,a))));
  Theorem positive=bool_implications_conjoin(logic_weaken(greater,oa),logic_from_truth(greater,equipotent_reflexive(a)));
  Theorem third=logic_contradiction(positive,denied,equal);
  return logic_or_cases(split,first,logic_or_cases(logic_extract(right,rest),logic_extract(same,equal),third));
}

static Theorem cardinality_valid(void) {
  Symbol a=X,c=cardinality(a);
  Theorem minimum=logic_from_truth(boolean.True,cardinal_minimum(a));
  Theorem witness=logic_and_left(minimum),ordinal=logic_and_left(witness),equivalent=logic_and_right(witness);
  Symbol all=quant_all_implies(set_in(context.Bvar0,ctx_lift(c)),not(equipotent(context.Bvar0,ctx_lift(c))));
  Symbol b=fol_witness(all,false),local=and(boolean.True,set_in(b,c)),equal=equipotent(b,c),bad=and(local,equal);
  Theorem ob=ordinal_member(logic_weaken(bad,ordinal),logic_extract(bad,set_in(b,c)),c,b);
  Theorem ba=equipotent_transitive(b,c,a,logic_extract(bad,equal),logic_weaken(bad,equivalent));
  Theorem denied=apply(fol_all_eliminate(logic_weaken(bad,logic_and_right(minimum)),b),logic_extract(bad,set_in(b,c)));
  denied=matched(denied,not(and(O(b),equipotent(b,a))));
  Theorem absent=refute_last(bool_implications_conjoin(ob,ba),denied);
  Theorem minimal=fol_all_intro(all,logic_curry(absent));
  Theorem iscardinal=bool_implications_conjoin(ordinal,minimal);
  return logic_close(bool_implications_conjoin(iscardinal,equipotent_symmetry(c,a,equivalent)));
}
static Theorem least_at(Symbol a,Symbol b,Theorem ordinal,Theorem equivalent) {
  Symbol premise=and(O(b),equipotent(a,b)),goal=set_subset(cardinality(a),b);
  Theorem law=cardinal_fact("cardinality-least",a,b,term(boolean.Impl,premise,goal));
  return bool_implication_transitive(bool_implications_conjoin(ordinal,equivalent),proof_as_application(law,boolean.Impl,premise,goal));
}
static Theorem cardinality_invariant(void) {
  Symbol a=X,b=Y,guard=equipotent(a,b),ca=cardinality(a),cb=cardinality(b);
  Theorem ma=logic_and_left(logic_from_truth(guard,cardinal_minimum(a)));
  Theorem mb=logic_and_left(logic_from_truth(guard,cardinal_minimum(b)));
  Theorem cab=equipotent_transitive(ca,a,b,logic_and_right(ma),logic_assume(guard));
  Theorem cba=equipotent_transitive(cb,b,a,logic_and_right(mb),equipotent_symmetry(a,b,logic_assume(guard)));
  Theorem first=least_at(a,cb,logic_and_left(mb),equipotent_symmetry(cb,a,cba));
  Theorem second=least_at(b,ca,logic_and_left(ma),equipotent_symmetry(ca,b,cab));
  return logic_rewrite(bool_implications_conjoin(first,second),set_extensionality(ca,cb));
}
static Theorem cardinality_idempotent(void) {
  Symbol c=cardinality(X),valid=and(cardinal(c),equipotent(X,c));
  Theorem parts=logic_from_truth(boolean.True,cardinal_fact("cardinality-valid",X,X,valid));
  Symbol target=eq_value(cardinality(c),c);
  Theorem law=cardinal_fact("cardinality-fixed",c,c,term(boolean.Impl,cardinal(c),target));
  return logic_close(bool_implication_transitive(logic_and_left(parts),proof_as_application(law,boolean.Impl,cardinal(c),target)));
}

static Theorem equipotence_reflexive(void) { return equipotent_reflexive(X); }
static Theorem equipotence_symmetric(void) {
  Theorem forward=equipotent_symmetry(X,Y,logic_assume(equipotent(X,Y)));
  Theorem backward=equipotent_symmetry(Y,X,logic_assume(equipotent(Y,X)));
  return eq_introduce(bool_implies_antisymm(forward,backward));
}
static Theorem equipotence_transitive(void) {
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X);
  Symbol guard=and(equipotent(a,b),equipotent(b,Y));
  return equipotent_transitive(a,b,Y,logic_extract(guard,equipotent(a,b)),logic_extract(guard,equipotent(b,Y)));
}
static Theorem cardinality_characterization(void) {
  Symbol a=X,b=Y,ca=cardinality(a),cb=cardinality(b),guard=eq_value(ca,cb);
  Symbol ep=equipotent(a,b);
  Theorem forward=cardinal_fact("cardinality-invariant",a,b,term(boolean.Impl,ep,guard));
  forward=proof_as_application(forward,boolean.Impl,ep,guard);
  Theorem va=logic_from_truth(guard,cardinal_fact("cardinality-valid",a,a,and(cardinal(ca),equipotent(a,ca))));
  Theorem vb=logic_from_truth(guard,cardinal_fact("cardinality-valid",b,b,and(cardinal(cb),equipotent(b,cb))));
  Theorem inverse=equipotent_symmetry(b,cb,logic_and_right(vb));
  Theorem change=fol_predicate_congruence(logic_eq_symmetry(logic_assume(guard)),equipotent(context.Bvar0,ctx_lift(b)));
  change=matched(change,eq_value(equipotent(cb,b),equipotent(ca,b)));
  inverse=logic_eq_rewrite(inverse,change);
  Theorem backward=equipotent_transitive(a,ca,b,logic_and_right(va),inverse);
  return eq_introduce(bool_implies_antisymm(forward,backward));
}
static Theorem cardinality_empty(void) {
  Symbol zero=boolean.False,all=quant_all_implies(set_in(context.Bvar0,ctx_lift(zero)),not(equipotent(context.Bvar0,ctx_lift(zero))));
  Symbol b=fol_witness(all,false),guard=and(boolean.True,set_in(b,zero));
  Theorem member=logic_extract(guard,set_in(b,zero));
  Theorem absent=proof_trans(boolean_tautology(not(zero),0,NULL),proof_symm(proof_diagonal_congruence(boolean.Not,set_empty(b))));
  Theorem vacuous=logic_contradiction(member,logic_from_truth(guard,absent),not(equipotent(b,zero)));
  Theorem minimal=fol_all_intro(all,logic_curry(vacuous));
  Theorem ordinal=logic_from_truth(boolean.True,set_fact("ordinal-empty",X,Y,O(zero)));
  Theorem iscardinal=bool_implications_conjoin(ordinal,minimal);
  Symbol target=eq_value(cardinality(zero),zero);
  Theorem fixed=cardinal_fact("cardinality-fixed",zero,zero,term(boolean.Impl,cardinal(zero),target));
  return logic_close(bool_implication_transitive(iscardinal,proof_as_application(fixed,boolean.Impl,cardinal(zero),target)));
}
static Symbol is_finite(Symbol a) { return unary(require_natural(state),cardinality(a)); }
static Theorem finite_invariant(void) {
  Symbol guard=equipotent(X,Y),cx=cardinality(X),cy=cardinality(Y);
  Theorem law=cardinal_fact("cardinality-invariant",X,Y,term(boolean.Impl,guard,eq_value(cx,cy)));
  Theorem equal=proof_as_application(law,boolean.Impl,guard,eq_value(cx,cy));
  Theorem result=fol_object_congruence(equal,unary(require_natural(state),context.Bvar0));
  return matched(result,eq_value(is_finite(X),is_finite(Y)));
}
static Theorem nat_cardinality_invariant(void) {
  Symbol guard=equipotent(X,Y),cx=cardinality(X),cy=cardinality(Y),to_nat=require_to_nat(state);
  Theorem law=cardinal_fact("cardinality-invariant",X,Y,term(boolean.Impl,guard,eq_value(cx,cy)));
  Theorem equal=proof_as_application(law,boolean.Impl,guard,eq_value(cx,cy));
  Theorem result=fol_object_congruence(equal,unary(to_nat,context.Bvar0));
  return matched(result,eq_value(unary(to_nat,cx),unary(to_nat,cy)));
}
static Theorem finite_empty(void) {
  Symbol zero=boolean.False,c=cardinality(zero),n=require_natural(state);
  Theorem equal=cardinal_fact("cardinality-empty",X,Y,eq_value(c,zero));
  equal=eq_eliminate(proof_as_application(equal,equality_axioms.Eq,c,zero));
  Theorem natural=set_fact("nat-zero",X,Y,unary(n,zero));
  return proof_trans(natural,proof_symm(proof_diagonal_congruence(n,equal)));
}

static Theorem nat_cardinality_specialize(const char *name) {
  const DefinitionChallenge *c=arithmetic_challenge(name);
  Theorem law=require_arithmetic_theorem(state,c);
  Symbol value=cardinality(X);
  law=proof_equation(proof_instantiate(law,value,value));
  return proof_trans(law,opened(definition_require(state,&c->recipe),value,value));
}
static Theorem finite_cardinality(void) { return nat_cardinality_specialize("to-nat-identity"); }
static Theorem nat_cardinality_natural(void) { return nat_cardinality_specialize("to-nat-closed"); }

/* Cancelling one point from a bijection. The redirected graph sends an old
 * preimage of b to f(a), and leaves every other remaining edge unchanged. */
static Symbol succ(Symbol a) { return unary(require_successor(state),a); }
static Theorem successor_member_derive(Symbol x,Symbol a,Symbol unused) {
  (void)unused;
  Theorem t=proof_congruence(sets.In,proof_refl(x),opened(require_successor(state),a,a));
  t=proof_trans(t,fol_equal(get_thm(t)->f,set_in(x,set_union2(a,set_singleton(a)))));
  t=proof_trans(t,set_union2_membership(x,a,set_singleton(a)));
  return proof_trans(t,proof_congruence(boolean.Or,proof_refl(set_in(x,a)),set_singleton_membership(x,a)));
}
static Theorem successor_member(Symbol x,Symbol a) {
  static const ProofRecipe r={.name="successor membership equation.v1",.arity=2,.equation=true,.derive=successor_member_derive};
  return proof_recipe_apply(&r,x,a,Y);
}
static Theorem successor_self(Symbol a,Symbol guard) {
  Theorem t=logic_or_intro(logic_from_truth(guard,proof_equation(eq_reflexive(a))),set_in(a,a),true);
  return rewrite_back(t,successor_member(a,a));
}
static Theorem successor_include(Symbol a,Theorem member) {
  ThmBody body=*get_thm(theory_node(get_thm(member)->y).definition);
  theory_require(body.f==sets.In && body.y==a,"successor inclusion member");
  return rewrite_back(logic_or_intro(member,eq_value(body.x,a),false),successor_member(body.x,a));
}
static Theorem member_neq_derive(Symbol x,Symbol a,Symbol unused) {
  (void)unused;Theorem member=logic_assume(set_in(x,a));
  Symbol guard=get_thm(member)->x,e=eq_value(x,a),local=and(guard,e);
  Theorem same=logic_eq_rewrite(logic_weaken(local,member),logic_eq_argument(sets.In,logic_extract(local,e),a,false));
  Theorem absent=logic_from_truth(local,set_fact("membership-irreflexive",a,a,not(set_in(a,a))));
  return refute_last(same,absent);
}
static Theorem member_neq(Symbol x,Symbol a,Theorem member) {
  static const ProofRecipe r={.name="member differs from containing set.v1",.arity=2,.derive=member_neq_derive};
  return bool_implication_transitive(member,proof_recipe_apply(&r,x,a,Y));
}
static Theorem successor_remove(Symbol x,Symbol a,Theorem member,Theorem neq) {
  Theorem cases=logic_rewrite(member,successor_member(x,a));
  Symbol guard=get_thm(member)->x,positive=set_in(x,a),same=eq_value(x,a),right=and(guard,same);
  return logic_or_cases(cases,logic_extract(and(guard,positive),positive),
    logic_contradiction(logic_extract(right,same),logic_weaken(right,neq),positive));
}
static Theorem bijection_cancel_value(Bijection f,Symbol x,Symbol y,Theorem mx,Theorem my,Theorem equal) {
  Symbol guard=get_thm(equal)->x;
  Theorem parts=logic_weaken(guard,f.parts),dom=logic_and_left(logic_and_right(parts));
  mx=logic_eq_rewrite(mx,logic_eq_argument(sets.In,logic_eq_symmetry(dom),x,true));
  my=logic_eq_rewrite(my,logic_eq_argument(sets.In,logic_eq_symmetry(dom),y,true));
  Theorem law=fun_injective_values(f.g,x,y);
  Theorem args=bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(bool_implications_conjoin(mx,my),equal));
  return bool_implication_transitive(matched(args,get_thm(law)->x),law);
}
static Symbol redirect(Symbol value,Symbol removed,Symbol replacement) {
  return ite(eq_value(value,removed),replacement,value);
}
/* Recover old values from equal redirected values, provided neither old
 * value is the replacement. A small equality lemma shared by all graphs. */
static Theorem redirect_cancel_derive(const Symbol *v) {
  Symbol x=v[0],y=v[1],b=v[2],q=v[3],hx=redirect(x,b,q),hy=redirect(y,b,q);
  Symbol equal=eq_value(hx,hy),nx=not(eq_value(x,q)),ny=not(eq_value(y,q));
  Symbol guard=and(and(nx,ny),equal),cx=eq_value(x,b),cy=eq_value(y,b),target=eq_value(x,y);
  Theorem branch[2];
  for(unsigned i=0;i<2;++i) {
    Symbol gx=and(guard,i?not(cx):cx);Theorem inner[2];
    for(unsigned j=0;j<2;++j) {
      Symbol local=and(gx,j?not(cy):cy);
      Theorem sx=logic_weaken(local,ite_selection(cx,q,x,!i));
      Theorem sy=logic_weaken(local,ite_selection(cy,q,y,!j));
      Theorem same=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(sx),logic_extract(local,equal)),sy);
      if(!i && !j) inner[j]=logic_eq_transitive(logic_extract(local,cx),logic_eq_symmetry(logic_extract(local,cy)));
      else if(i && j) inner[j]=same;
      else if(!i) inner[j]=logic_contradiction(logic_eq_symmetry(same),logic_extract(local,ny),target);
      else inner[j]=logic_contradiction(same,logic_extract(local,nx),target);
    }
    branch[i]=logic_or_cases(logic_from_truth(gx,proof_symm(bool_or_complement(cy))),inner[0],inner[1]);
  }
  return logic_or_cases(logic_from_truth(guard,proof_symm(bool_or_complement(cx))),branch[0],branch[1]);
}
static Theorem redirect_cancel(Symbol x,Symbol y,Symbol b,Symbol q,Theorem nx,Theorem ny,Theorem equal) {
  static const ProofRecipe recipe={.name="redirect injective off replacement.v1",.arity=4,.derive_many=redirect_cancel_derive};
  Symbol v[]={x,y,b,q};
  return bool_implication_transitive(bool_implications_conjoin(bool_implications_conjoin(nx,ny),equal),proof_recipe_apply_many(&recipe,v));
}
static Theorem other_value(Bijection f,Symbol a,Symbol x,Theorem member) {
  Symbol guard=get_thm(member)->x,q=fun_apply(f.g,a),fx=fun_apply(f.g,x),equal=eq_value(fx,q),local=and(guard,equal);
  Theorem same=bijection_cancel_value(f,x,a,successor_include(a,logic_weaken(local,member)),successor_self(a,local),logic_extract(local,equal));
  return refute_last(same,member_neq(x,a,logic_weaken(local,member)));
}
static Symbol redirected_body(Symbol g,Symbol a,Symbol b) {
  return redirect(fun_apply(ctx_lift(g),context.Bvar0),ctx_lift(b),ctx_lift(fun_apply(g,a)));
}
PROFILE_STATIC_PROOF(cancelled_injection, (Bijection f,Symbol a,Symbol b,Symbol h,Symbol body), (f,a,b,h,body)) {
  Symbol guard=get_thm(f.parts)->x,conditions=fun_injective_conditions(h);
  ThmBody outer=*get_thm(theory_node(conditions).definition),inner=*get_thm(theory_node(outer.y).definition);
  Symbol goal=inner.y,w=fol_witness(goal,false),e=unary(boolean.P0,w),d=unary(boolean.P1,w);
  Symbol key=eq_value(unary(boolean.P1,e),unary(boolean.P1,d));
  Symbol local=and(and(guard,and(set_in(e,h),set_in(d,h))),key),x,y;
  Theorem left=fun_graph_witness(state,a,body,e,logic_extract(local,set_in(e,h)),&x);
  Theorem right=fun_graph_witness(state,a,body,d,logic_extract(local,set_in(d,h)),&y);
  Theorem ex=fol_object_congruence(logic_and_right(left),unary(boolean.P1,context.Bvar0));
  Theorem ey=fol_object_congruence(logic_and_right(right),unary(boolean.P1,context.Bvar0));
  Theorem same=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(ex),logic_extract(local,key)),ey);
  Symbol fx=fun_apply(f.g,x),fy=fun_apply(f.g,y),q=fun_apply(f.g,a);
  same=matched(same,eq_value(redirect(fx,b,q),redirect(fy,b,q)));
  same=redirect_cancel(fx,fy,b,q,other_value(f,a,x,logic_and_left(left)),other_value(f,a,y,logic_and_left(right)),same);
  same=bijection_cancel_value(f,x,y,successor_include(a,logic_and_left(left)),successor_include(a,logic_and_left(right)),same);
  ex=fol_object_congruence(logic_and_right(left),unary(boolean.P0,context.Bvar0));
  ey=fol_object_congruence(logic_and_right(right),unary(boolean.P0,context.Bvar0));
  same=logic_eq_transitive(logic_eq_transitive(ex,same),logic_eq_symmetry(ey));
  Theorem all=fol_all_intro(goal,logic_curry(logic_curry(same)));
  Theorem function=logic_from_truth(guard,fun_graph_function(state,a,body));
  return logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(function),
    bool_implications_conjoin(logic_and_right(function),all)),fun_injective_criteria(h));
}
static Theorem cancelled_value_member(Bijection f,Symbol a,Symbol b,Symbol x,Theorem member) {
  Symbol guard=get_thm(member)->x,fx=fun_apply(f.g,x),q=fun_apply(f.g,a),c=eq_value(fx,b);
  Theorem in_fx=logic_and_right(bijection_at(f,x,successor_include(a,member)));
  Theorem in_q=logic_and_right(bijection_at(f,a,successor_self(a,guard)));
  Theorem branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol local=and(guard,i?not(c):c);Theorem in_b;
    if(i) in_b=successor_remove(fx,b,logic_weaken(local,in_fx),logic_extract(local,not(c)));
    else {
      Symbol eq=eq_value(q,b),bad=and(local,eq);
      Theorem equal=logic_eq_transitive(logic_extract(bad,c),logic_eq_symmetry(logic_extract(bad,eq)));
      Theorem different=other_value(f,a,x,logic_weaken(bad,member));
      Theorem neq=refute_last(equal,different);
      in_b=successor_remove(q,b,logic_weaken(local,in_q),neq);
    }
    Theorem select=logic_weaken(local,ite_selection(c,q,fx,!i));
    branches[i]=logic_eq_rewrite(in_b,logic_eq_argument(sets.In,logic_eq_symmetry(select),b,false));
  }
  return logic_or_cases(logic_from_truth(guard,proof_symm(bool_or_complement(c))),branches[0],branches[1]);
}
static Theorem redirected_range_intro(Symbol a,Symbol body,Symbol h,Symbol x,Symbol z,Theorem member,Theorem value) {
  Symbol guard=get_thm(member)->x,v=get_thm(fol_value(x,body))->f,e=term(boolean.Pair,x,v);
  Theorem law=fun_graph_membership(state,a,body,e);
  Theorem in=fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(member,logic_from_truth(guard,proof_equation(eq_reflexive(e)))));
  in=rewrite_back(in,law);
  in=matched(fun_projection_member(h,e,true,in),set_in(v,fun_image(h)));
  value=matched(value,eq_value(z,v));
  return logic_eq_rewrite(in,logic_eq_argument(sets.In,logic_eq_symmetry(value),fun_image(h),false));
}
PROFILE_STATIC_PROOF(successor_cancel_derive, (Symbol a,Symbol b,Symbol unused), (a,b,unused)) {
  (void)unused;Symbol sa=succ(a),sb=succ(b),guard=equipotent(sa,sb);
  Bijection f=bijection_witness(sa,sb,logic_assume(guard));
  Symbol body=redirected_body(f.g,a,b),h=fun_graph(state,a,body),range=fun_image(h);
  Theorem injective=cancelled_injection(f,a,b,h,body);
  proof_profile_enter("cancellation range containment");
  Symbol z=set_subset_witness(range,b),local=and(guard,set_in(z,range)),e,x;
  Theorem origin=fun_projection_witness(h,z,true,logic_extract(local,set_in(z,range)),&e);
  Theorem point=fun_graph_witness(state,a,body,e,logic_and_left(origin),&x);
  Theorem value=fol_object_congruence(logic_and_right(point),unary(boolean.P1,context.Bvar0));
  value=logic_eq_transitive(logic_and_right(origin),value);
  Theorem in=cancelled_value_member(f,a,b,x,logic_and_left(point));
  value=matched(value,eq_value(z,redirect(fun_apply(f.g,x),b,fun_apply(f.g,a))));
  in=logic_eq_rewrite(in,logic_eq_argument(sets.In,logic_eq_symmetry(value),b,false));
  Theorem forward=set_subset_intro(range,b,logic_curry(in));
  proof_profile_leave();
  proof_profile_enter("cancellation range surjectivity");
  z=set_subset_witness(b,range);local=and(guard,set_in(z,b));
  Theorem mz=logic_extract(local,set_in(z,b)),nz=member_neq(z,b,mz);
  Theorem pre=bijection_preimage(f,z,successor_include(b,mz),&x);
  Symbol same=eq_value(x,a),q=fun_apply(f.g,a),fx=fun_apply(f.g,x);
  Theorem branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol branch=and(local,i?not(same):same);Theorem mx,eq;Symbol y=x;
    if(i) {
      mx=successor_remove(x,a,logic_weaken(branch,logic_and_left(pre)),logic_extract(branch,not(same)));
      Symbol c=eq_value(fx,b),bad=and(branch,c);
      Theorem zb=logic_eq_transitive(logic_weaken(bad,logic_and_right(pre)),logic_extract(bad,c));
      Theorem nc=refute_last(zb,logic_weaken(bad,nz));
      Theorem select=bool_implication_transitive(nc,ite_selection(c,q,fx,false));
      eq=logic_eq_transitive(logic_weaken(branch,logic_and_right(pre)),logic_eq_symmetry(select));
    } else {
      Theorem p=bijection_preimage(f,b,successor_self(b,branch),&y);
      Theorem zq=fol_object_congruence(logic_extract(branch,same),fun_apply(ctx_lift(f.g),context.Bvar0));
      zq=matched(zq,eq_value(fx,q));zq=logic_eq_transitive(logic_weaken(branch,logic_and_right(pre)),zq);
      Symbol ya=eq_value(y,a),bad=and(branch,ya),fy=fun_apply(f.g,y);
      Theorem yq=fol_object_congruence(logic_extract(bad,ya),fun_apply(ctx_lift(f.g),context.Bvar0));
      yq=matched(yq,eq_value(fy,q));
      Theorem bq=logic_eq_transitive(logic_weaken(bad,logic_and_right(p)),yq);
      Theorem zb=logic_eq_transitive(logic_weaken(bad,zq),logic_eq_symmetry(bq));
      Theorem nya=refute_last(zb,logic_weaken(bad,nz));
      mx=successor_remove(y,a,logic_and_left(p),nya);
      Theorem select=bool_implication_transitive(logic_eq_symmetry(logic_and_right(p)),ite_selection(eq_value(fy,b),q,fy,true));
      eq=logic_eq_transitive(zq,logic_eq_symmetry(select));
    }
    branches[i]=redirected_range_intro(a,body,h,y,z,mx,eq);
  }
  in=logic_or_cases(logic_from_truth(local,proof_symm(bool_or_complement(same))),branches[0],branches[1]);
  Theorem backward=set_subset_intro(b,range,logic_curry(in));
  proof_profile_leave();
  proof_profile_enter("cancellation conclusion");
  Theorem image=logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(range,b));
  Theorem domain=logic_from_truth(guard,fun_graph_domain(state,a,body));
  Theorem result=equipotent_intro(a,b,h,bool_implications_conjoin(injective,bool_implications_conjoin(domain,image)));
  proof_profile_leave();
  return result;
}
static Symbol N(Symbol a) { return ite_round(unary(require_natural(state),a)); }
static Theorem natural_ordinal(Symbol a,Theorem number) {
  Theorem def=opened(require_natural(state),a,a);
  ThmBody body=*get_thm(theory_node(get_thm(def)->f).definition);
  theory_require(body.f==boolean.And,"natural definition conjunction");
  Theorem rounded=ite_rewrite(def,proof_refl(boolean.True),proof_refl(boolean.False));
  Theorem parts=logic_rewrite(matched(number,N(a)),rounded);
  parts=matched(parts,and(O(a),ite_round(body.y)));
  return logic_and_left(parts);
}
PROFILE_STATIC_PROOF(empty_cardinal, (void), ()) {
  Symbol z=boolean.False,all=quant_all_implies(set_in(context.Bvar0,ctx_lift(z)),not(equipotent(context.Bvar0,ctx_lift(z))));
  Symbol x=fol_witness(all,false),guard=and(boolean.True,set_in(x,z));
  Theorem falsehood=logic_rewrite(logic_extract(guard,set_in(x,z)),set_empty(x));
  Theorem absurd=logic_from_truth(guard,boolean_tautology(not(z),0,NULL));
  Theorem point=logic_contradiction(falsehood,absurd,not(equipotent(x,z)));
  Theorem ordinal=logic_from_truth(boolean.True,set_fact("ordinal-empty",X,Y,O(z)));
  return logic_close(bool_implications_conjoin(ordinal,fol_all_intro(all,logic_curry(point))));
}
PROFILE_STATIC_PROOF(empty_not_successor, (Symbol a,Theorem equivalent), (a,equivalent)) {
  Symbol guard=get_thm(equivalent)->x,zero=boolean.False,e;
  Bijection f=bijection_witness(zero,succ(a),equivalent);
  Theorem range=logic_and_right(logic_and_right(f.parts));
  Theorem member=logic_eq_rewrite(successor_self(a,guard),logic_eq_argument(sets.In,logic_eq_symmetry(range),a,true));
  Theorem origin=fun_projection_witness(f.g,a,true,member,&e);
  Theorem domain=fun_projection_member(f.g,e,false,logic_and_left(origin));
  domain=logic_eq_rewrite(domain,logic_eq_argument(sets.In,logic_and_left(logic_and_right(f.parts)),unary(boolean.P0,e),true));
  return logic_rewrite(domain,set_empty(unary(boolean.P0,e)));
}
PROFILE_STATIC_PROOF(natural_cardinal_step, (Symbol a,Theorem number,Theorem hypothesis), (a,number,hypothesis)) {
  Symbol guard=get_thm(number)->x,sa=succ(a),all=quant_all_implies(set_in(context.Bvar0,ctx_lift(sa)),not(equipotent(context.Bvar0,ctx_lift(sa))));
  Theorem next=logic_from_truth(guard,set_fact("nat-successor",a,a,term(boolean.Impl,N(a),N(sa))));
  next=apply(next,number);
  Theorem ordinal=natural_ordinal(sa,next);
  Symbol b=fol_witness(all,false),outer=and(guard,set_in(b,sa)),ep=equipotent(b,sa),local=and(outer,ep);
  Theorem nb=apply(logic_from_truth(local,set_fact("nat-member",sa,b,term(boolean.Impl,and(N(sa),set_in(b,sa)),N(b)))),
    bool_implications_conjoin(logic_weaken(local,next),logic_extract(local,set_in(b,sa))));
  Symbol candidates=quant_exists_and(N(context.Bvar0),eq_value(ctx_lift(b),succ(context.Bvar0)));
  Symbol bz=eq_value(b,boolean.False),cases=term(boolean.Or,bz,candidates);
  Theorem split=apply(logic_from_truth(local,set_fact("nat-cases",b,b,term(boolean.Impl,N(b),cases))),nb);
  Symbol first=and(local,bz),second=and(local,candidates);
  Theorem change=fol_predicate_congruence(logic_extract(first,bz),equipotent(context.Bvar0,ctx_lift(sa)));
  Theorem eb=logic_eq_rewrite(logic_extract(first,ep),matched(change,eq_value(ep,equipotent(boolean.False,sa))));
  Theorem left=empty_not_successor(a,eb);
  Symbol p=fol_witness(candidates,true);Theorem witness=fol_exists_eliminate(logic_extract(second,candidates));
  witness=matched(witness,and(N(p),eq_value(b,succ(p))));
  Theorem eq=logic_and_right(witness);
  change=fol_predicate_congruence(eq,equipotent(context.Bvar0,ctx_lift(sa)));
  Theorem equivalent=logic_eq_rewrite(logic_extract(second,ep),matched(change,eq_value(ep,equipotent(succ(p),sa))));
  static const ProofRecipe cancellation={.name="equipotence successor cancellation.v1",.arity=2,.derive=successor_cancel_derive};
  Theorem cancel_law=proof_recipe_apply(&cancellation,p,a,Y);
  equivalent=bool_implication_transitive(matched(equivalent,get_thm(cancel_law)->x),cancel_law);
  /* p belongs to b=succ(p). If b belongs to a, transitivity gives p in a;
   * if b=a, rewrite directly. No ordinal trichotomy is needed. */
  Theorem in_b=logic_eq_rewrite(successor_self(p,second),logic_eq_argument(sets.In,logic_eq_symmetry(eq),p,true));
  Theorem alternatives=logic_rewrite(logic_extract(second,set_in(b,sa)),successor_member(b,a));
  Symbol below=set_in(b,a),same=eq_value(b,a),small=and(second,below),equal_case=and(second,same);
  Theorem oa=natural_ordinal(a,logic_weaken(small,number));
  Theorem below_member=set_theory_transitive_member(a,b,p,logic_and_left(oa),logic_extract(small,below),logic_weaken(small,in_b));
  Theorem equal_member=logic_eq_rewrite(logic_weaken(equal_case,in_b),logic_eq_argument(sets.In,logic_extract(equal_case,same),p,true));
  Theorem member=logic_or_cases(alternatives,below_member,equal_member);
  Theorem denied=apply(fol_all_eliminate(logic_and_right(matched(logic_weaken(second,hypothesis),cardinal(a))),p),member);
  Theorem right=logic_contradiction(equivalent,matched(denied,not(equipotent(p,a))),boolean.False);
  Theorem contradiction=logic_or_cases(split,left,right);
  Theorem absent=refute_last(contradiction,logic_from_truth(local,boolean_tautology(not(boolean.False),0,NULL)));
  Theorem minimal=fol_all_intro(all,logic_curry(absent));
  return bool_implications_conjoin(ordinal,minimal);
}
/* Under a binder, expose the binary equipotence definition once before
 * substituting. This avoids repeatedly unfolding its quantified graph body. */
static Theorem cardinal_named_derive(Symbol a,Symbol unused,Symbol ignored) {
  (void)unused;(void)ignored;
  Theorem equivalent=fol_equal(equipotent(X,Y),term(require_equipotent(state),X,Y));
  equivalent=proof_template_instantiate(equivalent,context.Bvar0,ctx_lift(a));
  equivalent=proof_trans(fol_equal(equipotent(context.Bvar0,ctx_lift(a)),get_thm(equivalent)->out),equivalent);
  Theorem minimal=proof_congruence(quantifiers.AllImpl,proof_refl(set_in(context.Bvar0,ctx_lift(a))),proof_diagonal_congruence(boolean.Not,equivalent));
  Theorem named=opened(require_cardinal(state),a,a);
  Theorem folded=proof_congruence(boolean.And,proof_refl(O(a)),minimal);
  folded=proof_trans(folded,fol_equal(get_thm(folded)->f,get_thm(named)->f));
  return proof_trans(folded,proof_symm(named));
}
static Theorem cardinal_named(Symbol a) {
  static const ProofRecipe r={.name="cardinal named predicate.v1",.arity=1,.equation=true,.derive=cardinal_named_derive};
  return proof_recipe_apply(&r,a,Y,Y);
}
PROFILE_STATIC_PROOF(natural_cardinal_induction, (void *unused), (unused)) {
  (void)unused;
  proof_profile_enter("cardinal induction preparation");
  Symbol predicate=cardinal(context.Bvar0),op=definition_require(state,&set_theory_challenge("nat-weak-induction")->recipe);
  Symbol statement=get_thm(opened(op,predicate,predicate))->f;
  Theorem induction=set_fact("nat-weak-induction",predicate,predicate,statement);
  ThmBody law=*get_thm(theory_node(statement).definition),premise=*get_thm(theory_node(law.x).definition);
  proof_profile_leave();
  proof_profile_enter("cardinal induction base and binder setup");
  Theorem zero=proof_trans(ite_round_definition(ctx_let(boolean.False,predicate)),fol_evaluate(boolean.False,predicate));
  Theorem base=proof_trans(empty_cardinal(),fol_equal(cardinal(boolean.False),get_thm(zero)->f));
  base=proof_trans(base,proof_symm(zero));
  Symbol n=fol_witness(premise.y,false);
  Symbol point=get_thm(fol_evaluate(n,fol_body(premise.y,false)))->f;
  ThmBody outer=*get_thm(theory_node(point).definition),inner=*get_thm(theory_node(outer.y).definition);
  theory_require(outer.f==boolean.Impl && inner.f==boolean.Impl,"natural cardinal induction shape");
  Symbol guard=and(outer.x,inner.x);
  proof_profile_leave();
  Theorem step=natural_cardinal_step(n,matched(logic_extract(guard,outer.x),N(n)),matched(logic_extract(guard,inner.x),cardinal(n)));
  proof_profile_enter("cardinal induction closure");
  step=matched(step,inner.y);
  step=logic_from_truth(boolean.True,proof_equation(logic_curry(step)));
  Theorem all=fol_all_intro(premise.y,step);
  Theorem assumptions=bool_implications_conjoin(logic_from_truth(boolean.True,base),all);
  Theorem result=apply(logic_from_truth(boolean.True,induction),assumptions);
  result=logic_close(fol_all_eliminate(result,X));
  ThmBody implication=*get_thm(theory_node(get_thm(result)->f).definition);
  Theorem exposed=fol_equal(implication.y,cardinal(X));
  result=proof_trans(result,proof_congruence(boolean.Impl,proof_refl(implication.x),proof_trans(exposed,cardinal_named(X))));
  Symbol target=term(boolean.Impl,unary(require_natural(state),X),unary(require_cardinal(state),X));
  result=proof_trans(result,fol_equal(get_thm(result)->f,target));
  result=proof_as_application(result,boolean.Impl,unary(require_natural(state),X),unary(require_cardinal(state),X));
  proof_profile_leave();
  return result;
}
static Theorem natural_cardinal_law(void) {
  Symbol premise=unary(require_natural(state),X),goal=unary(require_cardinal(state),X);
  return lemma_require("lemma.cardinals.natural-cardinal-induction.v1",
    (ThmBody){boolean.True,boolean.Impl,premise,goal},natural_cardinal_induction,NULL);
}
PROFILE_STATIC_PROOF(natural_cardinal, (void), ()) {
  Theorem result=proof_equation(natural_cardinal_law());
  proof_profile_enter("cardinal normalization specialization");
  /* Induction is conditional internally; the public theorem is total. */
  Symbol value=unary(require_to_nat(state),X),number=unary(require_natural(state),value);
  Symbol goal=unary(require_cardinal(state),value);
  result=proof_template_instantiate(result,value,value);
  result=proof_trans(result,fol_equal(get_thm(result)->f,term(boolean.Impl,number,goal)));
  Theorem closed=formula_fact(arithmetic_challenge("to-nat-closed"),require_arithmetic_theorem,X,X,number);
  result=bool_apply_implication(proof_as_application(result,boolean.Impl,number,goal),closed);
  proof_profile_leave();
  return result;
}

static Theorem one_singleton(void) {
  return set_truth();
}
PROFILE_STATIC_PROOF(natural_one, (void), ()) {
  Symbol z=boolean.False,n=require_natural(state),s=succ(z);
  Theorem nz=logic_from_truth(boolean.True,set_fact("nat-zero",X,Y,unary(n,z)));
  Symbol premise=unary(n,z),result=unary(n,s);
  Theorem law=set_fact("nat-successor",z,z,term(boolean.Impl,premise,result));
  Theorem ns=bool_implication_transitive(nz,proof_as_application(law,boolean.Impl,premise,result));
  return logic_rewrite(ns,proof_diagonal_congruence(n,arithmetic_successor_zero(state)));
}
static Theorem natural_is_cardinal(Symbol a,Theorem number) {
  Symbol premise=unary(require_natural(state),a),goal=unary(require_cardinal(state),a);
  Theorem law=proof_template_instantiate(proof_equation(natural_cardinal_law()),a,a);
  law=proof_trans(law,fol_equal(get_thm(law)->f,term(boolean.Impl,premise,goal)));
  Theorem result=bool_implication_transitive(matched(number,premise),proof_as_application(law,boolean.Impl,premise,goal));
  return matched(logic_rewrite_reverse(result,cardinal_named(a)),cardinal(a));
}
PROFILE_STATIC_PROOF(natural_cardinality, (void), ()) {
  Symbol n=unary(require_to_nat(state),X),goal=eq_value(cardinality(n),n);
  Symbol premise=unary(require_cardinal(state),n);
  proof_profile_enter("cardinality identity retrieve cardinal fact");
  Theorem number=cardinal_fact("natural-cardinal",X,X,premise);
  proof_profile_leave();
  proof_profile_enter("cardinality identity specialize fixation");
  /* Both public facts use the named cardinal predicate. Keep it folded:
   * opening its quantified definition here only to fold it again adds work. */
  Theorem law=cardinal_fact("cardinality-fixed",n,n,term(boolean.Impl,premise,goal));
  proof_profile_leave();
  proof_profile_enter("cardinality identity conclude");
  Theorem result=bool_apply_implication(proof_as_application(law,boolean.Impl,premise,goal),number);
  proof_profile_leave();
  return result;
}
/* Empty codomain forces an empty domain; no cardinality minimization. */
static Theorem equipotent_empty(Symbol a,Theorem equivalent) {
  Symbol z=boolean.False,guard=get_thm(equivalent)->x;
  Bijection f=bijection_witness(a,z,equivalent);
  Symbol x=set_subset_witness(a,z),local=and(guard,set_in(x,a));
  Theorem impossible=logic_and_right(bijection_at(f,x,logic_extract(local,set_in(x,a))));
  impossible=logic_rewrite(impossible,set_empty(fun_apply(f.g,x)));
  Theorem no=logic_from_truth(local,boolean_tautology(not(z),0,NULL));
  Theorem member=logic_contradiction(impossible,no,set_in(x,z));
  Theorem forward=set_subset_intro(a,z,logic_curry(member));
  x=set_subset_witness(z,a);local=and(guard,set_in(x,z));
  impossible=logic_rewrite(logic_extract(local,set_in(x,z)),set_empty(x));
  member=logic_contradiction(impossible,logic_from_truth(local,boolean_tautology(not(z),0,NULL)),set_in(x,a));
  Theorem backward=set_subset_intro(z,a,logic_curry(member));
  return logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(a,z));
}
static Symbol predicate_at(Symbol predicate,Symbol value) { return ite_round(ctx_let(value,predicate)); }
static Symbol sized_predicate(Symbol predicate,Symbol n) {
  Symbol rebound=ctx_comp(predicate,ctx_keep(context.Tail));
  return quant_all_implies(equipotent(context.Bvar0,ctx_lift(n)),predicate_at(rebound,context.Bvar0));
}
static Theorem finite_induction(void) {
  Symbol challenge=definition_require(state,&cardinal_challenge("finite-induction")->recipe);
  ThmBody statement=*get_thm(theory_node(get_thm(opened(challenge,X,Y))->f).definition);
  Symbol guard=statement.x;ThmBody assumptions=*get_thm(theory_node(guard).definition);
  Symbol predicate=quant_all_implies(equipotent(context.Bvar0,ctx_lift(context.Bvar0)),
    predicate_at(ctx_comp(X,ctx_keep(ctx_comp(context.Tail,context.Tail))),context.Bvar0));
  Symbol ind=definition_require(state,&set_theory_challenge("nat-weak-induction")->recipe);
  Symbol raw=get_thm(opened(ind,predicate,predicate))->f;
  Theorem law=set_fact("nat-weak-induction",predicate,predicate,raw);
  ThmBody induction=*get_thm(theory_node(raw).definition),premise=*get_thm(theory_node(induction.x).definition);
  Symbol q0=sized_predicate(X,boolean.False),a=fol_witness(q0,false),local=and(guard,equipotent(a,boolean.False));
  Theorem empty=equipotent_empty(a,logic_extract(local,equipotent(a,boolean.False)));
  Theorem p0=logic_rewrite(logic_extract(local,assumptions.x),ite_round_definition(ctx_let(boolean.False,X)));
  Theorem change=fol_predicate_congruence(logic_eq_symmetry(empty),X);
  change=matched(change,eq_value(predicate_at(X,boolean.False),predicate_at(X,a)));
  Theorem pa=logic_eq_rewrite(p0,change);
  Theorem base=fol_all_intro(q0,logic_curry(pa));
  Theorem evaluated=proof_trans(ite_round_definition(ctx_let(boolean.False,predicate)),fol_evaluate(boolean.False,predicate));
  base=matched(base,get_thm(evaluated)->f);base=logic_rewrite_reverse(base,evaluated);
  Symbol n=fol_witness(premise.y,false),point=get_thm(fol_evaluate(n,fol_body(premise.y,false)))->f;
  ThmBody outer=*get_thm(theory_node(point).definition),inner=*get_thm(theory_node(outer.y).definition);
  Symbol stepguard=and(and(guard,outer.x),inner.x),qs=sized_predicate(X,succ(n));
  a=fol_witness(qs,false);local=and(stepguard,equipotent(a,succ(n)));
  Symbol pair=context.Bvar0,b=unary(boolean.P0,pair),u=unary(boolean.P1,pair);
  Symbol split=quant_exists(and(not(set_in(u,b)),and(eq_value(ctx_lift(a),set_union2(b,set_singleton(u))),equipotent(b,ctx_lift(n)))));
  Theorem splitting=cardinal_fact("equipotence-successor-split",a,n,term(boolean.Impl,equipotent(a,succ(n)),split));
  Theorem exists=bool_implication_transitive(logic_extract(local,equipotent(a,succ(n))),proof_as_application(splitting,boolean.Impl,equipotent(a,succ(n)),split));
  pair=fol_witness(split,true);b=unary(boolean.P0,pair);u=unary(boolean.P1,pair);
  Theorem parts=fol_exists_eliminate(exists);
  parts=matched(parts,and(not(set_in(u,b)),and(eq_value(a,set_union2(b,set_singleton(u))),equipotent(b,n))));
  Theorem ih=matched(logic_extract(local,inner.x),sized_predicate(X,n));
  Theorem pb=apply(fol_all_eliminate(ih,b),logic_and_right(logic_and_right(parts)));
  Theorem step=fol_all_eliminate(logic_extract(local,assumptions.y),pair);
  step=apply(step,logic_and_left(parts));step=apply(step,pb);
  Symbol joined=set_union2(b,set_singleton(u));
  step=matched(step,predicate_at(X,joined));
  change=fol_predicate_congruence(logic_eq_symmetry(logic_and_left(logic_and_right(parts))),X);
  change=matched(change,eq_value(predicate_at(X,joined),predicate_at(X,a)));
  pa=logic_eq_rewrite(step,change);
  Theorem next=fol_all_intro(qs,logic_curry(pa));next=matched(next,inner.y);
  Theorem steps=fol_all_intro(premise.y,logic_curry(logic_curry(next)));
  Theorem all=apply(logic_from_truth(guard,law),bool_implications_conjoin(base,steps));
  FolFold card_scope,finite_scope;fol_fold_begin(&card_scope,require_cardinality(state));
  Symbol final=statement.y; a=fol_witness(final,false);
  Symbol finite=unary(require_natural(state),cardinality(a));local=and(guard,finite);
  Symbol existence=quant_exists_and(unary(require_natural(state),context.Bvar0),equipotent(ctx_lift(a),context.Bvar0));
  Theorem characterization=cardinal_fact("finite-characterization",a,a,eq_value(finite,existence));
  Theorem eq=logic_from_truth(local,characterization);
  exists=logic_eq_rewrite(logic_extract(local,finite),eq);
  n=fol_witness(existence,true);parts=fol_exists_eliminate(exists);
  parts=matched(parts,and(unary(require_natural(state),n),equipotent(a,n)));
  Theorem at=apply(fol_all_eliminate(logic_weaken(local,all),n),logic_and_left(parts));
  pa=apply(fol_all_eliminate(at,a),logic_and_right(parts));
  Theorem exact=eq_eliminate(proof_as_application(characterization,equality_axioms.Eq,finite,existence));
  Theorem rounded=proof_trans(logic_round_result(exact),proof_symm(exact));
  fol_fold_begin(&finite_scope,require_finite(state));
  Theorem named=opened(require_finite(state),a,a);
  named=proof_trans(named,fol_equal(get_thm(named)->f,finite));
  rounded=proof_trans(ite_rewrite(named,proof_refl(boolean.True),proof_refl(boolean.False)),rounded);
  Theorem implication=logic_curry(pa);
  implication=logic_rewrite_reverse(implication,proof_congruence(boolean.Impl,rounded,proof_refl(get_thm(pa)->y)));
  Theorem result=fol_all_intro(final,implication);
  fol_fold_end(&finite_scope);fol_fold_end(&card_scope);return result;
}
static Theorem equipotence_successor_split(void) {
  Symbol a=X,n=Y,sn=succ(n),guard=equipotent(a,sn);
  Theorem reversed=equipotent_symmetry(a,sn,logic_assume(guard));
  Bijection f=bijection_witness(sn,a,reversed);
  Symbol r=fun_restrict(f.g,n),b=fun_image(r),u=fun_apply(f.g,n),joined=set_union2(b,set_singleton(u));
  Theorem injLaw=fun_restrict_injective(f.g,n);
  Theorem inj=bool_implication_transitive(matched(logic_and_left(f.parts),get_thm(injLaw)->x),injLaw);
  Theorem dom=logic_and_left(logic_and_right(f.parts));
  Symbol x=set_subset_witness(n,fun_domain(f.g)),local=and(guard,set_in(x,n));
  Theorem member=successor_include(n,logic_extract(local,set_in(x,n)));
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(local,dom)),x,true));
  Theorem sub=set_subset_intro(n,fun_domain(f.g),logic_curry(member));
  Theorem domain_law=fun_restrict_domain_exact(f.g,n);
  Theorem domain=bool_implication_transitive(matched(sub,get_thm(domain_law)->x),domain_law);
  Theorem eqb=logic_from_truth(guard,proof_equation(eq_reflexive(b)));
  Theorem equivalent=equipotent_intro(n,b,r,bool_implications_conjoin(inj,bool_implications_conjoin(domain,eqb)));
  equivalent=equipotent_symmetry(n,b,equivalent);
  Theorem at_n=bijection_at(f,n,successor_self(n,guard));
  Symbol bad=and(guard,set_in(u,b)),e;
  Theorem origin=fun_projection_witness(r,u,true,logic_extract(bad,set_in(u,b)),&e);
  Theorem parts=logic_rewrite(logic_and_left(origin),fun_restrict_membership(f.g,n,e));
  x=unary(boolean.P0,e);
  Theorem shapeLaw=fun_edge_description(f.g,e);
  Theorem shape=bool_implication_transitive(matched(bool_implications_conjoin(logic_and_left(logic_and_left(logic_weaken(bad,f.parts))),logic_and_left(parts)),get_thm(shapeLaw)->x),shapeLaw);
  Theorem value=fol_object_congruence(shape,unary(boolean.P1,context.Bvar0));
  value=matched(value,eq_value(unary(boolean.P1,e),fun_apply(f.g,x)));
  value=logic_eq_transitive(logic_and_right(origin),value);
  Theorem equal=bijection_cancel_value(f,x,n,successor_include(n,logic_and_right(parts)),successor_self(n,bad),logic_eq_symmetry(value));
  Theorem fresh=refute_last(equal,member_neq(x,n,logic_and_right(parts)));
  Symbol z=set_subset_witness(a,joined);local=and(guard,set_in(z,a));
  Theorem pre=bijection_preimage(f,z,logic_extract(local,set_in(z,a)),&x);
  Theorem cases=logic_rewrite(logic_and_left(pre),successor_member(x,n));
  Symbol old=and(local,set_in(x,n)),last=and(local,eq_value(x,n));
  Theorem edge=logic_and_left(bijection_at(f,x,successor_include(n,logic_extract(old,set_in(x,n)))));
  Symbol fx=fun_apply(f.g,x),p=term(boolean.Pair,x,fx);
  edge=rewrite_back(bool_implications_conjoin(edge,logic_extract(old,set_in(x,n))),fun_restrict_membership(f.g,n,p));
  member=matched(fun_projection_member(r,p,true,edge),set_in(fx,b));
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(old,logic_and_right(pre))),b,false));
  /* pre has z=fx, so transport membership in the reverse direction. */
  Theorem left=logic_or_intro(member,eq_value(z,u),false);
  value=fol_object_congruence(logic_extract(last,eq_value(x,n)),fun_apply(ctx_lift(f.g),context.Bvar0));
  value=matched(value,eq_value(fx,u));
  value=logic_eq_transitive(logic_weaken(last,logic_and_right(pre)),value);
  Theorem right=logic_or_intro(value,set_in(z,b),true);
  Theorem law=proof_trans(set_union2_membership(z,b,set_singleton(u)),proof_congruence(boolean.Or,proof_refl(set_in(z,b)),set_singleton_membership(z,u)));
  member=rewrite_back(logic_or_cases(cases,left,right),law);
  Theorem forward=set_subset_intro(a,joined,logic_curry(member));
  z=set_subset_witness(joined,a);local=and(guard,set_in(z,joined));
  law=proof_trans(set_union2_membership(z,b,set_singleton(u)),proof_congruence(boolean.Or,proof_refl(set_in(z,b)),set_singleton_membership(z,u)));
  cases=logic_rewrite(logic_extract(local,set_in(z,joined)),law);
  old=and(local,set_in(z,b));last=and(local,eq_value(z,u));
  Theorem subset=logic_from_truth(old,set_select_subset(f.g,set_in(unary(boolean.P0,context.Bvar0),ctx_lift(n))));
  subset=bool_implication_transitive(subset,set_image_monotone(r,f.g,unary(boolean.P1,context.Bvar0)));
  member=logic_apply(bool_implication_transitive(subset,set_subset_eliminate(z,b,fun_image(f.g))),logic_extract(old,set_in(z,b)));
  left=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_weaken(old,logic_and_right(logic_and_right(f.parts))),z,true));
  right=logic_eq_rewrite(logic_weaken(last,logic_and_right(at_n)),logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(last,eq_value(z,u))),a,false));
  Theorem backward=set_subset_intro(joined,a,logic_curry(logic_or_cases(cases,left,right)));
  equal=logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(a,joined));
  Symbol pair=term(boolean.Pair,b,u),v=context.Bvar0;
  Symbol ba=unary(boolean.P0,v),bu=unary(boolean.P1,v);
  Symbol exists=quant_exists(and(not(set_in(bu,ba)),and(eq_value(ctx_lift(a),set_union2(ba,set_singleton(bu))),equipotent(ba,ctx_lift(n)))));
  return fol_exists_intro(exists,pair,bool_implications_conjoin(fresh,bool_implications_conjoin(equal,equivalent)));
}
static Theorem equipotence_insert(void) {
  Symbol a=unary(boolean.P0,X),x=unary(boolean.P1,X),b=unary(boolean.P0,Y),y=unary(boolean.P1,Y);
  Symbol nx=not(set_in(x,a)),ny=not(set_in(y,b)),guard=and(equipotent(a,b),and(nx,ny));
  Bijection f=bijection_witness(a,b,logic_extract(guard,equipotent(a,b)));
  Symbol h=fun_insert(f.g,x,y),aa=set_union2(a,set_singleton(x)),bb=set_union2(b,set_singleton(y));
  Theorem sizes=logic_and_right(f.parts),domain=logic_and_left(sizes),image=logic_and_right(sizes);
  Theorem dx=logic_eq_argument(sets.In,logic_eq_symmetry(domain),x,true),iy=logic_eq_argument(sets.In,logic_eq_symmetry(image),y,true);
  dx=logic_eq_rewrite(logic_extract(guard,nx),logic_eq_congruence(boolean.Not,dx,dx));
  iy=logic_eq_rewrite(logic_extract(guard,ny),logic_eq_congruence(boolean.Not,iy,iy));
  Theorem injective=bool_implication_transitive(bool_implications_conjoin(logic_and_left(f.parts),bool_implications_conjoin(dx,iy)),fun_insert_injective(f.g,x,y));
  Theorem projections=logic_from_truth(guard,fun_insert_projections(f.g,x,y));
  domain=fol_object_congruence(domain,set_union2(context.Bvar0,ctx_lift(set_singleton(x))));
  domain=matched(domain,eq_value(set_union2(fun_domain(f.g),set_singleton(x)),aa));
  image=fol_object_congruence(image,set_union2(context.Bvar0,ctx_lift(set_singleton(y))));
  image=matched(image,eq_value(set_union2(fun_image(f.g),set_singleton(y)),bb));
  domain=logic_eq_transitive(logic_and_left(projections),domain);
  image=logic_eq_transitive(logic_and_right(projections),image);
  return equipotent_intro(aa,bb,h,bool_implications_conjoin(injective,bool_implications_conjoin(domain,image)));
}
static Theorem finite_insert(void) {
  Symbol a=X,x=Y,c=cardinality(a),n=require_natural(state),joined=set_union2(a,set_singleton(x));
  Symbol finite=unary(n,c),fresh=not(set_in(x,a)),guard=and(finite,fresh),sc=succ(c);
  Theorem valid=logic_from_truth(guard,cardinal_fact("cardinality-valid",a,a,and(cardinal(c),equipotent(a,c))));
  Theorem neq=logic_from_truth(guard,set_fact("membership-irreflexive",c,c,not(set_in(c,c))));
  Symbol premise=and(equipotent(a,c),and(fresh,not(set_in(c,c))));
  Symbol raw=set_union2(c,set_singleton(c)),ep=equipotent(joined,raw);
  Theorem law=cardinal_fact("equipotence-insert",term(boolean.Pair,a,x),term(boolean.Pair,c,c),term(boolean.Impl,premise,ep));
  Theorem equivalent=bool_implication_transitive(bool_implications_conjoin(logic_and_right(valid),bool_implications_conjoin(logic_extract(guard,fresh),neq)),proof_as_application(law,boolean.Impl,premise,ep));
  Theorem change=proof_congruence(require_equipotent(state),proof_refl(joined),opened(require_successor(state),c,c));
  change=proof_trans(change,fol_equal(get_thm(change)->f,equipotent(joined,raw)));
  equivalent=logic_rewrite_reverse(equivalent,change);
  equivalent=matched(equivalent,equipotent(joined,sc));
  Symbol next=unary(n,sc);
  law=set_fact("nat-successor",c,c,term(boolean.Impl,finite,next));
  Theorem number=bool_implication_transitive(logic_extract(guard,finite),proof_as_application(law,boolean.Impl,finite,next));
  Symbol fixed=eq_value(cardinality(sc),sc);
  law=cardinal_fact("cardinality-fixed",sc,sc,term(boolean.Impl,cardinal(sc),fixed));
  Theorem fixed_fact=bool_implication_transitive(natural_is_cardinal(sc,number),proof_as_application(law,boolean.Impl,cardinal(sc),fixed));
  Symbol same=eq_value(cardinality(joined),cardinality(sc));
  law=cardinal_fact("cardinality-invariant",joined,sc,term(boolean.Impl,equipotent(joined,sc),same));
  Theorem equality=logic_eq_transitive(bool_implication_transitive(equivalent,proof_as_application(law,boolean.Impl,equipotent(joined,sc),same)),fixed_fact);
  change=fol_object_congruence(logic_eq_symmetry(equality),unary(n,context.Bvar0));
  change=matched(change,eq_value(next,unary(n,cardinality(joined))));
  Theorem fin=logic_eq_rewrite(number,change);
  return bool_implications_conjoin(fin,equality);
}
static Theorem finite_remove_cardinality(void) {
  FolFold fold;fol_fold_begin(&fold,require_cardinality(state));
  Symbol a=X,x=Y,d=set_difference(a,set_singleton(x)),joined=set_union2(d,set_singleton(x)),g=and(is_finite(a),set_in(x,a));
  Theorem sub=logic_from_truth(g,set_difference_subset(a,set_singleton(x)));
  Symbol premise=and(is_finite(a),set_subset(d,a));
  Theorem law=cardinal_fact("finite-subset",d,a,term(boolean.Impl,premise,is_finite(d)));
  Theorem finite=bool_implication_transitive(bool_implications_conjoin(logic_and_left(logic_assume(g)),sub),proof_as_application(law,boolean.Impl,premise,is_finite(d)));
  Theorem membership=proof_trans(set_difference_membership(x,a,set_singleton(x)),proof_congruence(boolean.And,proof_refl(set_in(x,a)),proof_diagonal_congruence(boolean.Not,set_singleton_contains(x))));
  membership=proof_trans(membership,boolean_equation(get_thm(membership)->f,boolean.False,1,(Symbol[]){set_in(x,a)}));
  Theorem absent=logic_from_truth(g,proof_trans(proof_symm(boolean_equation(unary(boolean.Not,boolean.False),boolean.True,0,NULL)),proof_symm(proof_diagonal_congruence(boolean.Not,membership))));
  Symbol out=and(is_finite(joined),eq_value(cardinality(joined),succ(cardinality(d))));
  premise=and(is_finite(d),not(set_in(x,d)));
  law=cardinal_fact("finite-insert",d,x,term(boolean.Impl,premise,out));
  Theorem inserted=logic_and_right(bool_implication_transitive(bool_implications_conjoin(finite,absent),proof_as_application(law,boolean.Impl,premise,out)));
  Theorem rearrange=proof_trans(set_lattice_commutative(true,d,set_singleton(x)),set_union_difference(set_singleton(x),a));
  rearrange=proof_trans(rearrange,set_lattice_commutative(true,set_singleton(x),a));
  Theorem absorb=bool_implication_transitive(logic_and_right(logic_assume(g)),set_insert_absorb(a,x));
  Theorem same=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(rearrange))),absorb);
  same=fol_align_conclusion_bounded(fol_object_congruence(same,cardinality(context.Bvar0)),eq_value(cardinality(joined),cardinality(a)),NULL);
  Theorem size=logic_eq_transitive(logic_eq_symmetry(inserted),same);
  Symbol c=cardinality(d);
  Theorem member=set_fact("successor-membership",c,c,eq_value(set_in(c,succ(c)),term(boolean.Or,set_in(c,c),eq_value(c,c))));
  member=eq_eliminate(proof_as_application(member,equality_axioms.Eq,set_in(c,succ(c)),term(boolean.Or,set_in(c,c),eq_value(c,c))));
  member=proof_trans(member,proof_congruence(boolean.Or,proof_refl(set_in(c,c)),proof_equation_symm(eq_reflexive(c))));
  member=proof_trans(member,bool_or_true(set_in(c,c)));
  Theorem result=fol_eq_rewrite_bounded(logic_from_truth(g,proof_symm(member)),logic_eq_argument(sets.In,size,c,true),NULL);
  fol_fold_end(&fold);return result;
}
static Symbol product(Symbol a,Symbol b) { return term(sets.CartProd,a,b); }
static Theorem product_row_equivalence(void) {
  Symbol a=X,b=Y,body=term(boolean.Pair,ctx_lift(a),context.Bvar0),g=fun_graph(state,b,body),row=product(set_singleton(a),b);
  Theorem function=logic_from_truth(boolean.True,fun_graph_function(state,b,body));
  ThmBody criteria=*get_thm(theory_node(fun_injective_conditions(g)).definition);
  ThmBody unique=*get_thm(theory_node(criteria.y).definition);
  Symbol quantified=unique.y,w=fol_witness(quantified,false),p=unary(boolean.P0,w),q=unary(boolean.P1,w);
  Symbol members=and(set_in(p,g),set_in(q,g)),key=eq_value(unary(boolean.P1,p),unary(boolean.P1,q)),guard=and(members,key),x,y;
  Theorem left=fun_graph_witness(state,b,body,p,logic_extract(guard,set_in(p,g)),&x);
  Theorem right=fun_graph_witness(state,b,body,q,logic_extract(guard,set_in(q,g)),&y);
  Theorem px=logic_and_right(left),qy=logic_and_right(right);
  Theorem pv=matched(logic_eq_congruence(boolean.P1,px,px),eq_value(unary(boolean.P1,p),term(boolean.Pair,a,x)));
  Theorem qv=matched(logic_eq_congruence(boolean.P1,qy,qy),eq_value(unary(boolean.P1,q),term(boolean.Pair,a,y)));
  Theorem equal=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(pv),logic_extract(guard,key)),qv);
  equal=matched(logic_eq_congruence(boolean.P1,equal,equal),eq_value(x,y));
  px=matched(logic_eq_congruence(boolean.P0,px,px),eq_value(unary(boolean.P0,p),x));
  qy=matched(logic_eq_congruence(boolean.P0,qy,qy),eq_value(unary(boolean.P0,q),y));
  equal=logic_eq_transitive(logic_eq_transitive(px,equal),logic_eq_symmetry(qy));
  Theorem uq=fol_all_intro(quantified,logic_from_truth(boolean.True,proof_equation(logic_curry(equal))));
  Theorem conditions=bool_implications_conjoin(logic_and_left(function),bool_implications_conjoin(logic_and_right(function),uq));
  Theorem injective=logic_rewrite_reverse(conditions,fun_injective_criteria(g));
  Symbol image=fun_image(g),z=set_subset_witness(image,row),local=and(boolean.True,set_in(z,image)),e;
  Theorem projected=fun_projection_witness(g,z,true,logic_extract(local,set_in(z,image)),&e);
  Theorem origin=fun_graph_witness(state,b,body,e,logic_and_left(projected),&x);
  equal=logic_and_right(origin);
  equal=matched(logic_eq_congruence(boolean.P1,equal,equal),eq_value(unary(boolean.P1,e),term(boolean.Pair,a,x)));
  equal=logic_eq_transitive(logic_and_right(projected),equal);
  Symbol edge=term(boolean.Pair,a,x);
  Theorem in_a=logic_from_truth(local,proof_symm(set_singleton_contains(a)));
  Theorem shape=logic_from_truth(local,proof_equation(eq_reflexive(edge)));
  Theorem member=bool_implications_conjoin(shape,bool_implications_conjoin(in_a,logic_and_left(origin)));
  Theorem law=set_product_membership(edge,set_singleton(a),b);
  member=rewrite_back(member,proof_trans(law,fol_equal(get_thm(law)->f,get_thm(member)->y)));
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(equal),row,false));
  Theorem forward=set_subset_intro(image,row,logic_curry(member));
  z=set_subset_witness(row,image);local=and(boolean.True,set_in(z,row));
  Theorem parts=logic_rewrite(logic_extract(local,set_in(z,row)),set_product_membership(z,set_singleton(a),b));
  Theorem first=logic_rewrite(logic_and_left(logic_and_right(parts)),set_singleton_membership(unary(boolean.P0,z),a));
  x=unary(boolean.P1,z);edge=term(boolean.Pair,x,term(boolean.Pair,a,x));
  Theorem same=logic_from_truth(local,proof_equation(eq_reflexive(x)));
  equal=logic_eq_congruence(boolean.Pair,first,same);
  equal=logic_eq_transitive(logic_and_left(parts),equal);
  law=fun_graph_membership(state,b,body,edge);
  origin=fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(logic_and_right(logic_and_right(parts)),logic_from_truth(local,proof_equation(eq_reflexive(edge)))));
  member=logic_rewrite_reverse(origin,law);
  equal=matched(equal,eq_value(z,unary(boolean.P1,edge)));
  member=fun_projection_intro(g,z,edge,true,member,equal);
  Theorem backward=set_subset_intro(row,image,logic_curry(member));
  Theorem range=logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(image,row));
  Theorem domain=logic_from_truth(boolean.True,fun_graph_domain(state,b,body));
  return logic_close(equipotent_intro(b,row,g,bool_implications_conjoin(injective,bool_implications_conjoin(domain,range))));
}

static Theorem arithmetic_fact(const char *name,Symbol x,Symbol y,Symbol target) {
  return formula_fact(arithmetic_challenge(name),require_arithmetic_theorem,x,y,target);
}
static Symbol finite_sum_property(Symbol a,Symbol b) {
  Symbol u=set_union2(a,b),add=require_integer_add(state);
  return and(is_finite(b),term(boolean.Impl,set_disjoint(a,b),
    and(is_finite(u),eq_value(cardinality(u),term(add,cardinality(a),cardinality(b))))));
}
/* Keep induction's public predicate interface separate from set algebra. */
static Theorem predicate_evaluation(Symbol p,Symbol x) {
  return proof_trans(ite_round_definition(ctx_let(x,p)),fol_evaluate(x,p));
}
static Symbol union_predicate(Symbol p,Symbol a) {
  return ite_round(ctx_let(a,p));
}
static Symbol union_family_property(Symbol p,Symbol a) {
  return term(boolean.Impl,quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),p),union_predicate(p,set_bigunion(a)));
}
static Theorem finite_union_closure(void) {
  FolFold finitefold;fol_fold_begin(&finitefold,require_finite(state));
  Symbol symbol=definition_require(state,&cardinal_challenge("finite-union-closure")->recipe);
  ThmBody statement=*get_thm(theory_node(get_thm(opened(symbol,X,Y))->f).definition);
  Symbol guard=statement.x;ThmBody outer=*get_thm(theory_node(guard).definition),rest=*get_thm(theory_node(outer.y).definition),tail=*get_thm(theory_node(rest.y).definition);
  Symbol closure=tail.x,members=tail.y;
  Symbol rebound=ctx_comp(Y,ctx_keep(context.Tail)),predicate=union_family_property(rebound,context.Bvar0);
  Symbol ind=definition_require(state,&cardinal_challenge("finite-induction")->recipe),raw=get_thm(opened(ind,predicate,predicate))->f;
  ThmBody induction=*get_thm(theory_node(raw).definition),premises=*get_thm(theory_node(induction.x).definition);
  Theorem law=cardinal_fact("finite-induction",predicate,predicate,raw);
  Theorem base=logic_rewrite(logic_extract(guard,rest.x),ite_round_definition(ctx_let(boolean.False,Y)));
  Theorem empty=proof_congruence(context.Let,set_bigunion_empty(),proof_refl(Y));
  empty=proof_congruence(conditional.Ite,empty,proof_refl(term(boolean.Pair,boolean.True,boolean.False)));
  base=logic_rewrite_reverse(base,empty);
  base=logic_curry(logic_under(quant_all_implies(set_in(context.Bvar0,ctx_lift(boolean.False)),Y),base));
  Theorem evaluation=predicate_evaluation(predicate,boolean.False);
  base=logic_rewrite_reverse(matched(base,get_thm(evaluation)->f),evaluation);
  Symbol v=fol_witness(premises.y,false),a=unary(boolean.P0,v),x=unary(boolean.P1,v),insert=set_union2(a,set_singleton(x));
  Symbol fresh=not(set_in(x,a)),ih=union_family_property(Y,a),g=and(and(guard,fresh),ih);
  Symbol allinsert=quant_all_implies(set_in(context.Bvar0,ctx_lift(insert)),Y),local=and(g,allinsert);
  Symbol oldall=quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),Y),w=fol_witness(oldall,false),h=and(local,set_in(w,a));
  Theorem member=logic_rewrite_reverse(logic_or_intro(logic_extract(h,set_in(w,a)),eq_value(w,x),false),set_insert_membership(w,a,x));
  Theorem one=apply(fol_all_eliminate(logic_extract(h,allinsert),w),member);
  Theorem old=fol_all_intro(oldall,logic_curry(one));
  Theorem prior=apply(logic_extract(local,ih),old);
  member=logic_rewrite_reverse(logic_or_intro(logic_from_truth(local,proof_equation(eq_reflexive(x))),set_in(x,a),true),set_insert_membership(x,a,x));
  one=apply(fol_all_eliminate(logic_extract(local,allinsert),x),member);
  Theorem next=fol_all_eliminate(logic_extract(local,closure),term(boolean.Pair,set_bigunion(a),x));
  next=apply(next,bool_implications_conjoin(prior,one));
  next=matched(next,union_predicate(Y,set_union2(set_bigunion(a),x)));
  Theorem change=proof_congruence(context.Let,set_bigunion_insert(a,x),proof_refl(Y));
  change=proof_congruence(conditional.Ite,change,proof_refl(term(boolean.Pair,boolean.True,boolean.False)));
  next=logic_rewrite_reverse(next,change);
  Theorem step=matched(logic_curry(logic_curry(logic_curry(next))),get_thm(fol_evaluate(v,fol_body(premises.y,false)))->f);
  Theorem steps=fol_all_intro(premises.y,step);
  Theorem all=apply(logic_from_truth(guard,law),bool_implications_conjoin(base,steps));
  Theorem result=apply(fol_all_eliminate(all,X),logic_extract(guard,outer.x));
  result=matched(result,union_family_property(Y,X));result=apply(result,logic_extract(guard,members));
  result=matched(result,union_predicate(Y,set_bigunion(X)));
  result=logic_rewrite_reverse(result,ite_round_definition(ctx_let(set_bigunion(X),Y)));
  fol_fold_end(&finitefold);return result;
}
static Theorem finite_disjoint_union(void) {
  Symbol add=require_integer_add(state),next=require_integer_successor(state),nat=require_natural(state),integer=require_integer(state),toint=require_to_int(state);
  Symbol ops[]={add,next,integer,toint,require_cardinality(state),sets.Disjoint};FolFold folds[6];
  proof_recipes_add_constructor(require_finite(state));
  for(size_t i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol a=X,guard=is_finite(a),ca=cardinality(a),zero=boolean.False;
  Symbol predicate=finite_sum_property(ctx_lift(a),context.Bvar0);
  Symbol ind=definition_require(state,&cardinal_challenge("finite-induction")->recipe);
  Symbol raw=get_thm(opened(ind,predicate,predicate))->f;
  ThmBody induction=*get_thm(theory_node(raw).definition),premise=*get_thm(theory_node(induction.x).definition);
  Theorem law=cardinal_fact("finite-induction",predicate,predicate,raw);
  Theorem f0=logic_from_truth(guard,cardinal_fact("finite-empty",zero,zero,is_finite(zero)));
  Theorem c0=logic_from_truth(guard,cardinal_fact("cardinality-empty",zero,zero,eq_value(cardinality(zero),zero)));
  Theorem int_a=apply(logic_from_truth(guard,arithmetic_fact("int-natural",ca,ca,term(boolean.Impl,guard,unary(integer,ca)))),logic_assume(guard));
  Theorem id=apply(logic_from_truth(guard,arithmetic_fact("to-int-identity",ca,ca,term(boolean.Impl,unary(integer,ca),eq_value(unary(toint,ca),ca)))),int_a);
  Theorem az=logic_from_truth(guard,arithmetic_fact("int-add-zero-right",ca,ca,eq_value(term(add,ca,zero),unary(toint,ca))));
  Theorem sum=fol_object_congruence(c0,term(add,ctx_lift(ca),context.Bvar0));
  sum=logic_eq_transitive(logic_eq_transitive(sum,az),id);
  Theorem u0=set_union_empty_right(a);
  Theorem fin=logic_rewrite_reverse(logic_assume(guard),proof_diagonal_congruence(nat,proof_diagonal_congruence(require_cardinality(state),u0)));
  Theorem cards=logic_from_truth(guard,proof_equation(eq_introduce(proof_diagonal_congruence(require_cardinality(state),u0))));
  cards=logic_eq_transitive(cards,logic_eq_symmetry(sum));
  Symbol d0=set_disjoint(a,zero);
  Theorem base=bool_implications_conjoin(f0,logic_curry(logic_under(d0,bool_implications_conjoin(fin,cards))));
  base=matched(base,finite_sum_property(a,zero));
  Theorem eval=predicate_evaluation(predicate,zero);
  base=logic_rewrite_reverse(matched(base,get_thm(eval)->f),eval);
  Symbol pair=fol_witness(premise.y,false),b=unary(boolean.P0,pair),x=unary(boolean.P1,pair),j=set_union2(b,set_singleton(x)),u=set_union2(a,b),ux=set_union2(u,set_singleton(x));
  Symbol fresh=not(set_in(x,b)),property=finite_sum_property(a,b),outer=and(and(guard,fresh),property);
  Theorem ih=logic_extract(outer,property),fb=logic_and_left(ih);
  Symbol insertion=and(is_finite(b),fresh),inserted=and(is_finite(j),eq_value(cardinality(j),succ(cardinality(b))));
  Theorem insertlaw=cardinal_fact("finite-insert",b,x,term(boolean.Impl,insertion,inserted));
  Theorem bj=bool_implication_transitive(bool_implications_conjoin(fb,logic_extract(outer,fresh)),proof_as_application(insertlaw,boolean.Impl,insertion,inserted));
  Symbol disjoint=set_disjoint(a,j),local=and(outer,disjoint);
  Theorem parts=bool_implication_transitive(logic_extract(local,disjoint),set_disjoint_insert_parts(a,b,x));
  Theorem old=apply(logic_weaken(local,logic_and_right(ih)),logic_and_left(parts));
  Theorem absence=bool_implications_conjoin(logic_and_right(parts),logic_extract(local,fresh));
  Symbol atoms[]={set_in(x,a),set_in(x,b)};
  absence=logic_rewrite(absence,boolean_equation(and(not(atoms[0]),not(atoms[1])),not(term(boolean.Or,atoms[0],atoms[1])),2,atoms));
  absence=logic_rewrite_reverse(absence,proof_diagonal_congruence(boolean.Not,set_union2_membership(x,a,b)));
  insertion=and(is_finite(u),not(set_in(x,u)));inserted=and(is_finite(ux),eq_value(cardinality(ux),succ(cardinality(u))));
  insertlaw=cardinal_fact("finite-insert",u,x,term(boolean.Impl,insertion,inserted));
  Theorem result=bool_implication_transitive(bool_implications_conjoin(logic_and_left(old),absence),proof_as_application(insertlaw,boolean.Impl,insertion,inserted));
  Theorem rearrange=set_union_insert(a,b,x),ce=proof_diagonal_congruence(require_cardinality(state),rearrange);
  fin=logic_rewrite_reverse(logic_and_left(result),proof_diagonal_congruence(nat,ce));
  cards=logic_from_truth(local,proof_equation(eq_introduce(ce)));
  cards=logic_eq_transitive(cards,logic_and_right(result));
  Symbol cu=cardinality(u),cb=cardinality(b),scb=succ(cb),sumcb=term(add,ca,cb);
  Theorem sn=apply(logic_from_truth(local,arithmetic_fact("int-succ-natural",cu,cu,term(boolean.Impl,is_finite(u),eq_value(unary(next,cu),succ(cu))))),logic_and_left(old));
  cards=logic_eq_transitive(cards,logic_eq_symmetry(sn));
  cards=logic_eq_transitive(cards,fol_object_congruence(logic_and_right(old),unary(next,context.Bvar0)));
  Theorem recur=logic_from_truth(local,arithmetic_fact("int-add-succ-right",ca,cb,eq_value(term(add,ca,unary(next,cb)),unary(next,sumcb))));
  cards=logic_eq_transitive(cards,logic_eq_symmetry(recur));
  sn=apply(logic_from_truth(local,arithmetic_fact("int-succ-natural",cb,cb,term(boolean.Impl,is_finite(b),eq_value(unary(next,cb),scb)))),logic_weaken(local,fb));
  sn=logic_eq_transitive(sn,logic_eq_symmetry(logic_weaken(local,logic_and_right(bj))));
  cards=logic_eq_transitive(cards,fol_object_congruence(sn,term(add,ctx_lift(ca),context.Bvar0)));
  Theorem step=bool_implications_conjoin(logic_and_left(bj),logic_curry(bool_implications_conjoin(fin,cards)));
  step=matched(step,finite_sum_property(a,j));
  /* Evaluate the public induction step once at its shared pair witness. */
  Symbol evaluated=get_thm(fol_evaluate(pair,fol_body(premise.y,false)))->f;
  step=logic_curry(logic_curry(step));step=matched(step,evaluated);
  Theorem steps=fol_all_intro(premise.y,step);
  Theorem all=apply(logic_from_truth(guard,law),bool_implications_conjoin(base,steps));
  Symbol finalguard=and(guard,and(is_finite(Y),set_disjoint(a,Y)));
  FolFold finite_fold;fol_fold_begin(&finite_fold,require_finite(state));
  Theorem at=fol_all_eliminate(logic_weaken(finalguard,all),Y);
  Theorem fin_name=opened(require_finite(state),Y,Y);
  fin_name=proof_trans(fin_name,fol_equal(get_thm(fin_name)->f,is_finite(Y)));
  at=apply(at,logic_rewrite_reverse(logic_extract(finalguard,is_finite(Y)),fin_name));
  at=matched(at,finite_sum_property(a,Y));
  Theorem answer=apply(logic_and_right(at),logic_extract(finalguard,set_disjoint(a,Y)));
  fol_fold_end(&finite_fold);
  for(size_t i=6;i--;)fol_fold_end(folds+i);
  return answer;
}

static Symbol finite_product_property(Symbol a,Symbol b) {
  Symbol p=product(a,b);
  return and(is_finite(a),and(is_finite(p),eq_value(cardinality(p),term(require_integer_mul(state),cardinality(a),cardinality(b)))));
}
static Theorem finite_product(void) {
  Symbol mul=require_integer_mul(state),add=require_integer_add(state),next=require_integer_successor(state),nat=require_natural(state),card=require_cardinality(state);
  Symbol ops[]={mul,add,next,card,sets.CartProd};FolFold folds[5];
  for(size_t i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  proof_recipes_add_constructor(require_finite(state));
  Symbol b=Y,cb=cardinality(b),guard=is_finite(b),zero=boolean.False,predicate=finite_product_property(context.Bvar0,ctx_lift(b));
  Symbol ind=definition_require(state,&cardinal_challenge("finite-induction")->recipe),raw=get_thm(opened(ind,predicate,predicate))->f;
  ThmBody induction=*get_thm(theory_node(raw).definition),premise=*get_thm(theory_node(induction.x).definition);
  Theorem law=cardinal_fact("finite-induction",predicate,predicate,raw);
  Theorem f0=logic_from_truth(guard,cardinal_fact("finite-empty",zero,zero,is_finite(zero)));
  Theorem c0=logic_from_truth(guard,cardinal_fact("cardinality-empty",zero,zero,eq_value(cardinality(zero),zero)));
  Theorem empty=set_product_empty(b),ec=proof_diagonal_congruence(card,empty);
  Theorem fp=logic_rewrite_reverse(f0,proof_diagonal_congruence(nat,ec));
  Theorem cp=logic_eq_transitive(logic_from_truth(guard,proof_equation(eq_introduce(ec))),c0);
  Theorem mz=fol_object_congruence(c0,term(mul,context.Bvar0,ctx_lift(cb)));
  mz=logic_eq_transitive(mz,logic_from_truth(guard,arithmetic_fact("int-mul-zero-left",cb,cb,eq_value(term(mul,zero,cb),zero))));
  Theorem base=bool_implications_conjoin(f0,bool_implications_conjoin(fp,logic_eq_transitive(cp,logic_eq_symmetry(mz))));
  Theorem eval=predicate_evaluation(predicate,zero);base=logic_rewrite_reverse(matched(base,get_thm(eval)->f),eval);
  Symbol pair=fol_witness(premise.y,false),a=unary(boolean.P0,pair),x=unary(boolean.P1,pair),ca=cardinality(a);
  Symbol fresh=not(set_in(x,a)),property=finite_product_property(a,b),outer=and(and(guard,fresh),property),j=set_union2(a,set_singleton(x));
  Symbol p=product(a,b),row=product(set_singleton(x),b),u=set_union2(p,row);
  Theorem ih=logic_extract(outer,property),fa=logic_and_left(ih),old=logic_and_right(ih);
  Symbol ins=and(is_finite(a),fresh),out=and(is_finite(j),eq_value(cardinality(j),succ(ca)));
  Theorem inserted=cardinal_fact("finite-insert",a,x,term(boolean.Impl,ins,out));
  inserted=bool_implication_transitive(bool_implications_conjoin(fa,logic_extract(outer,fresh)),proof_as_application(inserted,boolean.Impl,ins,out));
  Theorem ep=logic_from_truth(outer,cardinal_fact("equipotence-product-row",x,b,equipotent(b,row)));
  Symbol ceq=eq_value(cb,cardinality(row));
  Theorem invariance=cardinal_fact("cardinality-invariant",b,row,term(boolean.Impl,equipotent(b,row),ceq));
  Theorem cr=bool_implication_transitive(ep,proof_as_application(invariance,boolean.Impl,equipotent(b,row),ceq));
  Theorem fr=logic_eq_rewrite(logic_extract(outer,guard),matched(fol_object_congruence(cr,unary(nat,context.Bvar0)),eq_value(is_finite(b),is_finite(row))));
  Theorem disjoint=bool_implication_transitive(logic_extract(outer,fresh),set_product_row_disjoint(a,b,x));
  Symbol sumguard=and(is_finite(p),and(is_finite(row),set_disjoint(p,row)));
  Symbol sumclaim=and(is_finite(u),eq_value(cardinality(u),term(add,cardinality(p),cardinality(row))));
  Theorem sumlaw=cardinal_fact("finite-disjoint-union",p,row,term(boolean.Impl,sumguard,sumclaim));
  Theorem sum=bool_implication_transitive(bool_implications_conjoin(logic_and_left(old),bool_implications_conjoin(fr,disjoint)),proof_as_application(sumlaw,boolean.Impl,sumguard,sumclaim));
  Theorem split=set_product_insert(a,b,x),splitcard=proof_diagonal_congruence(card,split);
  fp=logic_rewrite_reverse(logic_and_left(sum),proof_diagonal_congruence(nat,splitcard));
  cp=logic_eq_transitive(logic_from_truth(outer,proof_equation(eq_introduce(splitcard))),logic_and_right(sum));
  Theorem change=fol_object_congruence(logic_and_right(old),term(add,context.Bvar0,ctx_lift(cardinality(row))));
  cp=logic_eq_transitive(cp,change);
  change=fol_object_congruence(logic_eq_symmetry(cr),term(add,ctx_lift(term(mul,ca,cb)),context.Bvar0));
  cp=logic_eq_transitive(cp,change);
  Theorem recurrence=arithmetic_fact("int-mul-succ-left",ca,cb,eq_value(term(mul,unary(next,ca),cb),term(add,term(mul,ca,cb),cb)));
  cp=logic_eq_transitive(cp,logic_eq_symmetry(logic_from_truth(outer,recurrence)));
  Theorem successor=apply(logic_from_truth(outer,arithmetic_fact("int-succ-natural",ca,ca,term(boolean.Impl,is_finite(a),eq_value(unary(next,ca),succ(ca))))),fa);
  successor=logic_eq_transitive(successor,logic_eq_symmetry(logic_and_right(inserted)));
  cp=logic_eq_transitive(cp,fol_object_congruence(successor,term(mul,context.Bvar0,ctx_lift(cb))));
  Theorem step=bool_implications_conjoin(logic_and_left(inserted),bool_implications_conjoin(fp,cp));
  Symbol evaluated=get_thm(fol_evaluate(pair,fol_body(premise.y,false)))->f;
  step=matched(logic_curry(logic_curry(step)),evaluated);
  Theorem steps=fol_all_intro(premise.y,step);
  Theorem all=apply(logic_from_truth(guard,law),bool_implications_conjoin(base,steps));
  Symbol finalguard=and(is_finite(X),guard);FolFold finite_fold;fol_fold_begin(&finite_fold,require_finite(state));
  Theorem at=fol_all_eliminate(logic_weaken(finalguard,all),X);
  Theorem named=opened(require_finite(state),X,X);named=proof_trans(named,fol_equal(get_thm(named)->f,is_finite(X)));
  at=apply(at,logic_rewrite_reverse(logic_extract(finalguard,is_finite(X)),named));
  at=matched(at,finite_product_property(X,b));Theorem answer=logic_and_right(at);
  fol_fold_end(&finite_fold);for(size_t i=5;i--;)fol_fold_end(folds+i);
  return answer;
}

static Theorem finite_adjoin(Symbol a,Symbol x,Theorem finite) {
  Symbol guard=get_thm(finite)->x,member=set_in(x,a),old=and(guard,member),fresh=and(guard,not(member)),j=set_union2(a,set_singleton(x));
  Theorem same=bool_implication_transitive(logic_extract(old,member),set_insert_absorb(a,x));
  same=fol_predicate_congruence(logic_eq_symmetry(same),is_finite(context.Bvar0));
  same=matched(same,eq_value(is_finite(a),is_finite(j)));
  Theorem first=logic_eq_rewrite(logic_weaken(old,finite),same);
  Symbol premise=and(is_finite(a),not(member)),conclusion=and(is_finite(j),eq_value(cardinality(j),succ(cardinality(a))));
  Theorem law=cardinal_fact("finite-insert",a,x,term(boolean.Impl,premise,conclusion));
  Theorem second=bool_implication_transitive(bool_implications_conjoin(logic_weaken(fresh,finite),logic_extract(fresh,not(member))),proof_as_application(law,boolean.Impl,premise,conclusion));
  Symbol cases=term(boolean.Or,member,not(member));
  return logic_or_cases(logic_from_truth(guard,boolean_tautology(cases,1,&member)),first,logic_and_left(second));
}
static Theorem finite_image(void) {
  Symbol card=require_cardinality(state),nat=require_natural(state);FolFold card_fold,image_fold;fol_fold_begin(&card_fold,card);fol_fold_binder_begin(&image_fold,sets.Image,2);
  proof_recipes_add_constructor(require_finite(state));
  Symbol rebound=ctx_comp(Y,ctx_keep(context.Tail));
  Symbol predicate=is_finite(set_image(context.Bvar0,rebound));
  Symbol ind=definition_require(state,&cardinal_challenge("finite-induction")->recipe),raw=get_thm(opened(ind,predicate,predicate))->f;
  ThmBody induction=*get_thm(theory_node(raw).definition),premise=*get_thm(theory_node(induction.x).definition);
  Theorem law=cardinal_fact("finite-induction",predicate,predicate,raw);
  Theorem empty=set_image_empty(Y);
  Theorem f0=logic_from_truth(boolean.True,cardinal_fact("finite-empty",boolean.False,boolean.False,is_finite(boolean.False)));
  Theorem base=logic_rewrite_reverse(f0,proof_diagonal_congruence(nat,proof_diagonal_congruence(card,empty)));
  Theorem eval=predicate_evaluation(predicate,boolean.False);base=logic_rewrite_reverse(matched(base,get_thm(eval)->f),eval);
  Symbol pair=fol_witness(premise.y,false),a=unary(boolean.P0,pair),x=unary(boolean.P1,pair),j=set_union2(a,set_singleton(x));
  Symbol fresh=not(set_in(x,a)),im=set_image(a,Y),property=is_finite(im),guard=and(and(boolean.True,fresh),property);
  Theorem next=finite_adjoin(im,ctx_let(x,Y),logic_extract(guard,property));
  Theorem change=proof_diagonal_congruence(nat,proof_diagonal_congruence(card,set_image_insert(a,Y,x)));
  next=logic_rewrite_reverse(next,change);
  next=matched(next,is_finite(set_image(j,Y)));
  next=matched(logic_curry(logic_curry(next)),get_thm(fol_evaluate(pair,fol_body(premise.y,false)))->f);
  Theorem steps=fol_all_intro(premise.y,next);
  Theorem all=apply(logic_from_truth(boolean.True,law),bool_implications_conjoin(base,steps));
  FolFold finite_fold;fol_fold_begin(&finite_fold,require_finite(state));
  Theorem at=fol_all_eliminate(logic_from_truth(is_finite(X),logic_close(all)),X);
  Theorem named=opened(require_finite(state),X,X);named=proof_trans(named,fol_equal(get_thm(named)->f,is_finite(X)));
  at=apply(at,logic_rewrite_reverse(logic_assume(is_finite(X)),named));
  at=matched(at,is_finite(set_image(X,Y)));
  fol_fold_end(&finite_fold);fol_fold_end(&image_fold);fol_fold_end(&card_fold);return at;
}
static Theorem finite_powerset(void){
  Symbol card=require_cardinality(state),nat=require_natural(state);FolFold cardfold,imagefold;
  fol_fold_begin(&cardfold,card);fol_fold_binder_begin(&imagefold,sets.Image,2);
  proof_recipes_add_constructor(require_finite(state));
  Symbol predicate=is_finite(set_powerset(context.Bvar0)),ind=definition_require(state,&cardinal_challenge("finite-induction")->recipe),
    raw=get_thm(opened(ind,predicate,predicate))->f;
  ThmBody induction=*get_thm(theory_node(raw).definition),premise=*get_thm(theory_node(induction.x).definition);
  Theorem law=cardinal_fact("finite-induction",predicate,predicate,raw);
  Theorem base=logic_from_truth(boolean.True,cardinal_fact("finite-singleton",boolean.False,Y,is_finite(set_singleton(boolean.False))));
  base=logic_rewrite_reverse(base,proof_diagonal_congruence(nat,proof_diagonal_congruence(card,set_powerset_empty())));
  Theorem eval=predicate_evaluation(predicate,boolean.False);
  base=logic_rewrite_reverse(matched(base,get_thm(eval)->f),eval);
  Symbol pair=fol_witness(premise.y,false),a=unary(boolean.P0,pair),x=unary(boolean.P1,pair),
    fresh=not(set_in(x,a)),pa=set_powerset(a),property=is_finite(pa),g=and(and(boolean.True,fresh),property),
    body=set_union2(context.Bvar0,set_singleton(ctx_lift(x))),im=set_image(pa,body),target=set_union2(pa,im);
  Theorem ih=logic_extract(g,property);
  Theorem image=cardinal_fact("finite-image",pa,body,term(boolean.Impl,property,is_finite(im)));
  image=apply(logic_from_truth(g,image),ih);
  Theorem unite=cardinal_fact("finite-union",pa,im,term(boolean.Impl,and(property,is_finite(im)),is_finite(target)));
  Theorem next=apply(logic_from_truth(g,unite),bool_implications_conjoin(ih,image));
  Theorem change=proof_diagonal_congruence(nat,proof_diagonal_congruence(card,set_powerset_insert(a,x)));
  next=logic_rewrite_reverse(next,change);
  next=matched(logic_curry(logic_curry(next)),get_thm(fol_evaluate(pair,fol_body(premise.y,false)))->f);
  Theorem steps=fol_all_intro(premise.y,next);
  Theorem all=apply(logic_from_truth(boolean.True,law),bool_implications_conjoin(base,steps));
  FolFold finitefold;fol_fold_begin(&finitefold,require_finite(state));
  Theorem at=fol_all_eliminate(logic_from_truth(is_finite(X),logic_close(all)),X);
  Theorem named=opened(require_finite(state),X,X);named=proof_trans(named,fol_equal(get_thm(named)->f,is_finite(X)));
  at=apply(at,logic_rewrite_reverse(logic_assume(is_finite(X)),named));
  at=matched(at,is_finite(set_powerset(X)));
  fol_fold_end(&finitefold);fol_fold_end(&imagefold);fol_fold_end(&cardfold);return at;
}

/* A finite image has a finite section. Choice is used only to choose one
 * preimage per target, so neither injectivity nor a finite source is needed.
 * Keeping the image body folded avoids traversing it for every witness. */
static Theorem finite_image_section(void) {
  FolFold card_fold,image_fold;
  fol_fold_begin(&card_fold,require_cardinality(state));
  fol_fold_binder_begin(&image_fold,sets.Image,2);
  Symbol b=unary(boolean.P0,X),a=unary(boolean.P1,X),f=Y,im=set_image(a,f);
  Symbol guard=and(is_finite(b),set_subset(b,im));
  Symbol rebound=ctx_comp(f,ctx_keep(context.Tail));
  Symbol predicate=and(set_in(context.Bvar0,ctx_lift(ctx_lift(a))),
    eq_value(ctx_lift(context.Bvar0),rebound));
  Symbol choose=quant_choice(predicate),section=set_image(b,choose);

  /* For every z in B, its chosen preimage lies in A and maps to z. */
  Symbol z=set_subset_witness(section,a),local=and(guard,set_in(z,section));
  Theorem origin=logic_rewrite(logic_extract(local,set_in(z,section)),set_image_membership(z,b,choose));
  Symbol t=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
  Theorem in_image=apply(apply(logic_from_truth(local,proof_equation(set_subset_eliminate(t,b,im))),
    logic_extract(local,set_subset(b,im))),logic_and_left(origin));
  Theorem witnesses=logic_rewrite(in_image,set_image_membership(t,a,f));
  witnesses=fol_exists_eliminate(witnesses);
  Symbol selected=get_thm(fol_value(t,choose))->f;
  witnesses=matched(witnesses,and(set_in(selected,a),eq_value(t,ctx_let(selected,f))));
  origin=matched(origin,and(set_in(t,b),eq_value(z,selected)));
  Theorem member=logic_eq_rewrite(logic_and_left(witnesses),
    logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(origin)),a,false));
  Theorem subset=set_subset_intro(section,a,logic_curry(member));

  /* Every image value of the section is its originating target. */
  Symbol recovered=set_image(section,f);z=set_subset_witness(recovered,b);local=and(guard,set_in(z,recovered));
  origin=logic_rewrite(logic_extract(local,set_in(z,recovered)),set_image_membership(z,section,f));
  Symbol x=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
  Theorem source=logic_rewrite(logic_and_left(origin),set_image_membership(x,b,choose));
  t=fol_witness(get_thm(source)->y,true);source=fol_exists_eliminate(source);
  in_image=apply(apply(logic_from_truth(local,proof_equation(set_subset_eliminate(t,b,im))),
    logic_extract(local,set_subset(b,im))),logic_and_left(source));
  witnesses=fol_exists_eliminate(logic_rewrite(in_image,set_image_membership(t,a,f)));
  selected=get_thm(fol_value(t,choose))->f;
  witnesses=matched(witnesses,and(set_in(selected,a),eq_value(t,ctx_let(selected,f))));
  source=matched(source,and(set_in(t,b),eq_value(x,selected)));
  origin=matched(origin,and(set_in(x,section),eq_value(z,ctx_let(x,f))));
  Theorem same=fol_object_congruence(logic_and_right(source),f);
  same=matched(same,eq_value(ctx_let(x,f),ctx_let(selected,f)));
  same=logic_eq_transitive(logic_and_right(origin),same);
  same=logic_eq_transitive(same,logic_eq_symmetry(logic_and_right(witnesses)));
  member=logic_eq_rewrite(logic_and_left(source),logic_eq_argument(sets.In,logic_eq_symmetry(same),b,false));
  Theorem forward=set_subset_intro(recovered,b,logic_curry(member));

  z=set_subset_witness(b,recovered);local=and(guard,set_in(z,b));
  in_image=apply(apply(logic_from_truth(local,proof_equation(set_subset_eliminate(z,b,im))),
    logic_extract(local,set_subset(b,im))),logic_extract(local,set_in(z,b)));
  witnesses=fol_exists_eliminate(logic_rewrite(in_image,set_image_membership(z,a,f)));
  selected=get_thm(fol_value(z,choose))->f;
  witnesses=matched(witnesses,and(set_in(selected,a),eq_value(z,ctx_let(selected,f))));
  Theorem law=set_image_membership(selected,b,choose);
  Theorem reflexive=logic_from_truth(local,proof_equation(eq_introduce(proof_refl(selected))));
  member=fol_exists_intro(get_thm(law)->f,z,bool_implications_conjoin(logic_extract(local,set_in(z,b)),reflexive));
  member=logic_rewrite_reverse(member,law);
  law=set_image_membership(z,section,f);
  member=fol_exists_intro(get_thm(law)->f,selected,bool_implications_conjoin(member,logic_and_right(witnesses)));
  member=logic_rewrite_reverse(member,law);
  Theorem backward=set_subset_intro(b,recovered,logic_curry(member));
  Theorem equality=logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(recovered,b));
  law=cardinal_fact("finite-image",b,choose,term(boolean.Impl,is_finite(b),is_finite(section)));
  Theorem finite=bool_implication_transitive(logic_extract(guard,is_finite(b)),proof_as_application(law,boolean.Impl,is_finite(b),is_finite(section)));
  Symbol statement=definition_require(state,&cardinal_challenge("finite-image-section")->recipe);
  ThmBody conclusion=*get_thm(theory_node(get_thm(opened(statement,X,Y))->f).definition);
  Theorem finite_definition=opened(require_finite(state),section,section);
  finite_definition=proof_trans(finite_definition,fol_equal(get_thm(finite_definition)->f,is_finite(section)));
  finite=logic_rewrite_reverse(finite,finite_definition);
  FolFold finite_fold;fol_fold_begin(&finite_fold,require_finite(state));
  Theorem result=fol_exists_intro(conclusion.y,section,bool_implications_conjoin(finite,bool_implications_conjoin(subset,equality)));
  fol_fold_end(&finite_fold);
  fol_fold_end(&image_fold);fol_fold_end(&card_fold);return result;
}

static Symbol nat_card(Symbol a){return unary(require_to_nat(state),cardinality(a));}
static Theorem nat_card_finite(Symbol a,Theorem finite) {
  Symbol target=eq_value(nat_card(a),cardinality(a));
  Theorem law=cardinal_fact("finite-cardinality",a,a,term(boolean.Impl,is_finite(a),target));
  return bool_implication_transitive(finite,proof_as_application(law,boolean.Impl,is_finite(a),target));
}
static Theorem nat_card_infinite(Symbol a,Theorem infinite) {
  Symbol target=eq_value(nat_card(a),boolean.False),premise=not(is_finite(a));
  Theorem law=arithmetic_fact("to-nat-default",cardinality(a),cardinality(a),term(boolean.Impl,premise,target));
  return bool_implication_transitive(infinite,proof_as_application(law,boolean.Impl,premise,target));
}
/* Retract a nonempty subset onto itself; finiteness follows from finite image.
 * This avoids an additional induction over finite sets. */
static Theorem finite_subset(void) {
  FolFold fold;fol_fold_begin(&fold,require_cardinality(state));
  Symbol a=X,b=Y,guard=and(is_finite(b),set_subset(a,b)),empty=eq_value(a,boolean.False);
  Symbol yes=and(guard,empty),no=and(guard,not(empty));
  Theorem base=logic_from_truth(yes,cardinal_fact("finite-empty",X,Y,is_finite(boolean.False)));
  Theorem empty_card=fol_object_congruence(logic_eq_symmetry(logic_extract(yes,empty)),cardinality(context.Bvar0));
  base=logic_eq_rewrite(base,matched(fol_object_congruence(empty_card,unary(require_natural(state),context.Bvar0)),eq_value(is_finite(boolean.False),is_finite(a))));
  Theorem regular=apply(logic_from_truth(no,proof_equation(set_regularity(a))),logic_extract(no,not(empty)));
  Symbol c=fol_witness(get_thm(regular)->y,true);Theorem cm=logic_and_left(fol_exists_eliminate(regular));
  Symbol body=ite(set_in(context.Bvar0,ctx_lift(a)),context.Bvar0,ctx_lift(c)),image=set_image(b,body);
  Symbol z=set_subset_witness(image,a),local=and(no,set_in(z,image));
  Theorem origin=logic_rewrite(logic_extract(local,set_in(z,image)),set_image_membership(z,b,body));
  Symbol x=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
  Symbol test=set_in(x,a),chosen=ite(test,x,c);
  origin=matched(origin,and(set_in(x,b),eq_value(z,chosen)));
  Symbol hit=and(local,test),miss=and(local,not(test));
  Theorem left=logic_eq_rewrite(logic_extract(hit,test),logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(hit,ite_selection(test,x,c,true))),a,false));
  left=logic_weaken(hit,left);
  Theorem right=logic_eq_rewrite(logic_weaken(miss,cm),logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(miss,ite_selection(test,x,c,false))),a,false));
  Theorem cases=logic_from_truth(local,proof_symm(bool_or_complement(test)));
  Theorem member=logic_or_cases(cases,left,right);
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(origin)),a,false));
  Theorem forward=set_subset_intro(image,a,logic_curry(member));
  z=set_subset_witness(a,image);local=and(no,set_in(z,a));
  Theorem mb=apply(apply(logic_from_truth(local,proof_equation(set_subset_eliminate(z,a,b))),logic_extract(local,set_subset(a,b))),logic_extract(local,set_in(z,a)));
  Theorem value=logic_eq_symmetry(logic_weaken(local,ite_selection(set_in(z,a),z,c,true)));
  Theorem law=set_image_membership(z,b,body);
  member=fol_exists_intro(get_thm(law)->f,z,bool_implications_conjoin(mb,value));member=logic_rewrite_reverse(member,law);
  Theorem backward=set_subset_intro(a,image,logic_curry(member));
  Theorem same=logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(image,a));
  Theorem finite=cardinal_fact("finite-image",b,body,term(boolean.Impl,is_finite(b),is_finite(image)));
  finite=bool_implication_transitive(logic_extract(no,is_finite(b)),proof_as_application(finite,boolean.Impl,is_finite(b),is_finite(image)));
  Theorem cards=fol_object_congruence(same,cardinality(context.Bvar0));
  finite=logic_eq_rewrite(finite,matched(fol_object_congruence(cards,unary(require_natural(state),context.Bvar0)),eq_value(is_finite(image),is_finite(a))));
  Theorem result=logic_or_cases(logic_from_truth(guard,proof_symm(bool_or_complement(empty))),base,finite);
  fol_fold_end(&fold);return result;
}
static Theorem finite_union(void) {
  FolFold fold;fol_fold_begin(&fold,require_cardinality(state));
  Symbol a=X,b=Y,d=set_difference(b,a),g=and(is_finite(a),is_finite(b));
  Theorem subset=logic_from_truth(g,proof_equation(set_select_subset(b,not(set_in(context.Bvar0,ctx_lift(a))))));
  subset=matched(subset,set_subset(d,b));
  Symbol pre=and(is_finite(b),set_subset(d,b));
  Theorem law=cardinal_fact("finite-subset",d,b,term(boolean.Impl,pre,is_finite(d)));
  Theorem fd=bool_implication_transitive(bool_implications_conjoin(logic_extract(g,is_finite(b)),subset),proof_as_application(law,boolean.Impl,pre,is_finite(d)));
  Symbol joined=set_union2(a,d),sum=term(require_integer_add(state),cardinality(a),cardinality(d));
  pre=and(is_finite(a),and(is_finite(d),set_disjoint(a,d)));
  Symbol out=and(is_finite(joined),eq_value(cardinality(joined),sum));
  law=cardinal_fact("finite-disjoint-union",a,d,term(boolean.Impl,pre,out));
  Theorem args=bool_implications_conjoin(logic_extract(g,is_finite(a)),bool_implications_conjoin(fd,logic_from_truth(g,set_disjoint_difference(a,b))));
  Theorem finite=logic_and_left(bool_implication_transitive(args,proof_as_application(law,boolean.Impl,pre,out)));
  Theorem change=proof_diagonal_congruence(require_natural(state),proof_diagonal_congruence(require_cardinality(state),set_union_difference(a,b)));
  Theorem result=logic_rewrite(finite,change);fol_fold_end(&fold);return result;
}
static Theorem finite_subset_cardinality(void) {
  FolFold fold;fol_fold_begin(&fold,require_cardinality(state));
  Symbol a=X,b=Y,d=set_difference(b,a),joined=set_union2(a,d),guard=and(is_finite(b),set_subset(a,b));
  Theorem fa=cardinal_fact("finite-subset",a,b,term(boolean.Impl,guard,is_finite(a)));
  fa=proof_as_application(fa,boolean.Impl,guard,is_finite(a));
  Theorem ds=logic_from_truth(guard,proof_equation(set_select_subset(b,not(set_in(context.Bvar0,ctx_lift(a))))));ds=matched(ds,set_subset(d,b));
  Symbol dp=and(is_finite(b),set_subset(d,b));
  Theorem fd=cardinal_fact("finite-subset",d,b,term(boolean.Impl,dp,is_finite(d)));
  fd=bool_implication_transitive(bool_implications_conjoin(logic_extract(guard,is_finite(b)),ds),proof_as_application(fd,boolean.Impl,dp,is_finite(d)));
  Symbol w=set_subset_witness(joined,b),local=and(guard,set_in(w,joined)),ia=set_in(w,a),id=set_in(w,d);
  Theorem cases=logic_rewrite(logic_extract(local,set_in(w,joined)),set_union2_membership(w,a,d));
  Symbol left=and(local,ia),right=and(local,id);
  Theorem first=apply(apply(logic_from_truth(left,proof_equation(set_subset_eliminate(w,a,b))),logic_extract(left,set_subset(a,b))),logic_extract(left,ia));
  Theorem second=logic_and_left(logic_rewrite(logic_extract(right,id),set_difference_membership(w,b,a)));
  Theorem forward=set_subset_intro(joined,b,logic_curry(logic_or_cases(cases,first,second)));
  w=set_subset_witness(b,joined);local=and(guard,set_in(w,b));
  Theorem expansion=proof_trans(set_union2_membership(w,a,d),proof_congruence(boolean.Or,proof_refl(set_in(w,a)),set_difference_membership(w,b,a)));
  Symbol atoms[]={set_in(w,a),set_in(w,b)};
  Theorem taut=boolean_tautology(term(boolean.Impl,set_in(w,b),get_thm(expansion)->f),2,atoms);
  Theorem point=bool_implication_transitive(logic_extract(local,set_in(w,b)),proof_as_application(taut,boolean.Impl,set_in(w,b),get_thm(expansion)->f));
  Theorem backward=set_subset_intro(b,joined,logic_curry(logic_rewrite_reverse(point,expansion)));
  Theorem same=logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(joined,b));
  Theorem disdef=set_disjoint_definition(a,d);Symbol all=get_thm(disdef)->f,z=fol_witness(all,false),g=and(guard,set_in(z,a)),bad=and(g,set_in(z,d));
  Theorem denied=logic_and_right(logic_rewrite(logic_extract(bad,set_in(z,d)),set_difference_membership(z,b,a)));
  Theorem absent=refute_last(logic_extract(bad,set_in(z,a)),denied);
  Theorem disjoint=logic_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),disdef);
  Symbol sum=term(require_integer_add(state),cardinality(a),cardinality(d));
  Symbol pre=and(is_finite(a),and(is_finite(d),set_disjoint(a,d))),out=and(is_finite(joined),eq_value(cardinality(joined),sum));
  Theorem add=cardinal_fact("finite-disjoint-union",a,d,term(boolean.Impl,pre,out));
  add=bool_implication_transitive(bool_implications_conjoin(fa,bool_implications_conjoin(fd,disjoint)),proof_as_application(add,boolean.Impl,pre,out));
  Theorem size=logic_eq_transitive(logic_eq_symmetry(matched(fol_object_congruence(same,cardinality(context.Bvar0)),eq_value(cardinality(joined),cardinality(b)))),logic_and_right(add));
  Symbol ca=cardinality(a),cd=cardinality(d),shift=set_image(cd,term(require_integer_add(state),ctx_lift(ca),context.Bvar0)),union_=set_union2(ca,shift);
  Symbol np=and(N(ca),N(cd)),claim=and(N(sum),and(eq_value(union_,sum),set_disjoint(ca,shift)));
  Theorem interval=arithmetic_fact("natural-add-interval",ca,cd,term(boolean.Impl,np,claim));
  interval=bool_implication_transitive(bool_implications_conjoin(matched(fa,N(ca)),matched(fd,N(cd))),proof_as_application(interval,boolean.Impl,np,claim));
  Theorem eq=logic_and_left(logic_and_right(interval));
  w=set_subset_witness(ca,cardinality(b));local=and(guard,set_in(w,ca));
  Theorem inunion=logic_rewrite_reverse(logic_or_intro(logic_extract(local,set_in(w,ca)),set_in(w,shift),false),set_union2_membership(w,ca,shift));
  Theorem insum=logic_eq_rewrite(inunion,logic_eq_argument(sets.In,logic_weaken(local,eq),w,true));
  Theorem inb=logic_eq_rewrite(insum,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(local,size)),w,true));
  Theorem result=set_subset_intro(ca,cardinality(b),logic_curry(inb));
  fol_fold_end(&fold);return result;
}
static Theorem finite_subset_split(void){
 FolFold fold;fol_fold_begin(&fold,require_cardinality(state));
 Symbol a=X,b=Y,d=set_difference(b,a),joined=set_union2(a,d),g=and(is_finite(b),set_subset(a,b));
 Theorem fa=cardinal_fact("finite-subset",a,b,term(boolean.Impl,g,is_finite(a)));
 fa=proof_as_application(fa,boolean.Impl,g,is_finite(a));
 Theorem subset=logic_from_truth(g,proof_equation(set_select_subset(b,not(set_in(context.Bvar0,ctx_lift(a))))));
 subset=matched(subset,set_subset(d,b));
 Symbol dp=and(is_finite(b),set_subset(d,b));
 Theorem fd=cardinal_fact("finite-subset",d,b,term(boolean.Impl,dp,is_finite(d)));
 fd=bool_implication_transitive(bool_implications_conjoin(logic_extract(g,is_finite(b)),subset),proof_as_application(fd,boolean.Impl,dp,is_finite(d)));
 Theorem same=apply(logic_from_truth(g,proof_equation(set_lattice_selected(true,a,b))),logic_extract(g,set_subset(a,b)));
 same=logic_rewrite_reverse(same,proof_congruence(equality_axioms.Eq,set_union_difference(a,b),proof_refl(b)));
 Theorem disjoint=logic_from_truth(g,proof_equation(set_disjoint_difference(a,b)));
 Symbol pre=and(is_finite(a),and(is_finite(d),set_disjoint(a,d))),sum=term(require_integer_add(state),cardinality(a),cardinality(d)),
  out=and(is_finite(joined),eq_value(cardinality(joined),sum));
 Theorem law=cardinal_fact("finite-disjoint-union",a,d,term(boolean.Impl,pre,out));
 Theorem addition=bool_implication_transitive(bool_implications_conjoin(fa,bool_implications_conjoin(fd,disjoint)),proof_as_application(law,boolean.Impl,pre,out));
 Theorem size=fol_object_congruence(same,cardinality(context.Bvar0));
 size=matched(size,eq_value(cardinality(joined),cardinality(b)));
 Theorem result=logic_eq_transitive(logic_eq_symmetry(size),logic_and_right(addition));
 fol_fold_end(&fold);return result;
}

static Theorem finite_product_factor(Symbol a,Symbol b,bool second,Theorem finite,Theorem nonempty) {
  Symbol p=product(a,b),factor=second?b:a,other=second?a:b,guard=get_thm(finite)->x;
  Theorem regular=logic_from_truth(guard,proof_equation(set_regularity(other)));
  Theorem exists=apply(regular,nonempty);Symbol w=fol_witness(get_thm(exists)->y,true);
  Theorem member=logic_and_left(fol_exists_eliminate(exists));
  Theorem projection=bool_implication_transitive(member,set_product_projection(a,b,w,second));
  Symbol body=unary(second?boolean.P1:boolean.P0,context.Bvar0),im=set_image(p,body);
  Theorem law=cardinal_fact("finite-image",p,body,term(boolean.Impl,is_finite(p),is_finite(im)));
  Theorem fim=bool_implication_transitive(finite,proof_as_application(law,boolean.Impl,is_finite(p),is_finite(im)));
  Theorem change=fol_predicate_congruence(projection,is_finite(context.Bvar0));
  change=matched(change,eq_value(is_finite(im),is_finite(factor)));
  return logic_eq_rewrite(fim,change);
}
/* If a factor is infinite, the product has natural cardinality zero,
 * including when the other factor is empty. */
static Theorem infinite_product_zero(Symbol a,Symbol b,bool second,Theorem infinite,Theorem zero_card) {
  Symbol p=product(a,b),other=second?a:b,guard=get_thm(infinite)->x,empty=eq_value(other,boolean.False),old=and(guard,empty),nonempty=and(guard,not(empty));
  Theorem same=fol_object_congruence(logic_extract(old,empty),second?product(context.Bvar0,ctx_lift(b)):product(ctx_lift(a),context.Bvar0));
  Theorem law=second?set_product_empty(b):set_product_empty_right(a);
  same=logic_eq_transitive(same,logic_from_truth(old,proof_equation(eq_introduce(law))));
  Theorem first=fol_object_congruence(same,nat_card(context.Bvar0));
  first=matched(first,eq_value(nat_card(p),nat_card(boolean.False)));
  first=logic_eq_transitive(first,logic_weaken(old,zero_card));
  Symbol bad=and(nonempty,is_finite(p));
  Theorem fact=finite_product_factor(a,b,second,logic_extract(bad,is_finite(p)),logic_extract(bad,not(empty)));
  Theorem no=logic_weaken(bad,infinite);
  Theorem absent=refute_last(fact,no);
  Theorem last=nat_card_infinite(p,absent);
  Symbol cases=term(boolean.Or,empty,not(empty));
  return logic_or_cases(logic_from_truth(guard,boolean_tautology(cases,1,&empty)),first,last);
}
static Theorem nat_cardinality_product(void) {
  Symbol mul=require_integer_mul(state),card=require_cardinality(state),tn=require_to_nat(state);
  Symbol ops[]={mul,card,sets.CartProd};FolFold folds[3];
  for(size_t i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol a=X,b=Y,p=product(a,b),fa=is_finite(a),fb=is_finite(b),guard=boolean.True;
  Symbol in_a=and(guard,fa),both=and(in_a,fb),out_b=and(in_a,not(fb)),out_a=and(guard,not(fa));
  Symbol result=eq_value(nat_card(p),term(mul,nat_card(a),nat_card(b)));
  Symbol premise=and(fa,fb),claim=and(is_finite(p),eq_value(cardinality(p),term(mul,cardinality(a),cardinality(b))));
  Theorem law=cardinal_fact("finite-product",a,b,term(boolean.Impl,premise,claim));
  Theorem finite=bool_implication_transitive(bool_implications_conjoin(logic_extract(both,fa),logic_extract(both,fb)),proof_as_application(law,boolean.Impl,premise,claim));
  Theorem first=logic_eq_transitive(nat_card_finite(p,logic_and_left(finite)),logic_and_right(finite));
  Theorem ca=nat_card_finite(a,logic_extract(both,fa)),cb=nat_card_finite(b,logic_extract(both,fb));
  Theorem change=fol_object_congruence(logic_eq_symmetry(ca),term(mul,context.Bvar0,ctx_lift(cardinality(b))));
  first=logic_eq_transitive(first,change);
  change=fol_object_congruence(logic_eq_symmetry(cb),term(mul,ctx_lift(nat_card(a)),context.Bvar0));
  first=logic_eq_transitive(first,change);
  Theorem empty_card=logic_from_truth(guard,cardinal_fact("cardinality-empty",boolean.False,boolean.False,eq_value(cardinality(boolean.False),boolean.False)));
  Theorem zero=fol_object_congruence(empty_card,unary(tn,context.Bvar0));
  Theorem nat_zero=logic_from_truth(guard,set_fact("nat-zero",X,Y,unary(require_natural(state),boolean.False)));
  Theorem id=apply(logic_from_truth(guard,arithmetic_fact("to-nat-identity",boolean.False,boolean.False,term(boolean.Impl,unary(require_natural(state),boolean.False),eq_value(unary(tn,boolean.False),boolean.False)))),nat_zero);
  zero=logic_eq_transitive(zero,id);
  Theorem no_b=logic_extract(out_b,not(fb)),no_a=logic_extract(out_a,not(fa));
  Theorem second=infinite_product_zero(a,b,true,no_b,logic_weaken(out_b,zero));
  cb=nat_card_infinite(b,no_b);
  change=fol_object_congruence(cb,term(mul,ctx_lift(nat_card(a)),context.Bvar0));
  change=logic_eq_transitive(change,logic_from_truth(out_b,arithmetic_fact("int-mul-zero",nat_card(a),nat_card(a),eq_value(term(mul,nat_card(a),boolean.False),boolean.False))));
  second=logic_eq_transitive(second,logic_eq_symmetry(change));
  Symbol cases=term(boolean.Or,fb,not(fb));
  Theorem finite_a=logic_or_cases(logic_from_truth(in_a,boolean_tautology(cases,1,&fb)),first,second);
  Theorem third=infinite_product_zero(a,b,false,no_a,logic_weaken(out_a,zero));
  ca=nat_card_infinite(a,no_a);
  change=fol_object_congruence(ca,term(mul,context.Bvar0,ctx_lift(nat_card(b))));
  change=logic_eq_transitive(change,logic_from_truth(out_a,arithmetic_fact("int-mul-zero-left",nat_card(b),nat_card(b),eq_value(term(mul,boolean.False,nat_card(b)),boolean.False))));
  third=logic_eq_transitive(third,logic_eq_symmetry(change));
  cases=term(boolean.Or,fa,not(fa));
  Theorem answer=logic_close(matched(logic_or_cases(logic_from_truth(guard,boolean_tautology(cases,1,&fa)),finite_a,third),result));
  for(size_t i=3;i--;)fol_fold_end(folds+i);
  return answer;
}

static Theorem finite_characterization(void) {
  Symbol a=X,c=cardinality(a),nat=require_natural(state),finite=unary(nat,c);
  Symbol exists=quant_exists_and(unary(nat,context.Bvar0),equipotent(ctx_lift(a),context.Bvar0));
  Theorem valid=logic_from_truth(finite,cardinal_fact("cardinality-valid",a,a,and(cardinal(c),equipotent(a,c))));
  Theorem forward=fol_exists_intro(exists,c,bool_implications_conjoin(logic_assume(finite),logic_and_right(valid)));
  Symbol n=fol_witness(exists,true);Theorem witness=fol_exists_eliminate(logic_assume(exists));
  witness=matched(witness,and(unary(nat,n),equipotent(a,n)));
  Theorem number=logic_and_left(witness),equivalent=logic_and_right(witness);
  Symbol fixed=eq_value(cardinality(n),n);
  Theorem law=cardinal_fact("cardinality-fixed",n,n,term(boolean.Impl,cardinal(n),fixed));
  Theorem equality=bool_implication_transitive(natural_is_cardinal(n,number),proof_as_application(law,boolean.Impl,cardinal(n),fixed));
  Symbol same=eq_value(c,cardinality(n));
  law=cardinal_fact("cardinality-invariant",a,n,term(boolean.Impl,equipotent(a,n),same));
  equality=logic_eq_transitive(bool_implication_transitive(equivalent,proof_as_application(law,boolean.Impl,equipotent(a,n),same)),equality);
  Theorem change=fol_object_congruence(logic_eq_symmetry(equality),unary(nat,context.Bvar0));
  change=matched(change,eq_value(unary(nat,n),finite));
  Theorem backward=logic_eq_rewrite(number,change);
  return eq_introduce(bool_implies_antisymm(forward,backward));
}
PROFILE_STATIC_PROOF(cardinality_singleton, (void), ()) {
  Symbol one=boolean.True,zero=boolean.False,s=set_singleton(X),z=set_singleton(zero),g=set_singleton(term(boolean.Pair,X,zero));
  Theorem parts=logic_from_truth(boolean.True,fun_singleton_properties(X,zero));
  Theorem equivalent=equipotent_intro(s,z,g,parts);
  Theorem change=proof_congruence(require_equipotent(state),proof_refl(s),proof_symm(one_singleton()));
  change=proof_trans(fol_equal(equipotent(s,z),get_thm(change)->out),change);
  change=proof_trans(change,fol_equal(get_thm(change)->f,equipotent(s,one)));
  equivalent=logic_rewrite(equivalent,change);
  Symbol cards=eq_value(cardinality(s),cardinality(one));
  Theorem law=cardinal_fact("cardinality-invariant",s,one,term(boolean.Impl,equipotent(s,one),cards));
  Theorem same=bool_implication_transitive(equivalent,proof_as_application(law,boolean.Impl,equipotent(s,one),cards));
  Symbol target=eq_value(cardinality(one),one);
  law=cardinal_fact("cardinality-fixed",one,one,term(boolean.Impl,cardinal(one),target));
  Theorem fixed=bool_implication_transitive(natural_is_cardinal(one,natural_one()),proof_as_application(law,boolean.Impl,cardinal(one),target));
  return logic_close(logic_eq_transitive(same,fixed));
}
static Theorem finite_upair(void) {
  Symbol a=set_singleton(X),b=set_singleton(Y),g=boolean.True;
  Theorem fa=logic_from_truth(g,cardinal_fact("finite-singleton",X,X,is_finite(a)));
  Theorem fb=logic_from_truth(g,cardinal_fact("finite-singleton",Y,Y,is_finite(b)));
  Symbol premise=and(is_finite(a),is_finite(b));
  Theorem law=cardinal_fact("finite-union",a,b,term(boolean.Impl,premise,is_finite(set_union2(a,b))));
  Theorem result=logic_apply(logic_from_truth(g,law),bool_implications_conjoin(fa,fb));
  Theorem change=proof_diagonal_congruence(require_natural(state),proof_diagonal_congruence(require_cardinality(state),set_union_singletons(X,Y)));
  return logic_close(logic_rewrite(result,change));
}
static Theorem finite_singleton(void) {
  Symbol one=boolean.True,n=require_natural(state);
  Theorem natural=natural_one();
  Symbol c=cardinality(set_singleton(X));
  Theorem equal=cardinal_fact("cardinality-singleton",X,X,eq_value(c,one));
  equal=eq_eliminate(proof_as_application(equal,equality_axioms.Eq,c,one));
  return logic_close(logic_rewrite_reverse(natural,proof_diagonal_congruence(n,equal)));
}

static Theorem bijection_cardinality_derive(const Symbol *v) {
  /* The witness interface uses the raw function predicates. A caller may
   * have folded their named aliases, including inside equipotent's binder. */
  Symbol ops[]={require_equipotent(state),require_injective_function(state),require_function_domain(state),require_function_image(state)};
  FolFold raw[4];for(unsigned i=0;i<4;++i)fol_unfold_begin(&raw[i],ops[i]);
  Symbol a=v[0],b=v[1],g=v[2],guard=and(fun_injective(g),and(eq_value(fun_domain(g),a),eq_value(fun_image(g),b)));
  Theorem equivalent=equipotent_intro(a,b,g,logic_assume(guard));
  Symbol target=eq_value(cardinality(a),cardinality(b));
  Theorem law=cardinal_fact("cardinality-invariant",a,b,term(boolean.Impl,equipotent(a,b),target));
  Theorem result=bool_implication_transitive(equivalent,proof_as_application(law,boolean.Impl,equipotent(a,b),target));
  for(unsigned i=4;i-->0;)fol_fold_end(&raw[i]);
  return result;
}

Theorem cardinal_bijection_cardinality(DefinitionState *s,Symbol a,Symbol b,Symbol graph) {
  DefinitionState *previous=state;state=s;
  require_cardinal_theorem(s,cardinal_challenge("cardinality-invariant"));
  static const ProofRecipe r={.name="bijection gives equal cardinalities.v1",.arity=3,.derive_many=bijection_cardinality_derive};
  Symbol args[]={a,b,graph};Theorem result=proof_recipe_apply_many(&r,args);state=previous;return result;
}
static Theorem injective_image_cardinality_derive(const Symbol *v){
  Symbol h=v[0],a=v[1],domain=fun_domain(h),body=fun_apply(ctx_lift(h),context.Bvar0);
  Symbol graph=fun_graph(state,a,body),image=set_image(a,body);
  Symbol guard=and(fun_injective(h),set_subset(a,domain));
  Symbol every=fun_graph_injectivity_predicate(a,body),w=fol_witness(every,false);
  Symbol x=unary(boolean.P0,w),y=unary(boolean.P1,w);
  Symbol members=and(set_in(x,a),set_in(y,a)),equal=eq_value(fun_apply(h,x),fun_apply(h,y));
  Symbol local=and(and(guard,members),equal);
  Symbol points[]={x,y};
  Theorem element[2];
  for(unsigned i=0;i<2;++i){
    Symbol p=points[i];
    Theorem law=logic_from_truth(local,proof_equation(set_subset_eliminate(p,a,domain)));
    law=apply(law,logic_extract(local,set_subset(a,domain)));
    element[i]=apply(law,logic_extract(local,set_in(p,a)));
  }
  Theorem input=bool_implications_conjoin(logic_extract(local,fun_injective(h)),
    bool_implications_conjoin(bool_implications_conjoin(element[0],element[1]),logic_and_right(logic_assume(local))));
  Theorem cancel=fun_injective_values(h,x,y);
  cancel=bool_implication_transitive(matched(input,get_thm(cancel)->x),cancel);
  Theorem all=fol_all_intro(every,logic_curry(logic_curry(cancel)));
  Theorem injective=fun_graph_injective(state,a,body);
  injective=bool_implication_transitive(matched(all,get_thm(injective)->x),injective);
  Theorem graphDomain=logic_from_truth(guard,proof_equation(fun_graph_domain(state,a,body)));
  Theorem graphRange=logic_from_truth(guard,proof_equation(fun_graph_range(state,a,body)));
  Theorem bijection=bool_implications_conjoin(injective,bool_implications_conjoin(graphDomain,graphRange));
  Theorem same=cardinal_bijection_cardinality(state,a,image,graph);
  same=bool_implication_transitive(matched(bijection,get_thm(same)->x),same);
  return logic_eq_symmetry(same);
}
Theorem cardinal_injective_image(DefinitionState *s,Symbol h,Symbol a){
  DefinitionState *previous=state;state=s;
  require_cardinal_theorem(s,cardinal_challenge("cardinality-invariant"));
  static const ProofRecipe r={.library=true,.name="injective image cardinality.v1",.arity=2,
    .derive_many=injective_image_cardinality_derive};
  Symbol args[]={h,a};
  Theorem result=proof_recipe_apply_many(&r,args);
  state=previous;
  return result;
}
static Theorem natural_cardinality_value_derive(const Symbol *v) {
  /* Object congruence must preserve the public card application even when
   * a caller first requests this recipe inside unrelated fold scopes. */
  Symbol card=require_cardinality(state);proof_recipes_add_constructor(card);
  FolFold fold;fol_fold_begin(&fold,card);
  Symbol a=v[0],guard=unary(require_natural(state),a),n=unary(require_to_nat(state),a);
  Theorem same=apply(logic_from_truth(guard,arithmetic_fact("to-nat-identity",a,a,term(boolean.Impl,guard,eq_value(n,a)))),logic_assume(guard));
  Theorem value=logic_from_truth(guard,cardinal_fact("natural-cardinality",a,a,eq_value(cardinality(n),n)));
  Theorem change=fol_object_congruence(same,eq_value(cardinality(context.Bvar0),context.Bvar0));
  Theorem result=logic_eq_rewrite(value,change);
  fol_fold_end(&fold);return result;
}
Theorem cardinal_natural_value(DefinitionState *s,Symbol a) {
  DefinitionState *previous=state;state=s;
  require_cardinal_theorem(s,cardinal_challenge("natural-cardinality"));
  require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
  static const ProofRecipe r={.library=true,.name="natural number cardinality identity.v2",.arity=1,.derive_many=natural_cardinality_value_derive};
  Symbol args[]={a};Theorem result=proof_recipe_apply_many(&r,args);
  Symbol target=eq_value(cardinality(a),a);
  if(get_thm(result)->y!=target){FolFold raw;fol_unfold_begin(&raw,require_cardinality(state));result=matched(result,target);fol_fold_end(&raw);}
  state=previous;return result;
}

static Theorem cardinal_small_members(const Symbol*v,bool bounded){
 Symbol a=v[0],x=v[1],y=v[2],one=boolean.True,condition=bounded?set_subset(cardinality(a),one):eq_value(cardinality(a),one),guard=and(condition,and(set_in(x,a),set_in(y,a)));
 Theorem valid=logic_from_truth(guard,cardinal_fact("cardinality-valid",a,a,and(cardinal(cardinality(a)),equipotent(a,cardinality(a)))));
 Bijection f=bijection_witness(a,cardinality(a),logic_and_right(valid));
 Theorem sizes=logic_and_right(f.parts);
 if(!bounded){
  Theorem image=logic_eq_transitive(logic_and_right(sizes),logic_and_left(logic_assume(guard)));
  f.b=one;f.parts=bool_implications_conjoin(logic_and_left(f.parts),bool_implications_conjoin(logic_and_left(sizes),image));
 }
 Theorem members[2],values[2];Symbol points[]={x,y};
 for(unsigned i=0;i<2;++i){
  members[i]=logic_extract(guard,set_in(points[i],a));values[i]=logic_and_right(bijection_at(f,points[i],members[i]));
  if(bounded){
   Theorem inclusion=bool_implication_transitive(logic_and_left(logic_assume(guard)),set_subset_eliminate(fun_apply(f.g,points[i]),cardinality(a),one));
   values[i]=apply(inclusion,values[i]);
  }
  values[i]=logic_rewrite(values[i],proof_congruence(sets.In,proof_refl(fun_apply(f.g,points[i])),set_truth()));
  values[i]=logic_rewrite(values[i],set_singleton_membership(fun_apply(f.g,points[i]),boolean.False));
  members[i]=logic_eq_rewrite(members[i],logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_left(logic_and_right(f.parts))),points[i],true));
 }
 Theorem equal=logic_eq_transitive(values[0],logic_eq_symmetry(values[1]));
 Theorem law=fun_injective_values(f.g,x,y),premise=bool_implications_conjoin(logic_and_left(f.parts),bool_implications_conjoin(bool_implications_conjoin(members[0],members[1]),equal));
 return bool_implication_transitive(matched(premise,get_thm(law)->x),law);
}
static Theorem cardinal_one_members_derive(const Symbol*v){return cardinal_small_members(v,false);}
static Theorem cardinal_subsingleton_members_derive(const Symbol*v){return cardinal_small_members(v,true);}
Theorem cardinal_one_members(DefinitionState*s,Symbol a,Symbol x,Symbol y){
 DefinitionState*previous=state;state=s;require_cardinal_theorem(s,cardinal_challenge("cardinality-valid"));
 static const ProofRecipe r={.library=true,.name="cardinality one has equal members.v1",.arity=3,.derive_many=cardinal_one_members_derive};
 Symbol args[]={a,x,y};Theorem result=proof_recipe_apply_many(&r,args);state=previous;return result;
}
Theorem cardinal_subsingleton_members(DefinitionState*s,Symbol a,Symbol x,Symbol y){
 DefinitionState*previous=state;state=s;require_cardinal_theorem(s,cardinal_challenge("cardinality-valid"));
 static const ProofRecipe r={.library=true,.name="cardinality bounded by one has equal members.v1",.arity=3,.derive_many=cardinal_subsingleton_members_derive};
 Symbol args[]={a,x,y};Theorem result=proof_recipe_apply_many(&r,args);state=previous;return result;
}
static Theorem cardinal_zero_empty_derive(const Symbol*v){
 Symbol a=v[0],guard=eq_value(cardinality(a),boolean.False);Theorem valid=logic_from_truth(guard,cardinal_fact("cardinality-valid",a,a,and(cardinal(cardinality(a)),equipotent(a,cardinality(a)))));
 Bijection f=bijection_witness(a,cardinality(a),logic_and_right(valid));
 Theorem sizes=logic_and_right(f.parts),image=logic_eq_transitive(logic_and_right(sizes),logic_assume(guard));
 Theorem parts=bool_implications_conjoin(logic_and_left(f.parts),bool_implications_conjoin(logic_and_left(sizes),image));
 return equipotent_empty(a,equipotent_intro(a,boolean.False,f.g,parts));
}
Theorem cardinal_zero_empty(DefinitionState*s,Symbol a){
 DefinitionState*previous=state;state=s;require_cardinal_theorem(s,cardinal_challenge("cardinality-valid"));
 static const ProofRecipe r={.library=true,.name="cardinality zero is empty.v1",.arity=1,.derive_many=cardinal_zero_empty_derive};
 Symbol args[]={a};Theorem result=proof_recipe_apply_many(&r,args);state=previous;return result;
}

typedef Theorem (*Derivation)(void);
#include "parity.inc"
#include "finite-order.inc"
#include "finite-functions.inc"
#include "finite-count.inc"
#include "finite-overlap.inc"
#include "finite-fibers.inc"
#include "uniform-union.inc"
#include "finite-enumeration.inc"
#include "finite-sums.inc"

static Derivation derivation(const char *name) {
  if(!strcmp(name,"integer-finite-set-sum-enumeration"))return finite_set_sum_enumeration;
  if(!strcmp(name,"integer-finite-set-sum-permutation"))return finite_set_sum_permutation;
  if(!strcmp(name,"integer-finite-set-sum-restrict"))return finite_set_sum_restrict;
  if(!strcmp(name,"integer-finite-set-sum-partition"))return finite_set_sum_partition;
  if(!strcmp(name,"integer-finite-set-sum-congruence"))return finite_set_sum_congruence;
  if(!strcmp(name,"integer-finite-set-sum-monotone"))return finite_set_sum_monotone;
  if(!strcmp(name,"integer-finite-set-sum-add"))return finite_set_sum_add;
  if(!strcmp(name,"integer-finite-set-sum-scale"))return finite_set_sum_scale;
  if(!strcmp(name,"integer-finite-set-sum-constant"))return finite_set_sum_constant;
  if(!strcmp(name,"integer-finite-set-sum-transfers"))return finite_set_sum_transfers;
  if(!strcmp(name,"natural-fiber-cardinality"))return natural_fiber_cardinality;
  if(!strcmp(name,"finite-uniform-union"))return finite_uniform_union;
  if(!strcmp(name,"finite-ordinal-cardinality"))return finite_ordinal_cardinality;
  if(!strcmp(name,"finite-choice-length"))return finite_choice_length;
  if(!strcmp(name,"finite-choice-enumeration"))return finite_choice_enumeration;
  if(!strcmp(name,"natural-filter-count"))return natural_filter_count;
  if(!strcmp(name,"natural-filter-valid"))return natural_filter_valid;
  if(!strcmp(name,"natural-filter-restrict"))return natural_filter_restrict;
  if(!strcmp(name,"natural-filter-shift"))return natural_filter_shift;
  if(!strcmp(name,"natural-filter-successor"))return natural_filter_successor;
  if(!strcmp(name,"finite-injective-endomorphism"))return finite_injective_endomorphism;
  if(!strcmp(name,"injective-filter-cardinality"))return injective_filter_cardinality;
  if(!strcmp(name,"function-domain-equipotent"))return function_domain_equipotent;
  if(!strcmp(name,"function-cardinality"))return function_cardinality;
  if(!strcmp(name,"finite-function"))return finite_function;
  if(!strcmp(name,"finite-function-image"))return finite_function_image;
  if(!strcmp(name,"finite-image-cardinality"))return finite_image_cardinality;
  if(!strcmp(name,"finite-equal-image-cancel"))return finite_equal_image_cancel;
  if(!strcmp(name,"finite-function-image-cardinality"))return finite_function_image_cardinality;
  if(!strcmp(name,"ordinal-no-containing-set"))return no_ordinal_container;
  if(!strcmp(name,"choice-enumeration-recursion"))return enumeration_recursion;
  if(!strcmp(name,"choice-enumeration-graph"))return enumeration_graph;
  if(!strcmp(name,"choice-enumeration-fresh"))return enumeration_fresh;
  if(!strcmp(name,"choice-enumeration-exhaustion"))return enumeration_exhaustion;
  if(!strcmp(name,"choice-length-valid"))return length_valid;
  if(!strcmp(name,"choice-enumeration-injective"))return enumeration_injective;
  if(!strcmp(name,"choice-enumeration-bijection"))return enumeration_bijection;
  if(!strcmp(name,"ordinal-representative"))return ordinal_representative;
  if(!strcmp(name,"cardinality-least"))return cardinality_least;
  if(!strcmp(name,"cardinality-fixed"))return cardinality_fixed;
  if(!strcmp(name,"cardinality-valid"))return cardinality_valid;
  if(!strcmp(name,"cardinality-invariant"))return cardinality_invariant;
  if(!strcmp(name,"cardinality-idempotent"))return cardinality_idempotent;
  if(!strcmp(name,"equipotence-reflexive"))return equipotence_reflexive;
  if(!strcmp(name,"equipotence-symmetric"))return equipotence_symmetric;
  if(!strcmp(name,"equipotence-transitive"))return equipotence_transitive;
  if(!strcmp(name,"cardinality-characterization"))return cardinality_characterization;
  if(!strcmp(name,"cardinality-empty"))return cardinality_empty;
  if(!strcmp(name,"finite-invariant"))return finite_invariant;
  if(!strcmp(name,"nat-cardinality-invariant"))return nat_cardinality_invariant;
  if(!strcmp(name,"finite-empty"))return finite_empty;
  if(!strcmp(name,"finite-powerset"))return finite_powerset;
  if(!strcmp(name,"finite-cardinality"))return finite_cardinality;
  if(!strcmp(name,"nat-cardinality-natural"))return nat_cardinality_natural;
  if(!strcmp(name,"cardinality-singleton"))return cardinality_singleton;
  if(!strcmp(name,"finite-upair"))return finite_upair;
  if(!strcmp(name,"finite-singleton"))return finite_singleton;
  if(!strcmp(name,"natural-cardinal"))return natural_cardinal;
  if(!strcmp(name,"natural-cardinality"))return natural_cardinality;
  if(!strcmp(name,"finite-characterization"))return finite_characterization;
  if(!strcmp(name,"finite-union-closure"))return finite_union_closure;
  if(!strcmp(name,"finite-induction"))return finite_induction;
  if(!strcmp(name,"cycle-changes-membership"))return cycle_changes_membership;
  if(!strcmp(name,"cycle-changes-parity"))return cycle_changes_parity;
  if(!strcmp(name,"sequence-changes-closed"))return sequence_changes_closed;
  if(!strcmp(name,"sequence-changes-parity"))return sequence_changes_parity;
  if(!strcmp(name,"sequence-changes-zero"))return sequence_changes_zero;
  if(!strcmp(name,"sequence-changes-bounds"))return sequence_changes_bounds;
  if(!strcmp(name,"sequence-changes-step"))return sequence_changes_step;
  if(!strcmp(name,"sequence-changes-membership"))return sequence_changes_membership;
  if(!strcmp(name,"set-parity-empty"))return set_parity_empty;
  if(!strcmp(name,"set-parity-singleton"))return set_parity_singleton;
  if(!strcmp(name,"set-parity-distinct-pair"))return set_parity_distinct_pair;
  if(!strcmp(name,"set-parity-rounded"))return set_parity_rounded;
  if(!strcmp(name,"set-parity-invariant"))return set_parity_invariant;
  if(!strcmp(name,"finite-involution-even"))return finite_involution_even;
  if(!strcmp(name,"finite-parity-disjoint-union"))return finite_parity_disjoint_union;
  if(!strcmp(name,"symmetric-difference-membership"))return symmetric_difference_membership;
  if(!strcmp(name,"finite-parity-symmetric-difference"))return finite_parity_symmetric_difference;
  if(!strcmp(name,"finite-parity-equality"))return finite_parity_equality;
  if(!strcmp(name,"finite-parity-conditional-insert"))return finite_parity_conditional_insert;
  if(!strcmp(name,"finite-parity-insert"))return finite_parity_insert;
  if(!strcmp(name,"finite-difference-decrease"))return finite_difference_decrease;
  if(!strcmp(name,"finite-proper-subset-cardinality"))return finite_proper_subset_cardinality;
  if(!strcmp(name,"finite-remove-cardinality"))return finite_remove_cardinality;
  if(!strcmp(name,"finite-insert"))return finite_insert;
  if(!strcmp(name,"finite-union"))return finite_union;
  if(!strcmp(name,"finite-disjoint-union"))return finite_disjoint_union;
  if(!strcmp(name,"finite-union-intersection-count"))return finite_union_intersection_count;
  if(!strcmp(name,"finite-product"))return finite_product;
  if(!strcmp(name,"nat-cardinality-product"))return nat_cardinality_product;
  if(!strcmp(name,"finite-image"))return finite_image;
  if(!strcmp(name,"finite-image-section"))return finite_image_section;
  if(!strcmp(name,"finite-subset"))return finite_subset;
  if(!strcmp(name,"finite-subset-cardinality"))return finite_subset_cardinality;
  if(!strcmp(name,"finite-subset-split"))return finite_subset_split;
  if(!strcmp(name,"equipotence-product-row"))return product_row_equivalence;
  if(!strcmp(name,"equipotence-insert"))return equipotence_insert;
  if(!strcmp(name,"equipotence-successor-split"))return equipotence_successor_split;
  return NULL;
}
bool cardinal_proof_available(const DefinitionChallenge *c) { return c && derivation(c->name); }
typedef struct { DefinitionState *state;const DefinitionChallenge *challenge;Symbol symbol; } Request;
static Theorem build(void *data) {
  Request *r=data;DefinitionState *previous=state;state=r->state;
  finite_enumeration_dependencies(r->challenge->name);
  finite_set_sum_dependencies(r->challenge->name);
  static bool prepared;if(!prepared){axioms_prove_metadata();prepared=true;}
  finite_function_dependencies(r->challenge->name);
  if(!strcmp(r->challenge->name,"finite-injective-endomorphism")) {
    require_cardinal_theorem(state,cardinal_challenge("finite-proper-subset-cardinality"));
    require_cardinal_theorem(state,cardinal_challenge("cardinality-invariant"));
    require_set_theory_theorem(state,set_theory_challenge("membership-irreflexive"));
  }
  if(!strcmp(r->challenge->name,"injective-filter-cardinality"))
    require_cardinal_theorem(state,cardinal_challenge("cardinality-invariant"));
  if(!strcmp(r->challenge->name,"natural-fiber-cardinality")) {
    const char *deps[]={"finite-empty","cardinality-empty","equipotence-product-row","cardinality-invariant","natural-cardinality","finite-disjoint-union"};
    for(unsigned i=0;i<6;++i)require_cardinal_theorem(state,cardinal_challenge(deps[i]));
    const char *sets[]={"nat-recursion-zero","nat-recursion-successor","nat-weak-induction","membership-irreflexive"};
    for(unsigned i=0;i<4;++i)require_set_theory_theorem(state,set_theory_challenge(sets[i]));
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-closed"));
  }
  if(!strcmp(r->challenge->name,"natural-filter-count")||!strcmp(r->challenge->name,"natural-filter-valid")) {
    const char *deps[]={"finite-empty","cardinality-empty","finite-insert"};
    for(unsigned i=0;i<3;++i)require_cardinal_theorem(state,cardinal_challenge(deps[i]));
    const char *sets[]={"nat-recursion-zero","nat-recursion-successor","nat-weak-induction","membership-irreflexive"};
    for(unsigned i=0;i<4;++i)require_set_theory_theorem(state,set_theory_challenge(sets[i]));
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-identity"));
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-closed"));
  }
  if(!strcmp(r->challenge->name,"natural-filter-shift")||!strcmp(r->challenge->name,"natural-filter-successor"))
    require_cardinal_theorem(state,cardinal_challenge("natural-filter-count"));
  if(!strcmp(r->challenge->name,"natural-filter-restrict")){
    require_cardinal_theorem(state,cardinal_challenge("natural-filter-valid"));
    (void)set_select_restrict(X,Y,Y);
  }
  /* Establish dependencies before retaining the new enumeration boundary.
   * Its recursion equation opens that boundary; consumers keep it folded. */
  if(!strcmp(r->challenge->name,"finite-remove-cardinality")) {
    require_cardinal_theorem(state,cardinal_challenge("finite-subset"));
    require_cardinal_theorem(state,cardinal_challenge("finite-insert"));
  }
  if(!strcmp(r->challenge->name,"choice-enumeration-fresh") || !strcmp(r->challenge->name,"choice-enumeration-exhaustion"))
    require_cardinal_theorem(state,cardinal_challenge("choice-enumeration-recursion"));
  if(!strcmp(r->challenge->name,"choice-enumeration-exhaustion"))
    require_cardinal_theorem(state,cardinal_challenge("choice-enumeration-fresh"));
  if(!strcmp(r->challenge->name,"choice-length-valid"))
    require_cardinal_theorem(state,cardinal_challenge("choice-enumeration-exhaustion"));
  if(!strcmp(r->challenge->name,"choice-enumeration-injective")) {
    require_cardinal_theorem(state,cardinal_challenge("choice-enumeration-fresh"));
  }
  if(!strcmp(r->challenge->name,"choice-enumeration-bijection")) {
    require_cardinal_theorem(state,cardinal_challenge("choice-length-valid"));
    require_cardinal_theorem(state,cardinal_challenge("choice-enumeration-graph"));
  }
  if(!strcmp(r->challenge->name,"ordinal-representative") || !strcmp(r->challenge->name,"cardinality-least") || !strcmp(r->challenge->name,"cardinality-fixed") || !strcmp(r->challenge->name,"cardinality-valid"))
    require_cardinal_theorem(state,cardinal_challenge("choice-enumeration-bijection"));
  if(!strcmp(r->challenge->name,"cardinality-invariant"))
    require_cardinal_theorem(state,cardinal_challenge("cardinality-least"));
  if(!strcmp(r->challenge->name,"cardinality-idempotent")) {
    require_cardinal_theorem(state,cardinal_challenge("cardinality-valid"));
    require_cardinal_theorem(state,cardinal_challenge("cardinality-fixed"));
  }
  if(!strcmp(r->challenge->name,"cardinality-characterization")) {
    require_cardinal_theorem(state,cardinal_challenge("cardinality-valid"));
    require_cardinal_theorem(state,cardinal_challenge("cardinality-invariant"));
  }
  if(!strcmp(r->challenge->name,"cardinality-empty"))
    require_cardinal_theorem(state,cardinal_challenge("cardinality-fixed"));
  if(!strcmp(r->challenge->name,"finite-invariant") || !strcmp(r->challenge->name,"nat-cardinality-invariant"))
    require_cardinal_theorem(state,cardinal_challenge("cardinality-invariant"));
  if(!strcmp(r->challenge->name,"finite-empty"))
    require_cardinal_theorem(state,cardinal_challenge("cardinality-empty"));
  if(!strcmp(r->challenge->name,"nat-cardinality-natural"))
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-closed"));
  if(!strcmp(r->challenge->name,"finite-cardinality"))
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-identity"));
  if(!strcmp(r->challenge->name,"finite-insert")) {
    require_cardinal_theorem(state,cardinal_challenge("natural-cardinal"));
    require_cardinal_theorem(state,cardinal_challenge("cardinality-valid"));
    require_cardinal_theorem(state,cardinal_challenge("cardinality-fixed"));
    require_cardinal_theorem(state,cardinal_challenge("cardinality-invariant"));
    require_cardinal_theorem(state,cardinal_challenge("equipotence-insert"));
  }
  if(!strcmp(r->challenge->name,"finite-union-closure"))
    require_cardinal_theorem(state,cardinal_challenge("finite-induction"));
  if(!strcmp(r->challenge->name,"finite-uniform-union")) {
    const char *const deps[]={"finite-induction","finite-insert","finite-empty","cardinality-empty","finite-disjoint-union"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)
      (void)require_cardinal_theorem(state,cardinal_challenge(deps[i]));
    const char *const arithmetic[]={"int-mul-zero-left","int-mul-succ-left","int-succ-natural"};
    for(unsigned i=0;i<sizeof(arithmetic)/sizeof(*arithmetic);++i)
      (void)require_arithmetic_theorem(state,arithmetic_challenge(arithmetic[i]));
  }
  if(!strcmp(r->challenge->name,"finite-induction")) {
    require_cardinal_theorem(state,cardinal_challenge("finite-characterization"));
    require_cardinal_theorem(state,cardinal_challenge("equipotence-successor-split"));
  }
  if(!strcmp(r->challenge->name,"finite-characterization")) {
    require_cardinal_theorem(state,cardinal_challenge("natural-cardinal"));
    require_cardinal_theorem(state,cardinal_challenge("cardinality-valid"));
    require_cardinal_theorem(state,cardinal_challenge("cardinality-fixed"));
    require_cardinal_theorem(state,cardinal_challenge("cardinality-invariant"));
  }
  if(!strcmp(r->challenge->name,"natural-cardinal"))
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-closed"));
  if(!strcmp(r->challenge->name,"natural-cardinality")) {
    require_cardinal_theorem(state,cardinal_challenge("natural-cardinal"));
    require_cardinal_theorem(state,cardinal_challenge("cardinality-fixed"));
  }
  if(!strcmp(r->challenge->name,"cardinality-singleton")) {
    require_cardinal_theorem(state,cardinal_challenge("natural-cardinal"));
    require_cardinal_theorem(state,cardinal_challenge("cardinality-invariant"));
    require_cardinal_theorem(state,cardinal_challenge("cardinality-fixed"));
  }
  if(!strcmp(r->challenge->name,"finite-singleton"))
    require_cardinal_theorem(state,cardinal_challenge("cardinality-singleton"));
  if(!strcmp(r->challenge->name,"finite-disjoint-union")) {
    const char *deps[]={"finite-induction","finite-insert","finite-empty","cardinality-empty"};
    for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)require_cardinal_theorem(state,cardinal_challenge(deps[i]));
    const char *arithmetic[]={"int-natural","to-int-identity","int-add-zero-right","int-add-succ-right","int-succ-natural"};
    for(size_t i=0;i<sizeof(arithmetic)/sizeof(*arithmetic);++i)require_arithmetic_theorem(state,arithmetic_challenge(arithmetic[i]));
  }
  if(!strcmp(r->challenge->name,"finite-union-intersection-count")){
    const char *deps[]={"finite-subset","finite-disjoint-union","finite-cardinality"};
    for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)require_cardinal_theorem(state,cardinal_challenge(deps[i]));
    (void)integer_equation(state,"int-add-comm",X,Y);
    (void)integer_equation(state,"int-add-assoc",term(boolean.Pair,X,Y),Y);
  }
  if(!strcmp(r->challenge->name,"finite-product")) {
    const char *deps[]={"finite-induction","finite-insert","finite-empty","cardinality-empty","finite-disjoint-union","equipotence-product-row","cardinality-invariant"};
    for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)require_cardinal_theorem(state,cardinal_challenge(deps[i]));
    const char *arithmetic[]={"int-mul-zero-left","int-mul-succ-left","int-succ-natural"};
    for(size_t i=0;i<sizeof(arithmetic)/sizeof(*arithmetic);++i)require_arithmetic_theorem(state,arithmetic_challenge(arithmetic[i]));
  }
  if(!strcmp(r->challenge->name,"finite-upair")) {
    require_cardinal_theorem(state,cardinal_challenge("finite-singleton"));
    require_cardinal_theorem(state,cardinal_challenge("finite-union"));
  }
  if(!strcmp(r->challenge->name,"finite-union")) {
    require_cardinal_theorem(state,cardinal_challenge("finite-subset"));
    require_cardinal_theorem(state,cardinal_challenge("finite-disjoint-union"));
  }
  if(!strcmp(r->challenge->name,"finite-subset")){
    require_cardinal_theorem(state,cardinal_challenge("finite-image"));
    require_cardinal_theorem(state,cardinal_challenge("finite-empty"));
  }
  if(!strcmp(r->challenge->name,"finite-subset-cardinality")||!strcmp(r->challenge->name,"finite-subset-split")){
    require_cardinal_theorem(state,cardinal_challenge("finite-subset"));
    require_cardinal_theorem(state,cardinal_challenge("finite-disjoint-union"));
    require_arithmetic_theorem(state,arithmetic_challenge("natural-add-interval"));
  }
  if(!strcmp(r->challenge->name,"finite-difference-decrease")) {
    require_cardinal_theorem(state,cardinal_challenge("finite-proper-subset-cardinality"));
    require_cardinal_theorem(state,cardinal_challenge("finite-subset"));
  }
  if(!strcmp(r->challenge->name,"finite-proper-subset-cardinality")) {
    const char *deps[]={"finite-remove-cardinality","finite-subset-cardinality"};
    for(unsigned i=0;i<2;++i)require_cardinal_theorem(state,cardinal_challenge(deps[i]));
    require_set_theory_theorem(state,set_theory_challenge("ordinal-subset-order"));
  }
  if(!strcmp(r->challenge->name,"finite-image-section"))
    require_cardinal_theorem(state,cardinal_challenge("finite-image"));
  if(!strcmp(r->challenge->name,"finite-image")) {
    const char *deps[]={"finite-induction","finite-insert","finite-empty"};
    for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)require_cardinal_theorem(state,cardinal_challenge(deps[i]));
  }
  if(!strcmp(r->challenge->name,"finite-powerset")){
    const char*deps[]={"finite-induction","finite-singleton","finite-image","finite-union"};
    for(unsigned i=0;i<4;++i)require_cardinal_theorem(state,cardinal_challenge(deps[i]));
    (void)set_powerset_empty();(void)set_powerset_insert(X,Y);
  }
  if(!strcmp(r->challenge->name,"nat-cardinality-product")) {
    const char *deps[]={"finite-product","finite-image","finite-cardinality","cardinality-empty"};
    for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)require_cardinal_theorem(state,cardinal_challenge(deps[i]));
    const char *arithmetic[]={"to-nat-default","to-nat-identity","int-mul-zero","int-mul-zero-left"};
    for(size_t i=0;i<sizeof(arithmetic)/sizeof(*arithmetic);++i)require_arithmetic_theorem(state,arithmetic_challenge(arithmetic[i]));
  }
  if(!strcmp(r->challenge->name,"cycle-changes-parity")) {
    const char *deps[]={"sequence-changes-parity","sequence-changes-bounds","finite-parity-conditional-insert"};
    for(unsigned k=0;k<3;++k)require_cardinal_theorem(state,cardinal_challenge(deps[k]));
  }
  if(!strcmp(r->challenge->name,"sequence-changes-closed"))
    require_cardinal_theorem(state,cardinal_challenge("sequence-changes-parity"));
  if(!strcmp(r->challenge->name,"sequence-changes-parity")) {
    const char *deps[]={"sequence-changes-zero","sequence-changes-bounds","sequence-changes-step","finite-parity-conditional-insert","set-parity-empty"};
    for(unsigned k=0;k<5;++k)require_cardinal_theorem(state,cardinal_challenge(deps[k]));
    require_set_theory_theorem(state,set_theory_challenge("nat-weak-induction"));
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-identity"));
  }
  if(!strcmp(r->challenge->name,"sequence-changes-bounds")) {
    require_cardinal_theorem(state,cardinal_challenge("natural-cardinality"));
    require_cardinal_theorem(state,cardinal_challenge("finite-subset"));
    require_set_theory_theorem(state,set_theory_challenge("membership-irreflexive"));
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-identity"));
  }
  if(!strcmp(r->challenge->name,"sequence-changes-step")) {
    require_set_theory_theorem(state,set_theory_challenge("nat-successor"));
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-identity"));
  }
  if(!strcmp(r->challenge->name,"set-parity-empty")) {
    require_cardinal_theorem(state,cardinal_challenge("cardinality-empty"));
    require_arithmetic_theorem(state,arithmetic_challenge("nat-parity-zero"));
  }
  if(!strcmp(r->challenge->name,"set-parity-singleton")) {
    const char *deps[]={"set-parity-empty","finite-empty","finite-parity-insert"};for(unsigned k=0;k<3;++k)require_cardinal_theorem(state,cardinal_challenge(deps[k]));
  }
  if(!strcmp(r->challenge->name,"set-parity-distinct-pair")) {
    const char *deps[]={"set-parity-singleton","finite-singleton","finite-parity-insert"};for(unsigned k=0;k<3;++k)require_cardinal_theorem(state,cardinal_challenge(deps[k]));
  }
  if(!strcmp(r->challenge->name,"set-parity-rounded"))
    require_arithmetic_theorem(state,arithmetic_challenge("nat-parity-rounded"));
  if(!strcmp(r->challenge->name,"set-parity-invariant"))
    require_cardinal_theorem(state,cardinal_challenge("cardinality-invariant"));
  if(!strcmp(r->challenge->name,"finite-involution-even")) {
    const char *deps[]={"finite-parity-disjoint-union","set-parity-invariant","finite-subset"};
    for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)require_cardinal_theorem(state,cardinal_challenge(deps[i]));
  }
  if(!strcmp(r->challenge->name,"finite-parity-disjoint-union")) {
    require_cardinal_theorem(state,cardinal_challenge("finite-disjoint-union"));
    require_arithmetic_theorem(state,arithmetic_challenge("nat-parity-add"));
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-identity"));
  }
  if(!strcmp(r->challenge->name,"finite-parity-symmetric-difference")) {
    require_cardinal_theorem(state,cardinal_challenge("finite-parity-disjoint-union"));
    require_cardinal_theorem(state,cardinal_challenge("finite-subset"));
    require_cardinal_theorem(state,cardinal_challenge("finite-union"));
  }
  if(!strcmp(r->challenge->name,"finite-parity-equality")) {
    require_cardinal_theorem(state,cardinal_challenge("finite-parity-symmetric-difference"));
    require_cardinal_theorem(state,cardinal_challenge("set-parity-rounded"));
  }
  if(!strcmp(r->challenge->name,"finite-parity-conditional-insert"))
    require_cardinal_theorem(state,cardinal_challenge("finite-parity-insert"));
  if(!strcmp(r->challenge->name,"finite-parity-insert")) {
    require_cardinal_theorem(state,cardinal_challenge("finite-insert"));
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-identity"));
    require_arithmetic_theorem(state,arithmetic_challenge("nat-parity-step"));
  }
  if(!strcmp(r->challenge->name,"finite-equal-image-cancel")) {
    const char *deps[]={"finite-subset","finite-image-cardinality","finite-proper-subset-cardinality"};
    for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)require_cardinal_theorem(state,cardinal_challenge(deps[i]));
    require_set_theory_theorem(state,set_theory_challenge("membership-irreflexive"));
  }
  bool fold_enumeration=strcmp(r->challenge->name,"choice-enumeration-recursion")!=0;
  /* Each context transport is derived once and cached by the FOL library. */
  Symbol ops[]={require_ordinal(state),require_choice_remainder(state),require_choice_step(state),
    require_choice_enumeration(state),require_choice_enumeration_graph(state),require_choice_length(state),
    require_equipotent(state),require_cardinal(state),require_cardinality(state),
    require_membership_recursion(state),require_membership_minimum(state)};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  for(size_t i=0;i<sizeof(ops)/sizeof(*ops);++i) {
    proof_recipes_add_constructor(ops[i]);
    if(i==0 || i==5 || i==7 || i==8)fol_prove_unary(ops[i]);
    if(i==1 || i==2 || (i==3 && fold_enumeration) || i>=9)fol_fold_binder_begin(folds+i,ops[i],i==9?2:i==10?1:0);
  }
  FolFold natural_fold,to_nat_fold;
  bool use_natural=!strncmp(r->challenge->name,"natural-",8) || !strncmp(r->challenge->name,"finite-",7) || !strncmp(r->challenge->name,"nat-cardinality-",16);
  if(use_natural) {
    Symbol n=require_natural(state);
    fol_prove_unary(n);proof_recipes_add_constructor(n);fol_fold_begin(&natural_fold,n);
    Symbol tn=require_to_nat(state);
    fol_prove_unary(tn);proof_recipes_add_constructor(tn);fol_fold_begin(&to_nat_fold,tn);
  }
  FolFold function_folds[2];
  bool function_interface=!strncmp(r->challenge->name,"function-",9)||!strncmp(r->challenge->name,"finite-function",15)||
    !strcmp(r->challenge->name,"finite-image-cardinality")||!strcmp(r->challenge->name,"finite-equal-image-cancel");
  if(function_interface){fol_fold_begin(function_folds,require_finite(state));fol_fold_begin(function_folds+1,require_cardinality(state));}
  proof_profile_enter(r->challenge->name);
  Theorem proof=proof_equation(derivation(r->challenge->name)());
  Theorem statement=opened(r->symbol,X,Y);
  proof=proof_trans(proof,fol_equal(get_thm(proof)->f,get_thm(statement)->f));
  proof=proof_trans(proof,proof_symm(statement));proof_profile_leave();
  if(function_interface){fol_fold_end(function_folds+1);fol_fold_end(function_folds);}
  if(use_natural) { fol_fold_end(&to_nat_fold);fol_fold_end(&natural_fold); }
  for(size_t i=sizeof(ops)/sizeof(*ops);--i;)if(i==1 || i==2 || (i==3 && fold_enumeration) || i>=9)fol_fold_end(folds+i);
  state=previous;return proof;
}
Theorem require_cardinal_theorem(DefinitionState *s,const DefinitionChallenge *c) {
  theory_require(cardinal_proof_available(c),"cardinality proof not implemented");
  Request r={s,c,definition_require(s,&c->recipe)};
  char key[160];int n=snprintf(key,sizeof(key),"theorem.cardinals.%s%s",c->name,strrchr(c->recipe.key,'.'));
  theory_require(n>0 && (size_t)n<sizeof(key),"cardinal theorem identifier");
  return lemma_require(key,(ThmBody){boolean.True,r.symbol,X,Y},build,&r);
}

Theorem cardinal_truth(DefinitionState *s,const char *name,Symbol a,Symbol b) {
  DefinitionState *previous=state;state=s;Theorem t=cf_truth(name,a,b);state=previous;return t;
}

Theorem cardinal_distinct_pair_size(DefinitionState *s,Symbol x,Symbol y,Theorem distinct){
  Symbol g=get_thm(distinct)->x,b=context.Bvar0,one=set_singleton(x),members=set_union2(one,set_singleton(y));
  Symbol natCard=require_nat_cardinality(s),succ=require_successor(s);
  FolFold successorFold;fol_operators_begin(&successorFold,1,&(FolOperator){succ,0,1});
  Theorem reversed=fol_rewrite(fol_align_conclusion(distinct,not(eq_value(x,y))),
    proof_diagonal_congruence(boolean.Not,eq_symmetric_values(x,y)));
  Theorem off=fol_rewrite_reverse(reversed,proof_diagonal_congruence(boolean.Not,set_singleton_membership(y,x)));
  Theorem finite=logic_from_truth(g,proof_equation(cardinal_truth(s,"finite-singleton",x,Y)));
  Theorem insert=apply(logic_from_truth(g,proof_equation(cardinal_truth(s,"finite-insert",one,y))),bool_implications_conjoin(finite,off));
  Theorem size=apply(logic_from_truth(g,proof_equation(cardinal_truth(s,"finite-cardinality",members,Y))),logic_and_left(insert));
  Theorem singleton=logic_from_truth(g,proof_equation(cardinal_truth(s,"cardinality-singleton",x,Y)));
  Theorem numeral=fol_object_congruence(singleton,unary(succ,b));
  Theorem pair=logic_from_truth(g,proof_equation(eq_introduce(proof_symm(set_union_singletons(x,y)))));
  Theorem start=fol_object_congruence(pair,unary(natCard,b));
  Theorem value=logic_from_truth(g,proof_equation(eq_introduce(arithmetic_successor_one(s))));
  Theorem added=logic_eq_transitive(logic_eq_transitive(start,size),logic_and_right(insert));
  Theorem result=logic_eq_transitive(logic_eq_transitive(added,numeral),value);
  fol_operators_end(&successorFold,1);
  return result;
}
