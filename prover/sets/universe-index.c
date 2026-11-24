#include <string.h>
#include "universe-index.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/ranks.h"
#include "prover/sets/theorems.h"
#include "prover/sets/graphs.h"
#include "prover/sets/algebra.h"
#include "prover/arithmetic/theorems.h"
#include "prover/arithmetic/numerals.h"
#include "prover/core/setup.h"
#include "prover/core/load-axioms.h"
#include "prover/core/lemma-store.h"
#include "prover/core/recipes.h"
#include "prover/core/profile.h"
#include "prover/core/export.h"
#include "prover/logic/fol.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/boolean-prover.h"
#include "definitions/arithmetic.h"
#include "definitions/numerals.h"
#include "definitions/functions.h"
#include "definitions/auxiliary.h"
#include "definitions/pairs.h"
static DefinitionState *state;
static NumeralProver *numbers;
static Symbol and(Symbol a,Symbol b){return term(boolean.And,a,b);}
static Symbol not(Symbol a){return unary(boolean.Not,a);}
static Symbol card(Symbol a){return unary(require_cardinality(state),a);}
static Symbol is_finite(Symbol a){return unary(require_finite(state),a);}
static Theorem opened(Symbol f,Symbol x,Symbol y) {
  ScratchMark mark=theory_scratch_mark();Theorem def=theory_node(f).definition;
  theory_require(def!=0,"universe definition");ThmBody d=*get_thm(def);
  Theorem a=proof_template_substitute(d.x,x,y),b=d.x==d.y?a:proof_template_substitute(d.y,x,y);
  Theorem applied=proof_app(d.f,get_thm(a)->out,get_thm(b)->out),result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(def,a,b,applied,result),"universe definition expansion");
  return theory_scratch_return(mark,proof_equation_symm(result));
}
static Theorem matched(Theorem t,Symbol target) {
  return get_thm(t)->y==target?t:logic_rewrite(t,fol_equal(get_thm(t)->y,target));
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
static Theorem cardinal_fact(const char *name,Symbol a,Symbol b,Symbol target){return formula_fact(cardinal_challenge(name),require_cardinal_theorem,a,b,target);}
static Theorem universe_fact(const char *name,Symbol a,Symbol b,Symbol target){return formula_fact(universe_challenge(name),require_universe_theorem,a,b,target);}
static Symbol digit_value(Symbol a,bool odd){return unary(odd?universes.UBD1:universes.UBD0,a);}
static Theorem double_cardinality(void) {
  Symbol guard=is_finite(X),nat=require_natural(state),mul=require_integer_mul(state),two=sets.Two,ct=card(two),prod=term(sets.CartProd,two,X);
  Theorem natural=logic_from_truth(guard,numeral_prove_natural(numbers,two));
  Theorem id=eq_eliminate(proof_as_application(logic_close(bool_implication_transitive(logic_from_truth(boolean.True,numeral_prove_natural(numbers,two)),cardinal_natural_value(state,two))),equality_axioms.Eq,ct,two));
  Theorem f2=logic_rewrite_reverse(natural,proof_diagonal_congruence(nat,id));
  f2=logic_rewrite_reverse(f2,opened(require_finite(state),two,two));
  Symbol premise=and(is_finite(two),is_finite(X)),claim=and(is_finite(prod),eq_value(card(prod),term(mul,ct,card(X))));
  Theorem law=cardinal_fact("finite-product",two,X,term(boolean.Impl,premise,claim));
  Theorem result=bool_implication_transitive(bool_implications_conjoin(f2,logic_assume(guard)),proof_as_application(law,boolean.Impl,premise,claim));
  Theorem change=proof_congruence(boolean.And,proof_refl(is_finite(prod)),proof_congruence(equality_axioms.Eq,proof_refl(card(prod)),proof_congruence(mul,id,proof_refl(card(X)))));
  return logic_rewrite(result,change);
}
static Theorem marker_fresh(Symbol a) {
  Symbol marker=term(boolean.Pair,sets.Two,boolean.False),prod=term(sets.CartProd,sets.Two,a),guard=set_in(marker,prod);
  Theorem parts=logic_rewrite(logic_assume(guard),set_product_membership(marker,sets.Two,a));
  Theorem member=logic_and_left(logic_and_right(parts));member=matched(member,set_in(sets.Two,sets.Two));
  Theorem absent=logic_from_truth(guard,set_fact("membership-irreflexive",sets.Two,sets.Two,not(set_in(sets.Two,sets.Two))));
  return logic_refute(member,absent);
}
static Theorem odd_cardinality(void) {
  Symbol guard=is_finite(X),even=digit_value(X,false),mul=require_integer_mul(state),product=term(mul,sets.Two,card(X)),succ=require_successor(state);
  Symbol claim=and(is_finite(even),eq_value(card(even),product));
  Theorem law=universe_fact("ubd0-cardinality",X,X,term(boolean.Impl,guard,claim));
  Theorem first=bool_implication_transitive(logic_assume(guard),proof_as_application(law,boolean.Impl,guard,claim));
  Symbol marker=term(boolean.Pair,sets.Two,boolean.False),joined=set_union2(even,set_singleton(marker)),fresh=not(set_in(marker,even));
  Theorem absent=proof_trans(marker_fresh(X),fol_equal(not(set_in(marker,term(sets.CartProd,sets.Two,X))),fresh));
  Symbol premise=and(is_finite(even),fresh),result=and(is_finite(joined),eq_value(card(joined),unary(succ,card(even))));
  law=cardinal_fact("finite-insert",even,marker,term(boolean.Impl,premise,result));
  Theorem inserted=bool_implication_transitive(bool_implications_conjoin(logic_and_left(first),logic_from_truth(guard,absent)),proof_as_application(law,boolean.Impl,premise,result));
  Theorem changed=fol_object_congruence(logic_and_right(first),unary(succ,context.Bvar0));
  changed=matched(changed,eq_value(unary(succ,card(even)),unary(succ,product)));
  Theorem size=logic_eq_transitive(logic_and_right(inserted),changed);
  Theorem natural=logic_rewrite(logic_and_left(first),opened(require_finite(state),even,even));
  Theorem natural_change=fol_predicate_congruence(logic_and_right(first),unary(require_natural(state),context.Bvar0));
  natural_change=matched(natural_change,eq_value(unary(require_natural(state),card(even)),unary(require_natural(state),product)));
  natural=logic_eq_rewrite(natural,natural_change);
  natural=matched(natural,unary(require_natural(state),product));
  size=logic_eq_transitive(size,arithmetic_natural_successor_add(state,natural));
  return bool_implications_conjoin(logic_and_left(inserted),size);
}
/* Export provenance: 1 preparation, 2 set-to-cardinality expansion,
 * 3 structural binary rearrangement, 4 final assembly. */
static Theorem finite_base_cardinality(void) {
  unsigned previous=proof_export_profile_scope(2);
  UniverseDomain d=definition_universe_domain(state);theory_require(d.kind==UNIVERSE_FINITE,"finite base cardinality request");
  Symbol a=boolean.False,n=boolean.False,mul=require_integer_mul(state),add=require_integer_add(state);
  Theorem size=cardinal_fact("cardinality-empty",X,Y,eq_value(card(a),n));
  Theorem fin=cardinal_fact("finite-empty",X,Y,is_finite(a));
  for(size_t i=0;i<d.bit_count;++i) {
    bool odd=d.bits[i];Symbol next=digit_value(a,odd),rhs=term(mul,sets.Two,card(a));if(odd)rhs=term(add,rhs,boolean.True);
    Symbol claim=and(is_finite(next),eq_value(card(next),rhs));
    Theorem law=universe_fact(odd?"ubd1-cardinality":"ubd0-cardinality",a,a,term(boolean.Impl,is_finite(a),claim));
    Theorem result=bool_implication_transitive(logic_from_truth(boolean.True,fin),proof_as_application(law,boolean.Impl,is_finite(a),claim));
    Theorem equal=eq_eliminate(proof_as_application(size,equality_axioms.Eq,card(a),n));
    Theorem arithmetic=proof_congruence(mul,proof_refl(sets.Two),equal);
    if(odd)arithmetic=proof_congruence(add,arithmetic,proof_refl(boolean.True));
    else {
      arithmetic=proof_trans(arithmetic,proof_symm(arithmetic_product_add_zero(state,sets.Two,n)));
    }
    n=get_thm(arithmetic)->f;
    size=logic_close(logic_rewrite(logic_and_right(result),proof_congruence(equality_axioms.Eq,proof_refl(card(next)),arithmetic)));
    fin=logic_close(logic_and_left(result));a=next;
  }
  theory_require(a==d.base,"binary base traversal reaches the loaded base");
  proof_export_profile_scope(3);
  Theorem rearranged=numeral_prove_binary(numbers,d.bits,d.bit_count);
  theory_require(get_thm(rearranged)->out==n,"binary rearrangement starts at the unevaluated expression");
  proof_export_profile_scope(4);
  size=proof_trans(size,proof_congruence(equality_axioms.Eq,proof_refl(card(a)),rearranged));
  n=get_thm(rearranged)->f;
  Symbol count=require_universe_count(state);Theorem numeral=opened(count,X,Y);
  theory_require(get_thm(numeral)->f==n,"binary numeral proof matches decoded universe count");
  size=proof_trans(size,proof_congruence(equality_axioms.Eq,proof_refl(card(a)),proof_symm(numeral)));
  definition_universe_domain_free(&d);
  Theorem result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,fin),logic_from_truth(boolean.True,size)));
  proof_export_profile_scope(previous);return result;
}

static Theorem selected_nonempty(void) {
  Symbol selected=require_selected_universe(state),guard=unary(selected,X);
  Theorem ex=logic_rewrite(logic_assume(guard),opened(selected,X,X));
  Symbol b=fol_witness(get_thm(ex)->y,true),raw=unary(universes.RawUniv,b);
  Theorem parts=fol_exists_eliminate(ex);
  Symbol premise=unary(universes.IsUnivBase,b),conclusion=not(eq_value(raw,boolean.False));
  Theorem law=proof_equation(proof_instantiate(universes.nonempty,b,b));
  law=proof_trans(law,fol_equal(get_thm(law)->f,term(boolean.Impl,premise,conclusion)));
  Theorem nonempty=bool_implication_transitive(matched(logic_and_left(parts),premise),proof_as_application(law,boolean.Impl,premise,conclusion));
  Theorem same=matched(logic_and_right(parts),eq_value(raw,X));
  same=logic_eq_argument(equality_axioms.Eq,same,boolean.False,false);
  same=logic_eq_congruence(boolean.Not,same,same);
  return logic_eq_rewrite(nonempty,same);
}
static Theorem index_recursion(void) {
  Symbol op=require_universe_index(state),step=require_universe_next(state);
  Symbol body=unary(step,unary(boolean.P1,context.Bvar0));
  Symbol challenge=definition_require(state,&set_theory_challenge("membership-recursion")->recipe);
  Theorem t=proof_equation(proof_instantiate(require_set_theory_theorem(state,set_theory_challenge("membership-recursion")),X,body));
  t=proof_trans(t,opened(challenge,X,body));
  ThmBody eq=*get_thm(theory_node(get_thm(t)->f).definition),rhs=*get_thm(theory_node(eq.y).definition);
  theory_require(rhs.f==context.Let,"universe recursion let");
  t=proof_trans(t,proof_congruence(equality_axioms.Eq,proof_refl(eq.x),fol_value(rhs.x,rhs.y)));
  Symbol graphbody=term(boolean.Pair,context.Bvar0,unary(op,context.Bvar0));
  Symbol graph=set_image(X,graphbody);
  Theorem graph_open=proof_congruence(sets.Image,proof_refl(X),proof_congruence(boolean.Pair,proof_refl(context.Bvar0),opened(op,context.Bvar0,context.Bvar0)));
  Theorem expansion=proof_congruence(equality_axioms.Eq,opened(op,X,X),proof_diagonal_congruence(step,graph_open));
  t=proof_trans(proof_trans(t,fol_equal(get_thm(t)->f,get_thm(expansion)->f)),proof_symm(expansion));
  Theorem named=fol_equal(graph,unary(require_universe_index_graph(state),X));
  return proof_trans(t,proof_congruence(equality_axioms.Eq,proof_refl(unary(op,X)),proof_diagonal_congruence(step,named)));
}

static Theorem selection(Symbol c,Symbol a,Symbol b,bool yes) {
  Symbol guard=yes?c:not(c);ConditionalEquation chosen;
  if(yes){
    Theorem t=proof_trans(ite_same_then(c,a,b,a),ite_diagonal(c,a));
    chosen=conditional_selection(c,ite(c,a,b),a,t);
  }else{
    Theorem t=ite_rewrite(proof_refl(guard),proof_symm(ite_swap(c,b,a)),proof_refl(b));
    t=proof_trans(t,ite_same_then(guard,b,a,b));t=proof_trans(t,ite_diagonal(guard,b));
    chosen=conditional_selection(guard,ite(c,a,b),b,t);
  }
  return conditional_predicate_with_round(chosen,logic_proposition(guard));
}
static Theorem next_selected(void) {
  Symbol next=require_universe_next(state),selected=require_selected_universe(state),value=unary(next,X);
  Theorem def=opened(next,X,X);
  ThmBody h=*get_thm(theory_node(get_thm(def)->f).definition),pair=*get_thm(theory_node(h.y).definition);
  Symbol condition=h.x,chosen=pair.x;
  const DefinitionChallenge *spec=universe_challenge("univ-next-specification");
  Theorem target=opened(definition_require(state,&spec->recipe),X,Y);
  Theorem law=universe_fact(spec->name,X,Y,get_thm(target)->f);
  ThmBody implication=*get_thm(theory_node(get_thm(law)->f).definition);
  /* The constructor view of funImage can change while prerequisites load.
   * Match the condition from the opened definition explicitly. */
  Theorem parts=bool_implication_transitive(logic_assume(condition),fol_as_application_bounded(law,boolean.Impl,condition,implication.y,NULL));
  Theorem yes=logic_and_left(parts);
  Symbol a=unary(selected,value),b=eq_value(value,boolean.False),goal=term(boolean.Or,a,b);
  yes=logic_or_intro(yes,b,false);
  Theorem no=selection(condition,chosen,boolean.False,false);
  no=logic_rewrite_reverse(no,proof_congruence(equality_axioms.Eq,def,proof_refl(boolean.False)));
  no=logic_or_intro(no,a,true);
  Theorem cases=logic_from_truth(boolean.True,proof_symm(bool_or_complement(condition)));
  return logic_close(matched(logic_or_cases(cases,logic_weaken(and(boolean.True,condition),yes),logic_weaken(and(boolean.True,not(condition)),no)),goal));
}
static Theorem next_specification(void) {
  Symbol next=require_universe_next(state),selected=require_selected_universe(state),value=unary(next,X),used=unary(require_function_image(state),X);
  Theorem def=opened(next,X,X);ThmBody h=*get_thm(theory_node(get_thm(def)->f).definition),pair=*get_thm(theory_node(h.y).definition);
  Symbol condition=h.x,chosen=pair.x,predicate=get_thm(theory_node(condition).definition)->x;
  const DefinitionChallenge *c=set_theory_challenge("membership-minimum");
  Theorem target=opened(definition_require(state,&c->recipe),predicate,predicate);
  Theorem law=set_fact(c->name,predicate,predicate,get_thm(target)->f);
  ThmBody implies=*get_thm(theory_node(get_thm(law)->f).definition);
  Theorem parts=bool_implication_transitive(logic_assume(condition),proof_as_application(law,boolean.Impl,condition,implies.y));
  Theorem evaluated=proof_trans(ite_round_definition(ctx_let(chosen,predicate)),fol_evaluate(chosen,predicate));
  Theorem satisfied=logic_rewrite(logic_and_left(parts),evaluated);
  satisfied=matched(satisfied,and(unary(selected,chosen),not(set_in(chosen,used))));
  Theorem same=selection(condition,chosen,boolean.False,true);
  same=logic_rewrite_reverse(same,proof_congruence(equality_axioms.Eq,def,proof_refl(chosen)));
  Theorem valid_eq=fol_predicate_congruence(same,unary(selected,context.Bvar0));
  valid_eq=matched(valid_eq,eq_value(unary(selected,value),unary(selected,chosen)));
  Theorem valid=logic_eq_rewrite(logic_and_left(satisfied),logic_eq_symmetry(valid_eq));
  Theorem member_eq=logic_eq_argument(sets.In,same,used,false);
  Theorem fresh=logic_eq_rewrite(logic_and_right(satisfied),logic_eq_symmetry(logic_eq_congruence(boolean.Not,member_eq,member_eq)));
  Symbol all=quant_all_implies(set_in(context.Bvar0,ctx_lift(value)),term(boolean.Impl,unary(selected,context.Bvar0),set_in(context.Bvar0,ctx_lift(used))));
  Symbol b=fol_witness(all,false),local=and(condition,set_in(b,value)),chosen_member=set_in(b,chosen);
  Theorem mb=logic_eq_rewrite(logic_extract(local,set_in(b,value)),logic_eq_argument(sets.In,logic_weaken(local,same),b,true));
  Theorem smaller=fol_all_eliminate(logic_weaken(local,logic_and_right(parts)),b);
  Symbol absent=not(and(unary(selected,b),not(set_in(b,used))));
  smaller=matched(smaller,term(boolean.Impl,chosen_member,absent));
  smaller=logic_apply(smaller,mb);
  Symbol goal=term(boolean.Impl,unary(selected,b),set_in(b,used));
  Symbol atoms[]={unary(selected,b),set_in(b,used)};
  Theorem tautology=boolean_tautology(term(boolean.Impl,absent,goal),2,atoms);
  Theorem conclusion=bool_implication_transitive(smaller,proof_as_application(tautology,boolean.Impl,absent,goal));
  Theorem minimal=fol_all_intro(all,logic_curry(conclusion));
  return bool_implications_conjoin(valid,bool_implications_conjoin(fresh,minimal));
}
static Theorem next_availability(void) {
  Symbol next=require_universe_next(state),value=unary(next,X),selected=unary(require_selected_universe(state),value),empty=eq_value(value,boolean.False);
  Theorem def=opened(next,X,X);ThmBody h=*get_thm(theory_node(get_thm(def)->f).definition),pair=*get_thm(theory_node(h.y).definition);Symbol c=h.x;
  const DefinitionChallenge *spec=universe_challenge("univ-next-specification");
  Theorem raw=opened(definition_require(state,&spec->recipe),X,Y);
  Theorem law=universe_fact(spec->name,X,Y,get_thm(raw)->f);ThmBody impl=*get_thm(theory_node(get_thm(law)->f).definition);
  Theorem parts=bool_implication_transitive(logic_assume(c),proof_as_application(law,boolean.Impl,c,impl.y));
  Theorem nonempty=universe_fact("selected-nonempty",value,value,term(boolean.Impl,selected,not(empty)));
  Theorem forward=bool_implication_transitive(logic_and_left(parts),proof_as_application(nonempty,boolean.Impl,selected,not(empty)));
  Theorem exhausted=selection(c,pair.x,boolean.False,false);
  exhausted=logic_rewrite_reverse(exhausted,proof_congruence(equality_axioms.Eq,def,proof_refl(boolean.False)));
  Theorem contra=bool_implies_contrapositive(not(c),empty);
  Theorem backward=proof_trans(proof_equation(exhausted),contra);
  backward=proof_trans(backward,proof_congruence(boolean.Impl,proof_refl(not(empty)),proof_equation_symm(proof_instantiate(boolean.involution,c,Y))));
  return eq_introduce(bool_implies_antisymm(forward,proof_as_application(backward,boolean.Impl,not(empty),c)));
}

static Theorem index_selected(void) {
  Symbol op=require_universe_index(state),next=require_universe_next(state),graph=unary(require_universe_index_graph(state),X),value=unary(op,X),rhs=unary(next,graph),selected=require_selected_universe(state);
  Symbol goal=term(boolean.Or,unary(selected,rhs),eq_value(rhs,boolean.False));
  Theorem law=universe_fact("univ-next-selected",graph,graph,goal);
  Theorem recursion=universe_fact("univ-recursion",X,X,eq_value(value,rhs));
  Theorem same=eq_eliminate(proof_as_application(recursion,equality_axioms.Eq,value,rhs));
  Theorem change=proof_congruence(boolean.Or,proof_diagonal_congruence(selected,same),proof_congruence(equality_axioms.Eq,same,proof_refl(boolean.False)));
  return proof_trans(law,proof_symm(change));
}

static Symbol linearity(Symbol a,Symbol b){return term(boolean.Or,eq_value(a,b),term(boolean.Or,set_in(a,b),set_in(b,a)));}
static Theorem selected_linearity(void) {
  Symbol selected=require_selected_universe(state),guard=and(unary(selected,X),unary(selected,Y));
  Theorem left=logic_rewrite(logic_extract(guard,unary(selected,X)),opened(selected,X,X));
  Theorem right=logic_rewrite(logic_extract(guard,unary(selected,Y)),opened(selected,Y,Y));
  Symbol a=fol_witness(get_thm(left)->y,true),b=fol_witness(get_thm(right)->y,true);
  Symbol ra=unary(universes.RawUniv,a),rb=unary(universes.RawUniv,b);
  Theorem ea=matched(logic_and_right(fol_exists_eliminate(left)),eq_value(ra,X));
  Theorem eb=matched(logic_and_right(fol_exists_eliminate(right)),eq_value(rb,Y));
  Theorem law=formula_fact(rank_challenge("universe-linearity"),require_rank_theorem,a,b,linearity(ra,rb));
  Theorem equal=logic_eq_congruence(equality_axioms.Eq,ea,eb);
  Theorem member=logic_eq_congruence(sets.In,ea,eb),reverse=logic_eq_congruence(sets.In,eb,ea);
  Theorem change=logic_eq_congruence(boolean.Or,equal,logic_eq_congruence(boolean.Or,member,reverse));
  return logic_eq_rewrite(logic_from_truth(guard,law),change);
}
static Theorem index_nonempty(void) {
  Symbol op=require_universe_index(state),defined=require_universe_index_defined(state),value=unary(op,X),guard=unary(defined,X),selected=unary(require_selected_universe(state),value),goal=not(eq_value(value,boolean.False));
  Theorem premise=logic_and_right(logic_rewrite(logic_assume(guard),opened(defined,X,X)));
  Theorem law=universe_fact("selected-nonempty",value,value,term(boolean.Impl,selected,goal));
  return bool_implication_transitive(premise,proof_as_application(law,boolean.Impl,selected,goal));
}
static Theorem apply(Theorem law,Theorem premise){
  ThmBody h=*get_thm(theory_node(get_thm(law)->y).definition);
  return logic_apply(law,matched(premise,h.x));
}
static Symbol index_value(Symbol a){return unary(require_universe_index(state),a);}
static Symbol index_graph(Symbol a){return unary(require_universe_index_graph(state),a);}
static Symbol index_used(Symbol a){return unary(require_function_image(state),index_graph(a));}
static Theorem index_step_fact(const char *name,Symbol a) {
  Symbol graph=index_graph(a),value=index_value(a),next=require_universe_next(state),rhs=unary(next,graph);
  Theorem recursion=universe_fact("univ-recursion",a,a,eq_value(value,rhs));
  Theorem same=eq_eliminate(proof_as_application(recursion,equality_axioms.Eq,value,rhs));
  Theorem representation=proof_as_application(same,next,graph,graph);
  const DefinitionChallenge *c=universe_challenge(name);
  Theorem shape=opened(definition_require(state,&c->recipe),graph,graph);
  Theorem law=universe_fact(name,graph,graph,get_thm(shape)->f);
  return proof_template_instantiate_facts(law,X,Y,1,&representation);
}
static Theorem index_range(Symbol a) {
  Symbol body=index_value(context.Bvar0);
  Theorem graph=opened(require_universe_index_graph(state),a,a);
  Theorem law=fun_graph_range(state,a,body);
  law=eq_eliminate(proof_as_application(law,equality_axioms.Eq,fun_image(fun_graph(state,a,body)),set_image(a,body)));
  Theorem expansion=proof_diagonal_congruence(require_function_image(state),graph);
  expansion=proof_trans(expansion,fol_equal(get_thm(expansion)->f,get_thm(law)->out));
  return proof_trans(expansion,law);
}
/* Find one base element structurally: stop at the first odd constructor.
 * No cardinal arithmetic or numeral evaluation is needed. */
static Theorem finite_base_member(Symbol base,Symbol *witness) {
  ThmBody d=*get_thm(theory_node(base).definition);
  theory_require(d.f==universes.UBD0 || d.f==universes.UBD1,"nonempty finite universe base constructor");
  Symbol zero=boolean.False;
  Theorem member;
  if(d.f==universes.UBD1) {
    *witness=term(boolean.Pair,sets.Two,zero);
    Symbol first=unary(universes.UBD0,d.x),single=set_singleton(*witness);
    member=logic_from_truth(boolean.True,proof_symm(set_singleton_contains(*witness)));
    member=logic_or_intro(member,set_in(*witness,first),true);
    member=logic_rewrite_reverse(member,set_union2_membership(*witness,first,single));
  } else {
    Symbol v;Theorem previous=finite_base_member(d.x,&v);
    *witness=term(boolean.Pair,zero,v);
    Theorem two=logic_from_truth(boolean.True,proof_equation(eq_reflexive(zero)));
    two=logic_or_intro(two,eq_value(zero,boolean.True),false);
    two=logic_rewrite_reverse(two,set_upair_membership(zero,zero,boolean.True));
    two=matched(two,set_in(zero,sets.Two));
    Theorem shape=logic_from_truth(boolean.True,proof_equation(eq_reflexive(*witness)));
    member=bool_implications_conjoin(shape,bool_implications_conjoin(two,logic_from_truth(boolean.True,previous)));
    Theorem product=set_product_membership(*witness,sets.Two,d.x);
    member=logic_rewrite_reverse(matched(member,get_thm(product)->f),product);
  }
  Theorem expansion=proof_congruence(sets.In,proof_refl(*witness),opened(d.f,d.x,d.x));
  member=logic_rewrite_reverse(matched(member,get_thm(expansion)->f),expansion);
  return logic_close(matched(member,set_in(*witness,base)));
}
static Theorem zero_nonempty(void) {
  UniverseDomain d=definition_universe_domain(state);Symbol b=boolean.False;Theorem base;
  if(d.kind==UNIVERSE_FINITE)base=finite_base_member(d.base,&b);
  else if(d.kind==UNIVERSE_OMEGA){
    base=logic_or_intro(logic_from_truth(boolean.True,proof_equation(eq_reflexive(b))),set_in(b,unary(universes.RawUniv,b)),false);
    base=logic_close(base);
  } else base=proof_refl(boolean.True);
  definition_universe_domain_free(&d);
  Symbol bp=unary(universes.IsUnivBase,b);
  base=proof_equation(base);base=proof_trans(base,fol_equal(get_thm(base)->f,bp));
  Symbol selected=require_selected_universe(state),raw=unary(universes.RawUniv,b),zero=boolean.False,u=index_value(zero);
  Theorem def=opened(selected,raw,raw);
  Theorem parts=bool_implications_conjoin(logic_from_truth(boolean.True,base),logic_from_truth(boolean.True,proof_equation(eq_reflexive(raw))));
  Theorem candidate=fol_exists_intro(get_thm(def)->f,b,parts);
  candidate=logic_rewrite_reverse(candidate,def);
  Theorem used=index_range(zero);
  used=proof_trans(used,set_image_empty(index_value(context.Bvar0)));
  Theorem empty=proof_congruence(sets.In,proof_refl(raw),used);empty=proof_trans(empty,set_empty(raw));
  Theorem absent=proof_diagonal_congruence(boolean.Not,empty);
  absent=proof_trans(boolean_tautology(not(zero),0,NULL),proof_symm(absent));
  Theorem spec=index_step_fact("univ-next-specification",zero);
  ThmBody h=*get_thm(theory_node(get_thm(spec)->f).definition);
  Theorem exists=fol_exists_intro(h.x,raw,bool_implications_conjoin(candidate,logic_from_truth(boolean.True,absent)));
  Theorem facts=apply(logic_from_truth(boolean.True,spec),exists);
  Theorem chosen=matched(logic_and_left(facts),unary(selected,u));
  Symbol goal=not(eq_value(u,zero));
  Theorem nonempty=universe_fact("selected-nonempty",u,u,term(boolean.Impl,unary(selected,u),goal));
  return logic_close(apply(logic_from_truth(boolean.True,nonempty),chosen));
}
static Theorem index_order(void) {
  Symbol defined=require_universe_index_defined(state),selected=require_selected_universe(state),ord=require_ordinal(state);
  Symbol x=X,y=Y,ux=index_value(x),uy=index_value(y),ix=index_used(x),iy=index_used(y),guard=and(unary(defined,y),set_in(x,y));
  Theorem dy=logic_rewrite(logic_extract(guard,unary(defined,y)),opened(defined,y,y));
  Theorem oy=logic_and_left(dy),sy=logic_and_right(dy),xy=logic_extract(guard,set_in(x,y));
  Symbol ordinal_premise=and(unary(ord,y),set_in(x,y));
  Theorem om=set_fact("ordinal-member",y,x,term(boolean.Impl,ordinal_premise,unary(ord,x)));
  Theorem ox=bool_implication_transitive(bool_implications_conjoin(oy,xy),proof_as_application(om,boolean.Impl,ordinal_premise,unary(ord,x)));
  Symbol ords=and(unary(ord,x),unary(ord,y)),alternatives=term(boolean.Or,set_in(x,y),eq_value(x,y));
  Theorem sublaw=set_fact("ordinal-subset-order",x,y,term(boolean.Impl,ords,eq_value(set_subset(x,y),alternatives)));
  Theorem subeq=bool_implication_transitive(bool_implications_conjoin(ox,oy),proof_as_application(sublaw,boolean.Impl,ords,eq_value(set_subset(x,y),alternatives)));
  Theorem sub=logic_eq_rewrite(logic_or_intro(xy,eq_value(x,y),false),logic_eq_symmetry(subeq));
  Theorem available_y=index_step_fact("univ-next-availability",y);
  ThmBody av=*get_thm(theory_node(get_thm(available_y)->f).definition);Symbol cy=av.x;
  Theorem ny=universe_fact("selected-nonempty",uy,uy,term(boolean.Impl,unary(selected,uy),not(eq_value(uy,boolean.False))));
  Theorem nonempty_y=bool_implication_transitive(sy,proof_as_application(ny,boolean.Impl,unary(selected,uy),not(eq_value(uy,boolean.False))));
  Theorem ay=logic_eq_rewrite(nonempty_y,logic_eq_symmetry(logic_from_truth(guard,available_y)));
  Theorem specy=index_step_fact("univ-next-specification",y);ThmBody spy=*get_thm(theory_node(get_thm(specy)->f).definition);
  Theorem facts_y=bool_implication_transitive(ay,proof_as_application(specy,boolean.Impl,cy,spy.y));
  Theorem fresh_y=matched(logic_and_left(logic_and_right(facts_y)),not(set_in(uy,iy)));
  Symbol body=index_value(context.Bvar0),imx=set_image(x,body),imy=set_image(y,body);
  Theorem monotone=proof_as_application(proof_equation(set_image_monotone(x,y,body)),boolean.Impl,set_subset(x,y),set_subset(imx,imy));
  Theorem imagesub=bool_implication_transitive(sub,monotone);
  Theorem rx=index_range(x),ry=index_range(y);
  imagesub=logic_rewrite_reverse(imagesub,proof_congruence(sets.Subset,rx,ry));
  Theorem inclusion=apply(logic_from_truth(guard,proof_equation(set_subset_eliminate(uy,ix,iy))),imagesub);
  Theorem contra=logic_rewrite(inclusion,bool_implies_contrapositive(set_in(uy,ix),set_in(uy,iy)));
  Theorem fresh_x=logic_apply(contra,fresh_y);
  Theorem specx=index_step_fact("univ-next-specification",x);ThmBody spx=*get_thm(theory_node(get_thm(specx)->f).definition);Symbol cx=spx.x;
  Theorem ax=fol_exists_intro(cx,uy,bool_implications_conjoin(sy,fresh_x));
  Theorem facts_x=bool_implication_transitive(ax,proof_as_application(specx,boolean.Impl,cx,spx.y));
  Theorem sx=matched(logic_and_left(facts_x),unary(selected,ux));
  Theorem dx=logic_rewrite_reverse(bool_implications_conjoin(ox,sx),opened(defined,x,x));
  Theorem membership=set_image_membership(ux,y,body);
  Theorem edge=fol_exists_intro(get_thm(membership)->f,x,bool_implications_conjoin(xy,logic_from_truth(guard,proof_equation(eq_reflexive(ux)))));
  edge=logic_rewrite_reverse(edge,membership);
  edge=logic_rewrite_reverse(edge,proof_congruence(sets.In,proof_refl(ux),ry));
  Symbol eq=eq_value(ux,uy),lt=set_in(ux,uy),gt=set_in(uy,ux),rest=term(boolean.Or,lt,gt);
  Theorem comparison=universe_fact("selected-linearity",ux,uy,term(boolean.Impl,and(unary(selected,ux),unary(selected,uy)),linearity(ux,uy)));
  Theorem cases=bool_implication_transitive(bool_implications_conjoin(sx,sy),proof_as_application(comparison,boolean.Impl,and(unary(selected,ux),unary(selected,uy)),linearity(ux,uy)));
  Symbol ge=and(guard,eq),gr=and(guard,rest),gl=and(gr,lt),gg=and(gr,gt);
  Theorem same_member=logic_eq_rewrite(logic_weaken(ge,edge),logic_eq_argument(sets.In,logic_extract(ge,eq),iy,false));
  Theorem equal_case=logic_contradiction(same_member,logic_weaken(ge,fresh_y),lt);
  Theorem smaller=fol_all_eliminate(logic_weaken(gg,logic_and_right(logic_and_right(facts_x))),uy);
  smaller=apply(smaller,logic_extract(gg,gt));smaller=apply(smaller,logic_weaken(gg,sy));
  smaller=matched(smaller,set_in(uy,ix));
  Theorem reverse_case=logic_contradiction(smaller,logic_weaken(gg,fresh_x),lt);
  Theorem rest_case=logic_or_cases(logic_extract(gr,rest),logic_extract(gl,lt),reverse_case);
  Theorem order=logic_or_cases(cases,equal_case,rest_case);
  return bool_implications_conjoin(dx,order);
}

static Theorem index_injective(void) {
  Symbol defined=require_universe_index_defined(state),ord=require_ordinal(state),ux=index_value(X),uy=index_value(Y);
  Symbol valid=and(unary(defined,X),unary(defined,Y)),key=eq_value(ux,uy),guard=and(valid,key),goal=eq_value(X,Y);
  Theorem dx=logic_extract(guard,unary(defined,X)),dy=logic_extract(guard,unary(defined,Y));
  Theorem ox=logic_and_left(logic_rewrite(dx,opened(defined,X,X))),oy=logic_and_left(logic_rewrite(dy,opened(defined,Y,Y)));
  Symbol xy=set_in(X,Y),yx=set_in(Y,X),tail=term(boolean.Or,goal,yx),alternatives=term(boolean.Or,xy,tail),ordinals=and(unary(ord,X),unary(ord,Y));
  Theorem comparison=set_fact("ordinal-comparison",X,Y,term(boolean.Impl,ordinals,alternatives));
  Theorem cases=bool_implication_transitive(bool_implications_conjoin(ox,oy),proof_as_application(comparison,boolean.Impl,ordinals,alternatives));
  Symbol guards[]={and(guard,xy),and(and(guard,tail),yx)},first[]={X,Y},second[]={Y,X};Theorem branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol a=first[i],b=second[i],g=guards[i],ua=index_value(a),ub=index_value(b),premise=and(unary(defined,b),set_in(a,b)),result=and(unary(defined,a),set_in(ua,ub));
    Theorem order=universe_fact("univ-order",a,b,term(boolean.Impl,premise,result));
    Theorem member=logic_and_right(bool_implication_transitive(bool_implications_conjoin(logic_extract(g,unary(defined,b)),logic_extract(g,set_in(a,b))),proof_as_application(order,boolean.Impl,premise,result)));
    Theorem same=logic_extract(g,key);if(i)same=logic_eq_symmetry(same);
    member=logic_eq_rewrite(member,logic_eq_argument(sets.In,same,ub,false));
    Theorem absent=logic_from_truth(g,set_fact("membership-irreflexive",ub,ub,not(set_in(ub,ub))));
    branches[i]=logic_contradiction(member,absent,goal);
  }
  Symbol rest_guard=and(guard,tail),equal_guard=and(rest_guard,goal);
  Theorem rest=logic_or_cases(logic_extract(rest_guard,tail),logic_extract(equal_guard,goal),branches[1]);
  return logic_curry(logic_or_cases(cases,branches[0],rest));
}
static Theorem index_graph_injective(void) {
  Symbol defined=require_universe_index_defined(state),body=index_value(context.Bvar0);
  FolFold fold;fol_fold_begin(&fold,defined);
  Symbol guard=quant_all_implies(set_in(context.Bvar0,ctx_lift(X)),unary(defined,context.Bvar0));
  Symbol criterion=fun_graph_injectivity_predicate(X,body),w=fol_witness(criterion,false),a=unary(boolean.P0,w),b=unary(boolean.P1,w);
  Symbol members=and(set_in(a,X),set_in(b,X)),key=eq_value(index_value(a),index_value(b)),local=and(and(guard,members),key);
  Theorem da=apply(fol_all_eliminate(logic_extract(local,guard),a),logic_extract(local,set_in(a,X)));
  Theorem db=apply(fol_all_eliminate(logic_extract(local,guard),b),logic_extract(local,set_in(b,X)));
  da=matched(da,unary(defined,a));db=matched(db,unary(defined,b));
  Symbol both=and(unary(defined,a),unary(defined,b)),claim=term(boolean.Impl,key,eq_value(a,b));
  Theorem law=universe_fact("univ-injective",a,b,term(boolean.Impl,both,claim));
  Theorem cancel=bool_implication_transitive(bool_implications_conjoin(da,db),proof_as_application(law,boolean.Impl,both,claim));
  cancel=logic_apply(cancel,logic_extract(local,key));
  Theorem all=fol_all_intro(criterion,logic_curry(logic_curry(cancel)));
  Theorem inject=fun_graph_injective(state,X,body);
  Theorem result=bool_implication_transitive(all,inject);
  result=matched(result,unary(require_injective_function(state),index_graph(X)));
  fol_fold_end(&fold);return result;
}
static Symbol earlier_valid(Symbol a) {
  return quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),unary(require_universe_index_defined(state),context.Bvar0));
}
static Theorem index_graph_cardinality(void) {
  Symbol body=index_value(context.Bvar0),graph=index_graph(X),used=index_used(X),guard=earlier_valid(X);
  Symbol injective=unary(require_injective_function(state),graph);
  Theorem law=universe_fact("univ-graph-injective",X,X,term(boolean.Impl,guard,injective));
  Theorem injection=matched(proof_as_application(law,boolean.Impl,guard,injective),fun_injective(graph));
  Theorem domain=fun_graph_domain(state,X,body);
  domain=proof_trans(domain,fol_equal(get_thm(domain)->f,eq_value(fun_domain(graph),X)));
  Theorem image=logic_from_truth(guard,proof_trans(proof_equation(eq_reflexive(used)),fol_equal(eq_value(used,used),eq_value(fun_image(graph),used))));
  Theorem premises=bool_implications_conjoin(injection,bool_implications_conjoin(logic_from_truth(guard,domain),image));
  return logic_eq_symmetry(bool_implication_transitive(premises,cardinal_bijection_cardinality(state,X,used,graph)));
}
static Theorem index_prefix_cardinality(void) {
  Symbol defined=require_universe_index_defined(state),guard=unary(defined,X);
  FolFold fold;fol_fold_begin(&fold,defined);
  Symbol all=earlier_valid(X),b=fol_witness(all,false),local=and(guard,set_in(b,X)),parts=and(unary(defined,b),set_in(index_value(b),index_value(X)));
  Theorem order=universe_fact("univ-order",b,X,term(boolean.Impl,local,parts));
  Theorem valid=fol_all_intro(all,logic_curry(logic_and_left(proof_as_application(order,boolean.Impl,local,parts))));
  Symbol goal=eq_value(card(index_used(X)),card(X));
  Theorem law=universe_fact("univ-graph-cardinality",X,X,term(boolean.Impl,all,goal));
  Theorem result=bool_implication_transitive(valid,proof_as_application(law,boolean.Impl,all,goal));
  fol_fold_end(&fold);return result;
}
static Theorem index_exhaustion_bound(void) {
  FolFold nf,cf;fol_fold_begin(&nf,require_natural(state));fol_fold_begin(&cf,require_cardinality(state));
  Symbol nat=require_natural(state),selected=require_selected_universe(state),used=index_used(X),prior=earlier_valid(X);
  Symbol collection=quant_all_implies(set_in(context.Bvar0,ctx_lift(Y)),unary(selected,context.Bvar0)),empty=eq_value(index_value(X),boolean.False);
  Symbol guard=and(and(unary(nat,X),prior),and(empty,collection));
  Symbol goal=eq_value(card(used),card(X));
  Theorem graph=universe_fact("univ-graph-cardinality",X,X,term(boolean.Impl,prior,goal));
  graph=bool_implication_transitive(logic_extract(guard,prior),proof_as_application(graph,boolean.Impl,prior,goal));
  Theorem number=logic_extract(guard,unary(nat,X));
  Theorem own=bool_implication_transitive(number,cardinal_natural_value(state,X));
  Theorem size=logic_eq_transitive(graph,own);
  Theorem fin=fol_object_congruence(logic_eq_symmetry(size),unary(nat,context.Bvar0));
  fin=logic_eq_rewrite(number,matched(fin,eq_value(unary(nat,X),unary(nat,card(used)))));
  fin=logic_rewrite_reverse(fin,opened(require_finite(state),used,used));
  Symbol coverage=quant_all_implies(unary(selected,context.Bvar0),set_in(context.Bvar0,ctx_lift(used)));
  Theorem exhausted=universe_fact("univ-exhaustion",X,X,term(boolean.Impl,empty,coverage));
  exhausted=bool_implication_transitive(logic_extract(guard,empty),proof_as_application(exhausted,boolean.Impl,empty,coverage));
  Symbol b=set_subset_witness(Y,used),local=and(guard,set_in(b,Y));
  Theorem sel=apply(fol_all_eliminate(logic_extract(local,collection),b),logic_extract(local,set_in(b,Y)));
  Theorem member=apply(fol_all_eliminate(logic_weaken(local,exhausted),b),sel);
  Theorem sub=set_subset_intro(Y,used,logic_curry(member));
  Symbol premise=and(is_finite(used),set_subset(Y,used)),target=set_subset(card(Y),card(used));
  Theorem bound=cardinal_fact("finite-subset-cardinality",Y,used,term(boolean.Impl,premise,target));
  bound=bool_implication_transitive(bool_implications_conjoin(fin,sub),proof_as_application(bound,boolean.Impl,premise,target));
  Theorem result=logic_eq_rewrite(bound,matched(fol_object_congruence(size,set_subset(ctx_lift(card(Y)),context.Bvar0)),eq_value(target,set_subset(card(Y),X))));
  fol_fold_end(&cf);fol_fold_end(&nf);return result;
}

static Theorem raw_image_cardinality(void) {
  UniverseDomain d=definition_universe_domain(state);bool folded=d.kind!=UNIVERSE_ALL;definition_universe_domain_free(&d);
  /* Preserve base applications during template substitution. Otherwise the
   * unary shortcut can expose the whole binary base at each bound argument. */
  fol_prove_unary(universes.IsUnivBase);
  proof_recipes_add_constructor(universes.IsUnivBase);
  Symbol generic_key=eq_value(unary(universes.RawUniv,X),unary(universes.RawUniv,Y));
  Symbol generic_premise=and(and(unary(universes.IsUnivBase,X),unary(universes.IsUnivBase,Y)),generic_key);
  Theorem generic=proof_equation(universes.injective);
  generic=proof_trans(generic,fol_equal(get_thm(generic)->f,term(boolean.Impl,generic_premise,eq_value(X,Y))));
  /* In V the predicate is constantly true; leave that reduction visible. */
  FolFold fold;if(folded)fol_fold_begin(&fold,universes.IsUnivBase);
  Symbol body=unary(universes.RawUniv,context.Bvar0),image=set_image(X,body),graph=term(require_function_graph(state),X,body);
  Symbol guard=quant_all_implies(set_in(context.Bvar0,ctx_lift(X)),unary(universes.IsUnivBase,context.Bvar0));
  Symbol criterion=fun_graph_injectivity_predicate(X,body),w=fol_witness(criterion,false),a=unary(boolean.P0,w),b=unary(boolean.P1,w);
  Symbol members=and(set_in(a,X),set_in(b,X)),key=eq_value(unary(universes.RawUniv,a),unary(universes.RawUniv,b)),local=and(and(guard,members),key);
  Theorem ba=apply(fol_all_eliminate(logic_extract(local,guard),a),logic_extract(local,set_in(a,X)));
  Theorem bb=apply(fol_all_eliminate(logic_extract(local,guard),b),logic_extract(local,set_in(b,X)));
  ba=matched(ba,unary(universes.IsUnivBase,a));bb=matched(bb,unary(universes.IsUnivBase,b));
  Symbol premise=and(and(unary(universes.IsUnivBase,a),unary(universes.IsUnivBase,b)),key),goal=eq_value(a,b);
  Theorem law=proof_template_instantiate(generic,a,b);
  law=proof_trans(law,fol_equal(get_thm(law)->f,term(boolean.Impl,premise,goal)));
  Theorem equal=bool_implication_transitive(bool_implications_conjoin(bool_implications_conjoin(ba,bb),logic_extract(local,key)),proof_as_application(law,boolean.Impl,premise,goal));
  Theorem all=fol_all_intro(criterion,logic_curry(logic_curry(equal)));
  Theorem injection=bool_implication_transitive(all,fun_graph_injective(state,X,body));
  Theorem domain=logic_from_truth(guard,fun_graph_domain(state,X,body)),range=logic_from_truth(guard,fun_graph_range(state,X,body));
  Theorem facts=bool_implications_conjoin(injection,bool_implications_conjoin(domain,range));
  Theorem result=bool_implication_transitive(facts,cardinal_bijection_cardinality(state,X,image,graph));
  result=logic_eq_symmetry(result);if(folded)fol_fold_end(&fold);return result;
}
static Theorem selected_set_membership(void) {
  UniverseDomain d=definition_universe_domain(state);Symbol base=d.base;definition_universe_domain_free(&d);
  Symbol selected=require_selected_universe(state),set=require_selected_universe_set(state),body=unary(universes.RawUniv,context.Bvar0);
  Theorem member=proof_congruence(sets.In,proof_refl(X),opened(set,X,Y));
  member=proof_trans(member,set_image_membership(X,base,body));
  Theorem symmetry=proof_congruence(quantifiers.ExistsAnd,proof_refl(set_in(context.Bvar0,ctx_lift(base))),eq_symmetric_values(ctx_lift(X),body));
  member=proof_trans(member,symmetry);
  Theorem selection=opened(selected,X,X);
  selection=proof_trans(selection,fol_equal(get_thm(selection)->f,get_thm(member)->f));
  return eq_introduce(proof_trans(selection,proof_symm(member)));
}
static Theorem selected_set_cardinality(void) {
  UniverseDomain d=definition_universe_domain(state);Symbol base=d.base;definition_universe_domain_free(&d);
  Symbol body=unary(universes.RawUniv,context.Bvar0),image=set_image(base,body),guard=quant_all_implies(set_in(context.Bvar0,ctx_lift(base)),unary(universes.IsUnivBase,context.Bvar0));
  Symbol b=fol_witness(guard,false),member=set_in(b,base);
  Theorem at=logic_rewrite_reverse(logic_assume(member),opened(universes.IsUnivBase,b,b));
  Theorem all=logic_close(fol_all_intro(guard,logic_curry(logic_weaken(and(boolean.True,member),at))));
  Symbol target=eq_value(card(image),card(base));
  Theorem image_card=universe_fact("raw-universe-image-cardinality",base,base,term(boolean.Impl,guard,target));
  image_card=logic_close(bool_implication_transitive(logic_from_truth(boolean.True,all),proof_as_application(image_card,boolean.Impl,guard,target)));
  Symbol count=require_universe_count(state),base_goal=and(is_finite(base),eq_value(card(base),count));
  Theorem size=universe_fact("universe-base-cardinality",X,Y,base_goal);
  size=logic_and_right(logic_from_truth(boolean.True,size));
  Theorem result=logic_eq_transitive(logic_from_truth(boolean.True,image_card),size);
  Theorem named=proof_diagonal_congruence(require_cardinality(state),opened(require_selected_universe_set(state),X,Y));
  result=logic_rewrite_reverse(result,proof_congruence(equality_axioms.Eq,named,proof_refl(count)));
  return logic_close(result);
}

static Theorem index_exhaustion(void) {
  Symbol value=index_value(X),empty=eq_value(value,boolean.False),used=index_used(X),selected=require_selected_universe(state);
  Theorem available=index_step_fact("univ-next-availability",X);ThmBody eq=*get_thm(theory_node(get_thm(available)->f).definition);Symbol candidate=eq.x;
  Theorem exact=eq_eliminate(proof_as_application(available,equality_axioms.Eq,candidate,not(empty)));
  Theorem denied=proof_trans(proof_diagonal_congruence(boolean.Not,exact),proof_equation_symm(proof_instantiate(boolean.involution,empty,Y)));
  Theorem none=logic_rewrite_reverse(logic_assume(empty),denied);
  Symbol all=quant_all_implies(unary(selected,context.Bvar0),set_in(context.Bvar0,ctx_lift(used)));
  Symbol b=fol_witness(all,false),guard=and(empty,unary(selected,b)),missing=not(set_in(b,used)),bad=and(guard,missing);
  Theorem witness=fol_exists_intro(candidate,b,bool_implications_conjoin(logic_extract(bad,unary(selected,b)),logic_extract(bad,missing)));
  Theorem refuted=proof_equation(logic_refute(witness,logic_weaken(bad,none)));
  Symbol conclusion=term(boolean.Impl,guard,set_in(b,used)),atoms[]={guard,set_in(b,used)};
  Theorem reform=boolean_equation(get_thm(refuted)->f,conclusion,2,atoms);
  Theorem member=proof_as_application(proof_trans(refuted,reform),boolean.Impl,guard,set_in(b,used));
  return fol_all_intro(all,logic_curry(member));
}

/* With base V, an exhausted range would contain every raw-universe value.
 * Replacement by their choice inverse would then yield a set containing itself. */
static Theorem index_domain_all(void) {
  Symbol selected=require_selected_universe(state),defined=require_universe_index_defined(state),value=index_value(X),used=index_used(X);
  Symbol empty=eq_value(value,boolean.False),raw=universes.RawUniv;
  Symbol inverse=quant_choice(eq_value(unary(raw,context.Bvar0),ctx_lift(context.Bvar0)));
  Symbol container=set_image(used,inverse),r=unary(raw,container);
  Symbol predicate=eq_value(unary(raw,context.Bvar0),ctx_lift(r)),chosen=quant_choice(predicate);
  Theorem base=proof_symm(fol_equal(unary(universes.IsUnivBase,container),boolean.True));
  Theorem selected_def=opened(selected,r,r);
  Theorem selected_r=fol_exists_intro(get_thm(selected_def)->f,container,
    bool_implications_conjoin(logic_from_truth(empty,base),logic_from_truth(empty,proof_equation(eq_reflexive(r)))));
  selected_r=logic_rewrite_reverse(selected_r,selected_def);
  Symbol coverage=quant_all_implies(unary(selected,context.Bvar0),set_in(context.Bvar0,ctx_lift(used)));
  Theorem exhausted=universe_fact("univ-exhaustion",X,X,term(boolean.Impl,empty,coverage));
  Theorem member=apply(fol_all_eliminate(proof_as_application(exhausted,boolean.Impl,empty,coverage),r),selected_r);
  Theorem exists=fol_exists_intro(quant_exists(predicate),container,logic_from_truth(empty,proof_equation(eq_reflexive(r))));
  Theorem witness=matched(fol_exists_eliminate(exists),eq_value(unary(raw,chosen),r));
  Symbol bases=and(unary(universes.IsUnivBase,chosen),unary(universes.IsUnivBase,container));
  Symbol premise=and(bases,eq_value(unary(raw,chosen),r)),equal=eq_value(chosen,container);
  Theorem ax=proof_equation(proof_instantiate(universes.injective,chosen,container));
  ax=proof_trans(ax,fol_equal(get_thm(ax)->f,term(boolean.Impl,premise,equal)));
  Theorem base_chosen=proof_symm(fol_equal(unary(universes.IsUnivBase,chosen),boolean.True));
  Theorem bases_true=bool_implications_conjoin(logic_from_truth(empty,base_chosen),logic_from_truth(empty,base));
  Theorem same=bool_implication_transitive(bool_implications_conjoin(bases_true,witness),proof_as_application(ax,boolean.Impl,premise,equal));
  Theorem image=set_image_membership(container,used,inverse);
  Theorem self=fol_exists_intro(get_thm(image)->f,r,bool_implications_conjoin(member,logic_eq_symmetry(same)));
  self=logic_rewrite_reverse(self,image);
  Theorem absent=logic_from_truth(empty,set_fact("membership-irreflexive",container,container,not(set_in(container,container))));
  Theorem nonempty=proof_equation(logic_refute(self,absent));
  Symbol sel=unary(selected,value),alternatives=term(boolean.Or,sel,empty);
  Theorem cases=logic_from_truth(boolean.True,universe_fact("univ-selected",X,X,alternatives));
  Symbol yes=and(boolean.True,sel),no=and(boolean.True,empty);
  Theorem chosen_universe=logic_or_cases(cases,logic_extract(yes,sel),logic_contradiction(logic_extract(no,empty),logic_from_truth(no,nonempty),sel));
  Symbol ordinal=unary(require_ordinal(state),X);
  Theorem result=bool_implications_conjoin(logic_assume(ordinal),logic_from_truth(ordinal,logic_close(chosen_universe)));
  return logic_rewrite_reverse(result,opened(defined,X,X));
}
static Theorem natural_ordinal_fact(Symbol a,Theorem number) {
  return logic_and_left(logic_rewrite(number,opened(require_natural(state),a,a)));
}
static Theorem count_natural(void) {
  UniverseDomain d=definition_universe_domain(state);Symbol base=d.base;definition_universe_domain_free(&d);
  Symbol n=require_universe_count(state),parts=and(is_finite(base),eq_value(card(base),n));
  Theorem facts=logic_from_truth(boolean.True,universe_fact("universe-base-cardinality",X,Y,parts));
  Theorem number=logic_rewrite(logic_and_left(facts),opened(require_finite(state),base,base));
  Theorem eq=logic_and_right(facts);
  Theorem change=matched(fol_object_congruence(eq,unary(require_natural(state),context.Bvar0)),eq_value(unary(require_natural(state),card(base)),unary(require_natural(state),n)));
  return logic_close(logic_eq_rewrite(number,change));
}
static Theorem selected_members(Symbol s) {
  Symbol selected=require_selected_universe(state),all=quant_all_implies(set_in(context.Bvar0,ctx_lift(s)),unary(selected,context.Bvar0));
  Symbol b=fol_witness(all,false),local=and(boolean.True,set_in(b,s));
  Theorem eq=universe_fact("selected-set-membership",b,b,eq_value(unary(selected,b),set_in(b,s)));
  Theorem member=logic_eq_rewrite(logic_extract(local,set_in(b,s)),logic_eq_symmetry(logic_from_truth(local,eq)));
  return logic_close(fol_all_intro(all,logic_curry(member)));
}
static Theorem value_defined(Symbol a,Theorem number,Theorem nonempty) {
  Symbol guard=get_thm(number)->x,sel=unary(require_selected_universe(state),index_value(a)),empty=eq_value(index_value(a),boolean.False);
  Theorem cases=logic_from_truth(guard,universe_fact("univ-selected",a,a,term(boolean.Or,sel,empty)));
  Symbol yes=and(guard,sel),no=and(guard,empty);
  Theorem selected=logic_or_cases(cases,logic_extract(yes,sel),logic_contradiction(logic_extract(no,empty),logic_weaken(no,nonempty),sel));
  return logic_rewrite_reverse(bool_implications_conjoin(natural_ordinal_fact(a,number),selected),opened(require_universe_index_defined(state),a,a));
}
static Theorem deny_last(Theorem positive,Theorem negative) {
  ThmBody g=*get_thm(theory_node(get_thm(positive)->x).definition);
  Symbol atoms[]={g.x,g.y},target=term(boolean.Impl,g.x,not(g.y));
  Theorem t=proof_equation(logic_refute(positive,negative));
  return proof_as_application(proof_trans(t,boolean_equation(get_thm(t)->f,target,2,atoms)),boolean.Impl,g.x,not(g.y));
}
static Theorem finite_domain_lower(Symbol n,Symbol s,Theorem nn,Theorem selected_all,Theorem size) {
  Symbol nat=require_natural(state),defined=require_universe_index_defined(state);
  Symbol predicate=term(boolean.Impl,set_in(context.Bvar0,ctx_lift(n)),unary(defined,context.Bvar0));
  Symbol ind=definition_require(state,&set_theory_challenge("nat-induction")->recipe);
  Symbol statement=get_thm(opened(ind,predicate,predicate))->f;ThmBody shape=*get_thm(theory_node(statement).definition);
  Theorem induction=set_fact("nat-induction",predicate,predicate,statement);
  Symbol a=fol_witness(shape.x,false),point=get_thm(fol_evaluate(a,fol_body(shape.x,false)))->f;
  ThmBody outer=*get_thm(theory_node(point).definition),inner=*get_thm(theory_node(outer.y).definition);
  Symbol ih=inner.x,guard=and(and(outer.x,ih),set_in(a,n)),prior=earlier_valid(a),b=fol_witness(prior,false),local=and(guard,set_in(b,a));
  Theorem on=natural_ordinal_fact(n,logic_from_truth(local,nn));
  Theorem bn=set_theory_transitive_member(n,a,b,matched(logic_and_left(logic_rewrite(on,opened(require_ordinal(state),n,n))),set_subset(set_bigunion(n),n)),logic_extract(local,set_in(a,n)),logic_extract(local,set_in(b,a)));
  Theorem prev=apply(fol_all_eliminate(logic_extract(local,ih),b),logic_extract(local,set_in(b,a)));
  prev=matched(prev,term(boolean.Impl,set_in(b,n),unary(defined,b)));prev=apply(prev,bn);
  Theorem previous=fol_all_intro(prior,logic_curry(prev));
  Symbol empty=eq_value(index_value(a),boolean.False),bad=and(guard,empty),collection=quant_all_implies(set_in(context.Bvar0,ctx_lift(s)),unary(require_selected_universe(state),context.Bvar0));
  Symbol pre=and(and(unary(nat,a),prior),and(empty,collection)),target=set_subset(card(s),a);
  Theorem bound=universe_fact("univ-exhaustion-bound",a,s,term(boolean.Impl,pre,target));
  Theorem na=matched(logic_extract(bad,outer.x),unary(nat,a));
  Theorem assumptions=bool_implications_conjoin(bool_implications_conjoin(na,logic_weaken(bad,previous)),bool_implications_conjoin(logic_extract(bad,empty),logic_from_truth(bad,selected_all)));
  bound=bool_implication_transitive(assumptions,proof_as_application(bound,boolean.Impl,pre,target));
  Theorem transport=matched(fol_object_congruence(logic_from_truth(bad,size),set_subset(context.Bvar0,ctx_lift(a))),eq_value(target,set_subset(n,a)));
  bound=logic_eq_rewrite(bound,transport);
  Theorem self=apply(apply(logic_from_truth(bad,proof_equation(set_subset_eliminate(a,n,a))),bound),logic_extract(bad,set_in(a,n)));
  Theorem absent=logic_from_truth(bad,set_fact("membership-irreflexive",a,a,not(set_in(a,a))));
  Theorem ne=deny_last(self,absent),number=matched(logic_extract(guard,outer.x),unary(nat,a));
  Theorem valid=value_defined(a,number,ne);
  Theorem step=logic_curry(logic_curry(valid));
  Theorem progress=fol_all_intro(shape.x,logic_from_truth(boolean.True,proof_equation(step)));
  Theorem all=apply(logic_from_truth(boolean.True,induction),progress);
  Theorem at=fol_all_eliminate(all,X);
  Symbol member=set_in(X,n),nx=unary(nat,X);
  at=matched(at,term(boolean.Impl,nx,term(boolean.Impl,member,unary(defined,X))));
  Theorem natural=set_fact("nat-member",n,X,term(boolean.Impl,and(unary(nat,n),member),nx));
  natural=bool_implication_transitive(bool_implications_conjoin(logic_from_truth(member,nn),logic_assume(member)),proof_as_application(natural,boolean.Impl,and(unary(nat,n),member),nx));
  at=logic_from_truth(member,logic_close(at));at=apply(at,natural);return apply(at,logic_assume(member));
}
static Theorem image_selected_subset(Symbol a,Symbol s,Theorem prior) {
  Symbol guard=get_thm(prior)->x,used=index_used(a),body=index_value(context.Bvar0),b=set_subset_witness(used,s),local=and(guard,set_in(b,used));
  Theorem origin=logic_rewrite(logic_extract(local,set_in(b,used)),proof_congruence(sets.In,proof_refl(b),index_range(a)));
  origin=logic_rewrite(origin,set_image_membership(b,a,body));Symbol x=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
  origin=matched(origin,and(set_in(x,a),eq_value(b,index_value(x))));
  Theorem valid=apply(fol_all_eliminate(logic_weaken(local,prior),x),logic_and_left(origin));
  valid=matched(valid,unary(require_universe_index_defined(state),x));
  Theorem selected=logic_and_right(logic_rewrite(valid,opened(require_universe_index_defined(state),x,x)));
  Theorem eq=universe_fact("selected-set-membership",index_value(x),index_value(x),eq_value(unary(require_selected_universe(state),index_value(x)),set_in(index_value(x),s)));
  Theorem member=logic_eq_rewrite(selected,logic_from_truth(local,eq));
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(origin)),s,false));
  return set_subset_intro(used,s,logic_curry(member));
}
static Theorem retain_closed(Symbol s);
static Theorem finite_domain_top(Symbol n,Symbol s,Theorem nn,Theorem lower,Theorem size) {
  Symbol defined=require_universe_index_defined(state),nat=require_natural(state),guard=unary(defined,n),succ=unary(require_successor(state),n),prior=earlier_valid(succ),b=fol_witness(prior,false),local=and(guard,set_in(b,succ));
  retain_closed(succ);
  Theorem expansion=proof_congruence(sets.In,proof_refl(b),opened(require_successor(state),n,n));
  expansion=proof_trans(expansion,set_union2_membership(b,n,set_singleton(n)));
  expansion=proof_trans(expansion,proof_congruence(boolean.Or,proof_refl(set_in(b,n)),set_singleton_membership(b,n)));
  Theorem cases=logic_rewrite(logic_extract(local,set_in(b,succ)),expansion);
  Symbol yes=and(local,set_in(b,n)),no=and(local,eq_value(b,n));
  Theorem l=proof_template_instantiate(proof_equation(lower),b,b);
  l=proof_trans(l,fol_equal(get_thm(l)->f,term(boolean.Impl,set_in(b,n),unary(defined,b))));
  l=bool_implication_transitive(logic_extract(yes,set_in(b,n)),proof_as_application(l,boolean.Impl,set_in(b,n),unary(defined,b)));
  Theorem change=matched(fol_object_congruence(logic_eq_symmetry(logic_extract(no,eq_value(b,n))),unary(defined,context.Bvar0)),eq_value(guard,unary(defined,b)));
  Theorem r=logic_eq_rewrite(logic_extract(no,guard),change);
  Theorem previous=fol_all_intro(prior,logic_curry(logic_or_cases(cases,l,r)));
  Symbol used=index_used(succ),target=eq_value(card(used),card(succ));
  Theorem graph=universe_fact("univ-graph-cardinality",succ,succ,term(boolean.Impl,prior,target));
  graph=bool_implication_transitive(previous,proof_as_application(graph,boolean.Impl,prior,target));
  Symbol ns=unary(nat,succ);Theorem next=set_fact("nat-successor",n,n,term(boolean.Impl,unary(nat,n),ns));
  next=bool_implication_transitive(logic_from_truth(guard,nn),proof_as_application(next,boolean.Impl,unary(nat,n),ns));
  Theorem ownlaw=cardinal_natural_value(state,succ);
  Theorem premise_next=get_thm(ownlaw)->x==ns?next:logic_rewrite(next,opened(nat,succ,succ));
  Theorem own=apply(logic_from_truth(guard,proof_equation(ownlaw)),premise_next);
  if(get_thm(own)->y!=eq_value(card(succ),succ)){
    Theorem carddef=opened(require_cardinality(state),succ,succ);
    own=matched(own,eq_value(get_thm(carddef)->f,succ));
    own=logic_rewrite_reverse(own,proof_congruence(equality_axioms.Eq,carddef,proof_refl(succ)));
  }
  Theorem gs=logic_eq_transitive(graph,own),sub=image_selected_subset(succ,s,previous);
  Theorem fs=matched(fol_object_congruence(logic_eq_symmetry(logic_from_truth(guard,size)),unary(nat,context.Bvar0)),eq_value(unary(nat,n),unary(nat,card(s))));
  fs=logic_eq_rewrite(logic_from_truth(guard,nn),fs);fs=logic_rewrite_reverse(fs,opened(require_finite(state),s,s));
  Symbol pre=and(is_finite(s),set_subset(used,s)),bound=set_subset(card(used),card(s));
  Theorem monotone=cardinal_fact("finite-subset-cardinality",used,s,term(boolean.Impl,pre,bound));
  monotone=bool_implication_transitive(bool_implications_conjoin(fs,sub),proof_as_application(monotone,boolean.Impl,pre,bound));
  Theorem change1=matched(fol_object_congruence(gs,set_subset(context.Bvar0,ctx_lift(card(s)))),eq_value(bound,set_subset(succ,card(s))));
  monotone=logic_eq_rewrite(monotone,change1);
  Theorem change2=matched(fol_object_congruence(logic_from_truth(guard,size),set_subset(ctx_lift(succ),context.Bvar0)),eq_value(set_subset(succ,card(s)),set_subset(succ,n)));
  monotone=logic_eq_rewrite(monotone,change2);
  Theorem self_expansion=proof_congruence(sets.In,proof_refl(n),opened(require_successor(state),n,n));
  self_expansion=proof_trans(self_expansion,set_union2_membership(n,n,set_singleton(n)));
  self_expansion=proof_trans(self_expansion,proof_congruence(boolean.Or,proof_refl(set_in(n,n)),set_singleton_membership(n,n)));
  Theorem self_succ=logic_close(logic_rewrite_reverse(logic_or_intro(logic_from_truth(boolean.True,proof_equation(eq_reflexive(n))),set_in(n,n),true),self_expansion));
  Theorem self=apply(apply(logic_from_truth(guard,proof_equation(set_subset_eliminate(n,succ,n))),monotone),logic_from_truth(guard,self_succ));
  return proof_equation(logic_refute(self,logic_from_truth(guard,set_fact("membership-irreflexive",n,n,not(set_in(n,n))))));
}
static Theorem retain_closed(Symbol s) {
  TheoryNode node=theory_node(s);if(node.constant)return node.constant;
  theory_require(s>Y && node.definition,"closed universe-count term");
  ThmBody d=*get_thm(node.definition);Theorem a=retain_closed(d.x),b=d.x==d.y?a:retain_closed(d.y);
  return axioms_derive_constant(s,a,b);
}
static Theorem index_domain_finite(void) {
  Symbol n=require_universe_count(state),s=require_selected_universe_set(state),defined=require_universe_index_defined(state),ord=require_ordinal(state);
  retain_closed(n);
  proof_recipes_add_constructor(defined);
  FolFold nf,cf,df;fol_fold_begin(&nf,require_natural(state));fol_fold_begin(&cf,require_cardinality(state));fol_fold_begin(&df,defined);
  Theorem nn=count_natural(),selected_all=selected_members(s),size=universe_fact("selected-set-cardinality",X,Y,eq_value(card(s),n));
  Theorem lower=finite_domain_lower(n,s,nn,selected_all,size),top=finite_domain_top(n,s,nn,lower,size);
  Symbol guard=unary(defined,X),less=set_in(X,n),same=eq_value(X,n),greater=set_in(n,X),rest=term(boolean.Or,same,greater),cases=term(boolean.Or,less,rest),pre=and(unary(ord,X),unary(ord,n));
  Theorem ox=logic_and_left(logic_rewrite(logic_assume(guard),opened(defined,X,X))),on=natural_ordinal_fact(n,logic_from_truth(guard,nn));
  Theorem comparison=set_fact("ordinal-comparison",X,n,term(boolean.Impl,pre,cases));
  Theorem split=bool_implication_transitive(bool_implications_conjoin(ox,on),proof_as_application(comparison,boolean.Impl,pre,cases));
  Symbol gl=and(guard,less),gr=and(guard,rest),ge=and(gr,same),gg=and(gr,greater);
  Theorem equal=matched(fol_object_congruence(logic_extract(ge,same),unary(defined,context.Bvar0)),eq_value(guard,unary(defined,n)));
  Theorem atn=logic_eq_rewrite(logic_extract(ge,guard),equal);
  Theorem branch=logic_contradiction(atn,logic_from_truth(ge,top),less);
  Symbol op=and(guard,greater),out=and(unary(defined,n),set_in(index_value(n),index_value(X)));
  Theorem order=universe_fact("univ-order",n,X,term(boolean.Impl,op,out));
  Theorem greater_n=logic_and_left(bool_implication_transitive(bool_implications_conjoin(logic_extract(gg,guard),logic_extract(gg,greater)),proof_as_application(order,boolean.Impl,op,out)));
  Theorem reverse=logic_contradiction(greater_n,logic_from_truth(gg,top),less);
  Theorem upper=logic_or_cases(split,logic_extract(gl,less),logic_or_cases(logic_extract(gr,rest),branch,reverse));
  Theorem result=eq_introduce(bool_implies_antisymm(upper,lower));
  fol_fold_end(&df);fol_fold_end(&cf);fol_fold_end(&nf);return result;
}

static Theorem omega_base_natural(Symbol a,Theorem number,Theorem nonempty) {
  Symbol zero=boolean.False,u=unary(universes.RawUniv,zero),nat=require_natural(state),pre=and(unary(nat,a),not(eq_value(u,zero)));
  Theorem law=formula_fact(rank_challenge("universe-naturals"),require_rank_theorem,a,zero,term(boolean.Impl,pre,set_in(a,u)));
  Theorem member=bool_implication_transitive(bool_implications_conjoin(number,logic_from_truth(get_thm(number)->x,nonempty)),proof_as_application(law,boolean.Impl,pre,set_in(a,u)));
  Theorem result=logic_or_intro(member,eq_value(a,zero),true);
  return logic_rewrite_reverse(result,opened(universes.IsUnivBase,a,a));
}
static Theorem index_domain_omega(void) {
  Symbol nat=require_natural(state),defined=require_universe_index_defined(state),selected=require_selected_universe(state),zero=boolean.False,u=unary(universes.RawUniv,zero);
  proof_recipes_add_constructor(nat);proof_recipes_add_constructor(require_cardinality(state));proof_recipes_add_constructor(defined);
  FolFold nf,cf,df;fol_fold_begin(&nf,nat);fol_fold_begin(&cf,require_cardinality(state));fol_fold_begin(&df,defined);
  Theorem zbase=logic_or_intro(logic_from_truth(boolean.True,proof_equation(eq_reflexive(zero))),set_in(zero,u),false);
  zbase=logic_close(logic_rewrite_reverse(zbase,opened(universes.IsUnivBase,zero,zero)));
  Symbol nonempty=not(eq_value(u,zero));
  Theorem ax=proof_equation(proof_instantiate(universes.nonempty,zero,zero));
  ax=proof_trans(ax,fol_equal(get_thm(ax)->f,term(boolean.Impl,unary(universes.IsUnivBase,zero),nonempty)));
  Theorem ne=logic_close(bool_implication_transitive(logic_from_truth(boolean.True,zbase),proof_as_application(ax,boolean.Impl,unary(universes.IsUnivBase,zero),nonempty)));
  Symbol predicate=unary(defined,context.Bvar0),ind=definition_require(state,&set_theory_challenge("nat-induction")->recipe),statement=get_thm(opened(ind,predicate,predicate))->f;
  ThmBody shape=*get_thm(theory_node(statement).definition);Theorem induction=set_fact("nat-induction",predicate,predicate,statement);
  Symbol a=fol_witness(shape.x,false),point=get_thm(fol_evaluate(a,fol_body(shape.x,false)))->f;ThmBody outer=*get_thm(theory_node(point).definition);
  ThmBody inner=*get_thm(theory_node(outer.y).definition);Symbol prior=earlier_valid(a),guard=and(outer.x,inner.x),empty=eq_value(index_value(a),zero),bad=and(guard,empty);
  Theorem number=matched(logic_extract(bad,outer.x),unary(nat,a)),previous=matched(logic_extract(bad,inner.x),prior);
  Symbol succ=unary(require_successor(state),a),ns=unary(nat,succ),body=unary(universes.RawUniv,context.Bvar0),collection=set_image(succ,body);
  Theorem next=set_fact("nat-successor",a,a,term(boolean.Impl,unary(nat,a),ns));
  next=bool_implication_transitive(number,proof_as_application(next,boolean.Impl,unary(nat,a),ns));
  Symbol bases=quant_all_implies(set_in(context.Bvar0,ctx_lift(succ)),unary(universes.IsUnivBase,context.Bvar0)),b=fol_witness(bases,false),local=and(bad,set_in(b,succ));
  Symbol mp=and(ns,set_in(b,succ)),nb=unary(nat,b);Theorem mb=set_fact("nat-member",succ,b,term(boolean.Impl,mp,nb));
  mb=bool_implication_transitive(bool_implications_conjoin(logic_weaken(local,next),logic_extract(local,set_in(b,succ))),proof_as_application(mb,boolean.Impl,mp,nb));
  Theorem base_all=fol_all_intro(bases,logic_curry(omega_base_natural(b,mb,ne)));
  Symbol all=quant_all_implies(set_in(context.Bvar0,ctx_lift(collection)),unary(selected,context.Bvar0));
  Symbol v=fol_witness(all,false),g=and(bad,set_in(v,collection));
  Theorem origin=logic_rewrite(logic_extract(g,set_in(v,collection)),set_image_membership(v,succ,body));
  Symbol x=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);origin=matched(origin,and(set_in(x,succ),eq_value(v,unary(universes.RawUniv,x))));
  Theorem bx=apply(fol_all_eliminate(logic_weaken(g,base_all),x),logic_and_left(origin));
  Theorem def=opened(selected,v,v);
  Theorem sel=fol_exists_intro(get_thm(def)->f,x,bool_implications_conjoin(bx,logic_eq_symmetry(logic_and_right(origin))));
  sel=logic_rewrite_reverse(sel,def);Theorem selected_all=fol_all_intro(all,logic_curry(sel));
  Symbol pre=and(and(unary(nat,a),prior),and(empty,all)),target=set_subset(card(collection),a);
  Theorem bound=universe_fact("univ-exhaustion-bound",a,collection,term(boolean.Impl,pre,target));
  bound=bool_implication_transitive(bool_implications_conjoin(bool_implications_conjoin(number,previous),bool_implications_conjoin(logic_extract(bad,empty),selected_all)),proof_as_application(bound,boolean.Impl,pre,target));
  Symbol cardeq=eq_value(card(collection),card(succ));
  Theorem sz=universe_fact("raw-universe-image-cardinality",succ,succ,term(boolean.Impl,bases,cardeq));
  sz=bool_implication_transitive(base_all,proof_as_application(sz,boolean.Impl,bases,cardeq));
  Theorem own=proof_template_instantiate(proof_equation(cardinal_natural_value(state,X)),succ,succ);
  own=proof_trans(own,fol_equal(get_thm(own)->f,term(boolean.Impl,ns,eq_value(card(succ),succ))));
  own=bool_implication_transitive(next,proof_as_application(own,boolean.Impl,ns,eq_value(card(succ),succ)));
  Theorem size=logic_eq_transitive(sz,own);
  Theorem change=matched(fol_object_congruence(size,set_subset(context.Bvar0,ctx_lift(a))),eq_value(target,set_subset(succ,a)));
  bound=logic_eq_rewrite(bound,change);
  Theorem sm=set_fact("successor-membership",a,a,eq_value(set_in(a,succ),term(boolean.Or,set_in(a,a),eq_value(a,a))));
  Theorem smvalue=logic_or_intro(logic_from_truth(bad,proof_equation(eq_reflexive(a))),set_in(a,a),true);
  smvalue=logic_eq_rewrite(smvalue,logic_eq_symmetry(logic_from_truth(bad,sm)));
  Theorem self=apply(apply(logic_from_truth(bad,proof_equation(set_subset_eliminate(a,succ,a))),bound),smvalue);
  Theorem absent=logic_from_truth(bad,set_fact("membership-irreflexive",a,a,not(set_in(a,a))));
  Theorem available=deny_last(self,absent),valid=value_defined(a,matched(logic_extract(guard,outer.x),unary(nat,a)),available);
  Theorem step=logic_curry(valid);
  Theorem progress=fol_all_intro(shape.x,logic_from_truth(boolean.True,proof_equation(step)));
  Theorem result=apply(logic_from_truth(boolean.True,induction),progress);
  result=logic_close(fol_all_eliminate(result,X));
  fol_fold_end(&df);fol_fold_end(&cf);fol_fold_end(&nf);return result;
}

static Theorem valid_ordinal(Symbol a,Theorem ordinal) {
  Symbol o=unary(require_ordinal(state),a),d=unary(require_universe_index_defined(state),a);
  Theorem law=universe_fact("univ-domain",a,a,term(boolean.Impl,o,d));
  return bool_implication_transitive(matched(ordinal,o),proof_as_application(law,boolean.Impl,o,d));
}
/* If A is inside U and B is a subset of A, powerset closure and
 * transitivity put B inside U too. */
static Theorem indexed_subset_member(Symbol index,Symbol a,Symbol b,Theorem member,Theorem subset) {
  Symbol u=index_value(index),guard=get_thm(member)->x,power=set_powerset(a),pre=set_in(a,u),goal=set_in(power,u);
  Theorem law=universe_fact("univ-powerset",a,index,term(boolean.Impl,pre,goal));
  Theorem pm=bool_implication_transitive(member,proof_as_application(law,boolean.Impl,pre,goal));
  Theorem bp=logic_rewrite(subset,set_powerset_membership(b,a));
  Theorem trans=universe_fact("univ-transitive",index,index,unary(sets.IsTransitiveSet,u));
  trans=matched(logic_from_truth(guard,trans),set_subset(set_bigunion(u),u));
  return set_theory_transitive_member(u,power,b,trans,pm,bp);
}
static Theorem index_ordinal_subset(void) {
  FolFold of,sf;fol_fold_begin(&of,require_ordinal(state));fol_fold_begin(&sf,sets.Subset);
  Symbol ord=require_ordinal(state),predicate=term(boolean.Impl,unary(ord,context.Bvar0),set_subset(context.Bvar0,index_value(context.Bvar0)));
  Symbol ind=definition_require(state,&set_theory_challenge("membership-induction")->recipe);
  Symbol statement=get_thm(opened(ind,predicate,predicate))->f;Theorem induction=set_fact("membership-induction",predicate,predicate,statement);
  Theorem progressive=opened(require_membership_progressive(state),predicate,predicate);
  ThmBody law=*get_thm(theory_node(statement).definition);
  induction=proof_trans(induction,proof_congruence(boolean.Impl,progressive,proof_refl(law.y)));
  Symbol progress=get_thm(progressive)->f,a=fol_witness(progress,false),point=get_thm(fol_evaluate(a,fol_body(progress,false)))->f;
  ThmBody step=*get_thm(theory_node(point).definition);Symbol ih=step.x,guard=and(ih,unary(ord,a)),ua=index_value(a),b=set_subset_witness(a,ua),local=and(guard,set_in(b,a));
  Symbol pre=and(unary(ord,a),set_in(b,a)),ob=unary(ord,b);
  Theorem member_ord=set_fact("ordinal-member",a,b,term(boolean.Impl,pre,ob));
  member_ord=bool_implication_transitive(bool_implications_conjoin(logic_extract(local,unary(ord,a)),logic_extract(local,set_in(b,a))),proof_as_application(member_ord,boolean.Impl,pre,ob));
  Theorem previous=apply(fol_all_eliminate(logic_extract(local,ih),b),logic_extract(local,set_in(b,a)));
  previous=matched(previous,term(boolean.Impl,ob,set_subset(b,index_value(b))));previous=apply(previous,member_ord);
  Symbol op=and(unary(require_universe_index_defined(state),a),set_in(b,a)),out=and(unary(require_universe_index_defined(state),b),set_in(index_value(b),ua));
  Theorem order=universe_fact("univ-order",b,a,term(boolean.Impl,op,out));
  Theorem available=valid_ordinal(a,logic_extract(local,unary(ord,a)));
  Theorem member=logic_and_right(bool_implication_transitive(bool_implications_conjoin(available,logic_extract(local,set_in(b,a))),proof_as_application(order,boolean.Impl,op,out)));
  member=indexed_subset_member(a,index_value(b),b,member,previous);
  Theorem subset=set_subset_intro(a,ua,logic_curry(member));
  Theorem at=logic_from_truth(boolean.True,proof_equation(logic_curry(subset)));
  Theorem all=fol_all_intro(progress,at);
  Theorem result=apply(logic_from_truth(boolean.True,induction),all);
  result=logic_close(fol_all_eliminate(result,X));fol_fold_end(&sf);fol_fold_end(&of);return result;
}
static Theorem index_rank_cover(void) {
  Symbol rank=require_rank(state),r=unary(rank,X),succ=unary(require_successor(state),r),ord=require_ordinal(state),defined=require_universe_index_defined(state);
  FolFold rf;fol_fold_begin(&rf,rank);proof_recipes_add_constructor(rank);
  Theorem ordinal=formula_fact(rank_challenge("rank-ordinal"),require_rank_theorem,X,X,unary(ord,r));
  Symbol os=unary(ord,succ);Theorem next=set_fact("ordinal-successor",r,r,term(boolean.Impl,unary(ord,r),os));
  next=bool_implication_transitive(logic_from_truth(boolean.True,ordinal),proof_as_application(next,boolean.Impl,unary(ord,r),os));
  Theorem valid=valid_ordinal(succ,next);
  Symbol sm=set_in(r,succ),self=term(boolean.Or,set_in(r,r),eq_value(r,r));
  Theorem selflaw=set_fact("successor-membership",r,r,eq_value(sm,self));
  Theorem member=logic_or_intro(logic_from_truth(boolean.True,proof_equation(eq_reflexive(r))),set_in(r,r),true);
  member=logic_eq_rewrite(member,logic_eq_symmetry(logic_from_truth(boolean.True,selflaw)));
  Symbol pre=and(unary(defined,succ),sm),out=and(unary(defined,r),set_in(index_value(r),index_value(succ)));
  Theorem order=universe_fact("univ-order",r,succ,term(boolean.Impl,pre,out));
  Theorem inside=logic_and_right(bool_implication_transitive(bool_implications_conjoin(valid,member),proof_as_application(order,boolean.Impl,pre,out)));
  Symbol sub=set_subset(r,index_value(r));Theorem law=universe_fact("univ-ordinal-subset",r,r,term(boolean.Impl,unary(ord,r),sub));
  Theorem subset=bool_implication_transitive(logic_from_truth(boolean.True,ordinal),proof_as_application(law,boolean.Impl,unary(ord,r),sub));
  Theorem rank_member=indexed_subset_member(succ,index_value(r),r,inside,subset);
  Symbol u=index_value(succ),selected=require_selected_universe(state);
  Theorem sel=logic_and_right(logic_rewrite(valid,opened(defined,succ,succ)));
  Theorem origin=logic_rewrite(sel,opened(selected,u,u));Symbol b=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
  Symbol raw=unary(universes.RawUniv,b);Theorem same=matched(logic_and_right(origin),eq_value(raw,u));
  Theorem rm=logic_eq_rewrite(rank_member,logic_eq_argument(sets.In,logic_eq_symmetry(same),r,true));
  Theorem membership=formula_fact(rank_challenge("universe-rank-membership"),require_rank_theorem,X,b,eq_value(set_in(X,raw),set_in(r,raw)));
  Theorem result=logic_eq_rewrite(rm,logic_eq_symmetry(logic_from_truth(boolean.True,membership)));
  result=logic_eq_rewrite(result,logic_eq_argument(sets.In,same,X,true));
  result=logic_close(result);fol_fold_end(&rf);return result;
}

static Theorem index_domain_zero(void) {
  Symbol selected=require_selected_universe(state),guard=unary(selected,Y),zero=boolean.False;
  proof_recipes_add_constructor(selected);
  Theorem exists=logic_rewrite(logic_assume(guard),opened(selected,Y,Y));
  Symbol b=fol_witness(get_thm(exists)->y,true);Theorem base=logic_and_left(fol_exists_eliminate(exists));
  base=matched(base,unary(universes.IsUnivBase,b));
  base=logic_rewrite(base,opened(universes.IsUnivBase,b,b));base=logic_rewrite(base,set_empty(b));
  Theorem reverse=boolean_tautology(term(boolean.Impl,zero,guard),1,&guard);
  Theorem none=bool_implies_antisymm(base,proof_as_application(reverse,boolean.Impl,zero,guard));
  none=proof_template_instantiate(none,X,index_value(X));
  Theorem defined=opened(require_universe_index_defined(state),X,X);ThmBody parts=*get_thm(theory_node(get_thm(defined)->f).definition);
  none=proof_trans(none,fol_equal(get_thm(none)->f,zero));
  defined=proof_trans(defined,proof_congruence(boolean.And,proof_refl(parts.x),none));defined=proof_trans(defined,bool_and_false(parts.x));
  Theorem right=proof_congruence(sets.In,proof_refl(X),opened(require_universe_count(state),X,Y));right=proof_trans(right,set_empty(X));
  return eq_introduce(proof_trans(defined,proof_symm(right)));
}

static Theorem index_domain(void) {
  UniverseDomain d=definition_universe_domain(state);UniverseDomainKind kind=d.kind;bool zero=kind==UNIVERSE_FINITE && d.bit_count==0;definition_universe_domain_free(&d);
  if(zero)return index_domain_zero();
  if(kind==UNIVERSE_FINITE)return index_domain_finite();
  if(kind==UNIVERSE_OMEGA)return index_domain_omega();
  return index_domain_all();
}

static Theorem index_one_defined(void) {
  (void)definition_universe_one(state);
  UniverseDomain d=definition_universe_domain(state);UniverseDomainKind kind=d.kind;definition_universe_domain_free(&d);
  Symbol one=boolean.True,defined=unary(require_universe_index_defined(state),one);
  NumeralProver *np=numeral_prover_begin(state);
  Theorem natural=numeral_prove_natural(np,one),result;
  if(kind==UNIVERSE_FINITE) {
    Symbol count=require_universe_count(state);Theorem def=opened(count,X,Y);Symbol n=get_thm(def)->f;
    Symbol nat=require_natural(state),less=require_integer_less(state),pre=and(unary(nat,one),unary(nat,n));
    Theorem numbers_t=bool_implications_conjoin(logic_from_truth(boolean.True,natural),logic_from_truth(boolean.True,numeral_prove_natural(np,n)));
    Symbol comparison=term(less,one,n),member=set_in(one,n);
    Theorem law=formula_fact(arithmetic_challenge("int-less-natural"),require_arithmetic_theorem,one,n,term(boolean.Impl,pre,eq_value(comparison,member)));
    Theorem equal=bool_implication_transitive(numbers_t,proof_as_application(law,boolean.Impl,pre,eq_value(comparison,member)));
    Theorem inside=logic_eq_rewrite(logic_from_truth(boolean.True,numeral_prove_less(np,one,n)),equal);
    inside=logic_rewrite(inside,proof_congruence(sets.In,proof_refl(one),proof_symm(def)));
    law=universe_fact("univ-domain",one,one,eq_value(defined,set_in(one,count)));
    result=logic_eq_rewrite(inside,logic_eq_symmetry(logic_from_truth(boolean.True,law)));
  } else {
    Theorem premise=logic_from_truth(boolean.True,natural);
    if(kind==UNIVERSE_ALL)premise=natural_ordinal_fact(one,premise);
    Symbol p=unary(kind==UNIVERSE_OMEGA?require_natural(state):require_ordinal(state),one);
    Theorem law=universe_fact("univ-domain",one,one,term(boolean.Impl,p,defined));
    result=bool_implication_transitive(matched(premise,p),proof_as_application(law,boolean.Impl,p,defined));
  }
  numeral_prover_end(np);return logic_close(result);
}

static Symbol closure_formula(unsigned kind,Symbol u,Symbol parameter) {
  if(!kind)return unary(sets.IsTransitiveSet,u);
  if(kind==3)return term(boolean.Impl,set_in(parameter,u),set_in(set_powerset(parameter),u));
  Symbol a=unary(boolean.P0,parameter),b=unary(boolean.P1,parameter),premise=and(set_in(a,u),set_in(b,u));
  Symbol object=term(kind==1?boolean.Pair:sets.Upair,a,b);
  if(kind==4){premise=and(set_in(a,u),quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),set_in(b,ctx_lift(u))));object=set_iunion(a,b);}
  return term(boolean.Impl,premise,set_in(object,u));
}
static Symbol closure_body(unsigned kind,Symbol parameter) {
  if(kind!=4)return closure_formula(kind,context.Bvar0,ctx_lift(parameter));
  Symbol a=ctx_lift(unary(boolean.P0,parameter)),b=ctx_comp(unary(boolean.P1,parameter),ctx_keep(context.Tail)),u=context.Bvar0;
  Symbol premise=and(set_in(a,u),quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),set_in(b,ctx_lift(u))));
  return term(boolean.Impl,premise,set_in(ctx_lift(set_iunion(unary(boolean.P0,parameter),unary(boolean.P1,parameter))),u));
}
static Theorem empty_closure(unsigned kind,Symbol parameter) {
  Symbol goal=closure_formula(kind,boolean.False,parameter);
  if(!kind){
    Theorem law=proof_equation(set_subset_reflexive(boolean.False));
    Theorem change=proof_congruence(sets.Subset,set_bigunion_empty(),proof_refl(boolean.False));
    law=proof_trans(law,proof_symm(change));
    return proof_trans(law,proof_symm(opened(sets.IsTransitiveSet,boolean.False,boolean.False)));
  }
  ThmBody h=*get_thm(theory_node(goal).definition);
  Theorem empty=set_empty(kind==3?parameter:unary(boolean.P0,parameter));
  if(kind!=3){ThmBody p=*get_thm(theory_node(h.x).definition);empty=proof_congruence(boolean.And,empty,proof_refl(p.y));empty=proof_trans(empty,proof_equation(proof_instantiate(boolean.commutative,boolean.False,p.y)));empty=proof_trans(empty,bool_and_false(p.y));}
  Theorem result=proof_congruence(boolean.Impl,empty,proof_refl(h.y));
  return proof_trans(boolean_tautology(get_thm(result)->f,1,&h.y),proof_symm(result));
}
static Theorem transfer_closure(Theorem same,unsigned kind,Symbol parameter) {
  ThmBody eq=*get_thm(theory_node(get_thm(same)->y).definition);
  Theorem t=fol_predicate_congruence(same,closure_body(kind,parameter));
  return matched(t,eq_value(closure_formula(kind,eq.x,parameter),closure_formula(kind,eq.y,parameter)));
}
static Theorem index_closure(unsigned kind) {
  Symbol index=kind?Y:X,parameter=X,u=unary(require_universe_index(state),index),sel=unary(require_selected_universe(state),u),empty=eq_value(u,boolean.False);
  Symbol alternatives=term(boolean.Or,sel,empty);
  Theorem cases=logic_from_truth(boolean.True,universe_fact("univ-selected",index,index,alternatives));
  Symbol g1=and(boolean.True,sel),g2=and(boolean.True,empty);
  Theorem witness=logic_rewrite(logic_extract(g1,sel),opened(require_selected_universe(state),u,u));
  Symbol base=fol_witness(get_thm(witness)->y,true);Theorem parts=fol_exists_eliminate(witness);
  Symbol raw=unary(universes.RawUniv,base);
  Theorem same=matched(logic_and_right(parts),eq_value(raw,u));
  const char *names[]={"transitive","pair","upair","powerset","iunion"};char key[80];snprintf(key,sizeof(key),"axiom.universe.%s",names[kind]);
  Theorem ax=lemma_store_lookup(key,NULL);theory_require(ax!=0,"universe closure axiom");
  Symbol first=(kind==0 || kind==3)?base:parameter,second=kind==3?parameter:base;
  Theorem law=proof_equation(proof_instantiate(ax,first,second));
  law=proof_trans(law,fol_equal(get_thm(law)->f,closure_formula(kind,raw,parameter)));
  Theorem yes=logic_eq_rewrite(logic_from_truth(g1,law),transfer_closure(same,kind,parameter));
  Theorem no=logic_from_truth(g2,empty_closure(kind,parameter));
  no=logic_eq_rewrite(no,logic_eq_symmetry(transfer_closure(logic_extract(g2,empty),kind,parameter)));
  return logic_close(logic_or_cases(cases,yes,no));
}
static Theorem index_transitive(void){return index_closure(0);}
static Theorem index_pair(void){return index_closure(1);}
static Theorem index_upair(void){return index_closure(2);}
static Theorem index_powerset(void){return index_closure(3);}
static Theorem index_iunion(void){return index_closure(4);}
/* Replacement is expressed as indexed union of singleton values. */
static Theorem index_image(void) {
  Symbol a=unary(boolean.P0,X),body=unary(boolean.P1,X),u=unary(require_universe_index(state),Y);
  Symbol every=quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),set_in(body,ctx_lift(u)));
  Symbol g=and(set_in(a,u),every),single=unary(sets.Singleton,body);
  Symbol target=quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),set_in(single,ctx_lift(u)));
  Symbol b=fol_witness(target,false),h=and(g,set_in(b,a)),value=ctx_let(b,body);
  Theorem values=fol_all_eliminate(logic_extract(h,every),b);
  Symbol premise=term(boolean.Impl,set_in(b,a),set_in(value,u));
  values=matched(values,premise);
  Theorem member=logic_apply(values,logic_extract(h,set_in(b,a)));
  Symbol both=and(set_in(value,u),set_in(value,u)),goal=set_in(set_upair(value,value),u);
  Theorem upair=universe_fact("univ-upair",term(boolean.Pair,value,value),Y,term(boolean.Impl,both,goal));
  member=bool_implication_transitive(bool_implications_conjoin(member,member),proof_as_application(upair,boolean.Impl,both,goal));
  Theorem def=proof_congruence(sets.In,opened(sets.Singleton,value,value),proof_refl(u));
  member=logic_rewrite_reverse(matched(member,get_thm(def)->f),def);
  Theorem all=fol_all_intro(target,logic_curry(member));
  Symbol pre=and(set_in(a,u),target),out=set_in(set_iunion(a,single),u);
  Theorem law=universe_fact("univ-iunion",term(boolean.Pair,a,single),Y,term(boolean.Impl,pre,out));
  Theorem result=bool_implication_transitive(bool_implications_conjoin(logic_extract(g,set_in(a,u)),all),proof_as_application(law,boolean.Impl,pre,out));
  def=proof_congruence(sets.In,opened(sets.Image,a,body),proof_refl(u));
  return proof_equation(logic_rewrite_reverse(matched(result,get_thm(def)->f),def));
}
static Theorem indexed_transitivity(Symbol index) {
  Symbol u=unary(require_universe_index(state),index);
  Theorem law=universe_fact("univ-transitive",index,index,unary(sets.IsTransitiveSet,u));
  return proof_trans(law,opened(sets.IsTransitiveSet,u,u));
}
static Theorem index_subset(void) {
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),u=unary(require_universe_index(state),Y);
  Symbol g=and(set_in(b,u),set_subset(a,b)),pre=set_in(b,u),target=set_in(set_powerset(b),u);
  Theorem law=universe_fact("univ-powerset",b,Y,term(boolean.Impl,pre,target));
  Theorem power=bool_implication_transitive(logic_and_left(logic_assume(g)),proof_as_application(law,boolean.Impl,pre,target));
  Theorem member=logic_rewrite(logic_and_right(logic_assume(g)),set_powerset_membership(a,b));
  return set_theory_transitive_member(u,set_powerset(b),a,logic_from_truth(g,indexed_transitivity(Y)),power,member);
}
static Theorem index_bigunion(void) {
  Symbol a=X,u=unary(require_universe_index(state),Y),g=set_in(a,u);
  Symbol every=quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),set_in(context.Bvar0,ctx_lift(u)));
  Symbol b=fol_witness(every,false),h=and(g,set_in(b,a));
  Theorem member=set_theory_transitive_member(u,a,b,logic_from_truth(h,indexed_transitivity(Y)),logic_extract(h,g),logic_extract(h,set_in(b,a)));
  Theorem all=fol_all_intro(every,logic_curry(member));
  Symbol pre=and(g,every),target=set_in(set_iunion(a,context.Bvar0),u);
  Theorem law=universe_fact("univ-iunion",term(boolean.Pair,a,context.Bvar0),Y,term(boolean.Impl,pre,target));
  Theorem result=bool_implication_transitive(bool_implications_conjoin(logic_assume(g),all),proof_as_application(law,boolean.Impl,pre,target));
  Theorem def=proof_congruence(sets.In,opened(sets.Bigunion,a,a),proof_refl(u));
  return logic_rewrite_reverse(matched(result,get_thm(def)->f),def);
}
static Theorem index_union(void) {
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),u=unary(require_universe_index(state),Y),p=set_upair(a,b);
  Symbol g=and(set_in(a,u),set_in(b,u)),goal=set_in(p,u);
  Theorem law=universe_fact("univ-upair",X,Y,term(boolean.Impl,g,goal));
  Theorem pair=proof_as_application(law,boolean.Impl,g,goal);
  Symbol result=set_in(set_bigunion(p),u);
  law=universe_fact("univ-bigunion",p,Y,term(boolean.Impl,goal,result));
  Theorem t=bool_implication_transitive(pair,proof_as_application(law,boolean.Impl,goal,result));
  Theorem def=proof_congruence(sets.In,opened(sets.Union2,a,b),proof_refl(u));
  return logic_rewrite_reverse(matched(t,get_thm(def)->f),def);
}
static Theorem index_context(void){Symbol op=require_universe_index(state);return eq_introduce(fol_fold_context(op,X,X,Y));}

typedef Theorem (*Derivation)(void);
static Derivation derivation(const char *name) {
  if(!strcmp(name,"univ-ordinal-subset"))return index_ordinal_subset;
  if(!strcmp(name,"univ-rank-cover"))return index_rank_cover;
  if(!strcmp(name,"univ-graph-cardinality"))return index_graph_cardinality;
  if(!strcmp(name,"univ-exhaustion-bound"))return index_exhaustion_bound;
  if(!strcmp(name,"univ-domain"))return index_domain;
  if(!strcmp(name,"univ-one-defined"))return index_one_defined;
  if(!strcmp(name,"raw-universe-image-cardinality"))return raw_image_cardinality;
  if(!strcmp(name,"selected-set-membership"))return selected_set_membership;
  if(!strcmp(name,"selected-set-cardinality"))return selected_set_cardinality;
  if(!strcmp(name,"univ-injective"))return index_injective;
  if(!strcmp(name,"univ-graph-injective"))return index_graph_injective;
  if(!strcmp(name,"univ-exhaustion"))return index_exhaustion;
  if(!strcmp(name,"univ-prefix-cardinality"))return index_prefix_cardinality;
  if(!strcmp(name,"univ-order"))return index_order;
  if(!strcmp(name,"selected-linearity"))return selected_linearity;
  if(!strcmp(name,"univ-nonempty"))return index_nonempty;
  if(!strcmp(name,"univ-transitive"))return index_transitive;
  if(!strcmp(name,"univ-pair"))return index_pair;
  if(!strcmp(name,"univ-upair"))return index_upair;
  if(!strcmp(name,"univ-powerset"))return index_powerset;
  if(!strcmp(name,"univ-iunion"))return index_iunion;
  if(!strcmp(name,"univ-image"))return index_image;
  if(!strcmp(name,"univ-subset"))return index_subset;
  if(!strcmp(name,"univ-bigunion"))return index_bigunion;
  if(!strcmp(name,"univ-union2"))return index_union;
  if(!strcmp(name,"univ-context"))return index_context;
  if(!strcmp(name,"univ-next-specification"))return next_specification;
  if(!strcmp(name,"univ-next-availability"))return next_availability;
  if(!strcmp(name,"univ-next-selected"))return next_selected;
  if(!strcmp(name,"univ-selected"))return index_selected;
  if(!strcmp(name,"selected-nonempty"))return selected_nonempty;
  if(!strcmp(name,"univ-zero-nonempty"))return zero_nonempty;
  if(!strcmp(name,"univ-recursion"))return index_recursion;
  if(!strcmp(name,"ubd0-cardinality"))return double_cardinality;
  if(!strcmp(name,"ubd1-cardinality"))return odd_cardinality;
  if(!strcmp(name,"universe-base-cardinality"))return finite_base_cardinality;
  return NULL;
}
bool universe_proof_available(const DefinitionChallenge *c){return c && derivation(c->name);}
typedef struct {DefinitionState *state;const DefinitionChallenge *c;Symbol symbol;} Request;
static Theorem build(void *data) {
  unsigned export_previous=proof_export_profile_scope(1);
  Request *r=data;DefinitionState *previous=state;state=r->state;
  static bool prepared;if(!prepared){
    UniverseDomain d=definition_universe_domain(state);
    if(!universes.RawUniv)prover_load_universes(d.kind==UNIVERSE_FINITE?d.decimal:d.kind==UNIVERSE_OMEGA?"w":"V");
    definition_universe_domain_free(&d);axioms_prove_metadata();
    theory_unary(universes.RawUniv,universes.unary);prepared=true;
  }
  if(!strcmp(r->c->name,"univ-one-defined"))require_universe_theorem(state,universe_challenge("univ-domain"));
  bool arithmetic=!strncmp(r->c->name,"ubd",3) || !strcmp(r->c->name,"universe-base-cardinality");
  bool owns_numbers=arithmetic && numbers==NULL;
  if(owns_numbers)numbers=numeral_prover_begin(state);
  if(!strcmp(r->c->name,"ubd0-cardinality")) {
    require_cardinal_theorem(state,cardinal_challenge("finite-product"));
    require_cardinal_theorem(state,cardinal_challenge("natural-cardinal"));
    require_cardinal_theorem(state,cardinal_challenge("cardinality-fixed"));
    numeral_prover_prepare(numbers);
  }
  if(!strcmp(r->c->name,"ubd1-cardinality")) {
    require_universe_theorem(state,universe_challenge("ubd0-cardinality"));
    require_cardinal_theorem(state,cardinal_challenge("finite-insert"));
    require_set_theory_theorem(state,set_theory_challenge("membership-irreflexive"));
  }
  if(!strcmp(r->c->name,"universe-base-cardinality")) {
    UniverseDomain d=definition_universe_domain(state);
    bool nonzero=d.bit_count!=0;definition_universe_domain_free(&d);
    if(nonzero){
      require_universe_theorem(state,universe_challenge("ubd0-cardinality"));
      require_universe_theorem(state,universe_challenge("ubd1-cardinality"));
      numeral_prover_prepare(numbers);
    }
    require_cardinal_theorem(state,cardinal_challenge("cardinality-empty"));
    require_cardinal_theorem(state,cardinal_challenge("finite-empty"));
  }
  if(!strcmp(r->c->name,"univ-zero-nonempty")){
    require_universe_theorem(state,universe_challenge("univ-recursion"));
    require_universe_theorem(state,universe_challenge("univ-next-specification"));
    require_universe_theorem(state,universe_challenge("selected-nonempty"));
  }
  if(!strcmp(r->c->name,"univ-recursion"))
    require_set_theory_theorem(state,set_theory_challenge("membership-recursion"));
  if(!strcmp(r->c->name,"univ-next-selected"))require_universe_theorem(state,universe_challenge("univ-next-specification"));
  if(!strcmp(r->c->name,"univ-next-specification"))require_set_theory_theorem(state,set_theory_challenge("membership-minimum"));
  if(!strcmp(r->c->name,"univ-next-availability")){require_universe_theorem(state,universe_challenge("univ-next-specification"));require_universe_theorem(state,universe_challenge("selected-nonempty"));}
  if(!strcmp(r->c->name,"univ-selected")){
    require_universe_theorem(state,universe_challenge("univ-next-selected"));
    require_universe_theorem(state,universe_challenge("univ-recursion"));
  }
  if(!strcmp(r->c->name,"selected-linearity"))require_rank_theorem(state,rank_challenge("universe-linearity"));
  if(!strcmp(r->c->name,"univ-nonempty"))require_universe_theorem(state,universe_challenge("selected-nonempty"));
  if(!strcmp(r->c->name,"univ-order")){
    const char *deps[]={"univ-next-availability","univ-next-specification","univ-recursion","selected-linearity","selected-nonempty"};
    for(size_t i=0;i<5;++i)require_universe_theorem(state,universe_challenge(deps[i]));
    require_set_theory_theorem(state,set_theory_challenge("ordinal-member"));
    require_set_theory_theorem(state,set_theory_challenge("ordinal-subset-order"));
  }
  if(!strcmp(r->c->name,"univ-injective")){
    require_universe_theorem(state,universe_challenge("univ-order"));
    require_set_theory_theorem(state,set_theory_challenge("ordinal-comparison"));
    require_set_theory_theorem(state,set_theory_challenge("membership-irreflexive"));
  }
  if(!strcmp(r->c->name,"univ-graph-injective"))require_universe_theorem(state,universe_challenge("univ-injective"));
  if(!strcmp(r->c->name,"univ-domain")){
    UniverseDomain d=definition_universe_domain(state);bool finite=d.kind==UNIVERSE_FINITE,omega=d.kind==UNIVERSE_OMEGA,zero=finite && d.bit_count==0;definition_universe_domain_free(&d);
    if(!zero){
      require_universe_theorem(state,universe_challenge("univ-exhaustion"));
      require_universe_theorem(state,universe_challenge("univ-selected"));
      require_set_theory_theorem(state,set_theory_challenge("membership-irreflexive"));
    }
    fol_prove_unary(universes.IsUnivBase);
    if(omega){
      require_universe_theorem(state,universe_challenge("univ-exhaustion-bound"));
      require_universe_theorem(state,universe_challenge("raw-universe-image-cardinality"));
      require_rank_theorem(state,rank_challenge("universe-naturals"));
      require_set_theory_theorem(state,set_theory_challenge("nat-induction"));
    }
    if(finite && !zero){
      const char *deps[]={"selected-set-cardinality","selected-set-membership","univ-exhaustion-bound","univ-order"};
      for(size_t i=0;i<4;++i)require_universe_theorem(state,universe_challenge(deps[i]));
      require_set_theory_theorem(state,set_theory_challenge("nat-induction"));
      require_set_theory_theorem(state,set_theory_challenge("ordinal-comparison"));
    }
  }
  if(!strcmp(r->c->name,"raw-universe-image-cardinality"))require_cardinal_theorem(state,cardinal_challenge("cardinality-invariant"));
  if(!strcmp(r->c->name,"selected-set-cardinality")){
    require_universe_theorem(state,universe_challenge("raw-universe-image-cardinality"));
    require_universe_theorem(state,universe_challenge("universe-base-cardinality"));
  }
  if(!strcmp(r->c->name,"univ-prefix-cardinality"))require_universe_theorem(state,universe_challenge("univ-graph-cardinality"));
  if(!strcmp(r->c->name,"univ-exhaustion-bound")){
    require_universe_theorem(state,universe_challenge("univ-graph-cardinality"));
    require_universe_theorem(state,universe_challenge("univ-exhaustion"));
    require_cardinal_theorem(state,cardinal_challenge("finite-subset-cardinality"));
    require_cardinal_theorem(state,cardinal_challenge("natural-cardinality"));
  }
  if(!strcmp(r->c->name,"univ-graph-cardinality")){
    require_universe_theorem(state,universe_challenge("univ-graph-injective"));
    require_cardinal_theorem(state,cardinal_challenge("cardinality-invariant"));
  }
  if(!strcmp(r->c->name,"univ-exhaustion")){
    require_universe_theorem(state,universe_challenge("univ-next-availability"));
    require_universe_theorem(state,universe_challenge("univ-recursion"));
  }
  if(!strcmp(r->c->name,"univ-ordinal-subset")) {
    const char *deps[]={"univ-domain","univ-order","univ-transitive","univ-powerset"};
    for(size_t i=0;i<4;++i)require_universe_theorem(state,universe_challenge(deps[i]));
    require_set_theory_theorem(state,set_theory_challenge("membership-induction"));
  }
  if(!strcmp(r->c->name,"univ-rank-cover")) {
    require_universe_theorem(state,universe_challenge("univ-ordinal-subset"));
    require_rank_theorem(state,rank_challenge("universe-rank-membership"));
    require_set_theory_theorem(state,set_theory_challenge("ordinal-successor"));
  }
  if(!strcmp(r->c->name,"univ-subset") || !strcmp(r->c->name,"univ-bigunion")){
    require_universe_theorem(state,universe_challenge("univ-transitive"));
    require_universe_theorem(state,universe_challenge(!strcmp(r->c->name,"univ-subset")?"univ-powerset":"univ-iunion"));
  }
  if(!strcmp(r->c->name,"univ-union2")){
    require_universe_theorem(state,universe_challenge("univ-upair"));
    require_universe_theorem(state,universe_challenge("univ-bigunion"));
  }
  if(!strcmp(r->c->name,"univ-image")){
    require_universe_theorem(state,universe_challenge("univ-upair"));
    require_universe_theorem(state,universe_challenge("univ-iunion"));
  }
  bool closure=!strcmp(r->c->name,"univ-transitive") || !strcmp(r->c->name,"univ-pair") || !strcmp(r->c->name,"univ-upair") || !strcmp(r->c->name,"univ-powerset") || !strcmp(r->c->name,"univ-iunion");
  if(closure){require_universe_theorem(state,universe_challenge("univ-selected"));set_bigunion_empty();}
  FolFold selected_fold;fol_fold_begin(&selected_fold,require_selected_universe(state));
  FolFold folds[7];
  if(arithmetic){
    Symbol ops[]={require_cardinality(state),require_finite(state),require_natural(state),require_integer_mul(state),require_integer_add(state),require_integer_successor(state),require_successor(state)};
    for(size_t i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  }
  FolFold index_folds[3];bool indexing=!strcmp(r->c->name,"univ-subset") || !strcmp(r->c->name,"univ-bigunion") || !strcmp(r->c->name,"univ-union2") || !strcmp(r->c->name,"univ-image") || !strcmp(r->c->name,"univ-zero-nonempty") || !strcmp(r->c->name,"univ-recursion") || !strcmp(r->c->name,"univ-selected") || closure || !strcmp(r->c->name,"univ-context") || !strcmp(r->c->name,"univ-nonempty") || !strcmp(r->c->name,"univ-order") || !strcmp(r->c->name,"univ-injective") || !strcmp(r->c->name,"univ-graph-injective") || !strcmp(r->c->name,"univ-exhaustion") || !strcmp(r->c->name,"univ-prefix-cardinality") || !strcmp(r->c->name,"univ-domain") || !strcmp(r->c->name,"univ-graph-cardinality") || !strcmp(r->c->name,"univ-exhaustion-bound") || !strcmp(r->c->name,"univ-ordinal-subset") || !strcmp(r->c->name,"univ-rank-cover");
  if(indexing){
    Symbol index_ops[]={require_universe_index(state),require_universe_next(state),require_membership_recursion(state)};
    for(size_t i=0;i<3;++i){proof_recipes_add_constructor(index_ops[i]);fol_fold_binder_begin(index_folds+i,index_ops[i],i==2?2:0);}
  }
  proof_export_profile_scope(export_previous);
  proof_profile_enter(r->c->name);
  Theorem t=proof_equation(derivation(r->c->name)()),statement=opened(r->symbol,X,Y);
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(statement)->f));t=proof_trans(t,proof_symm(statement));
  proof_profile_leave();if(indexing)for(size_t i=3;i--;)fol_fold_end(index_folds+i);
  if(arithmetic)for(size_t i=7;i--;)fol_fold_end(folds+i);
  fol_fold_end(&selected_fold);
  if(owns_numbers){numeral_prover_end(numbers);numbers=NULL;}
  state=previous;return t;
}
Theorem require_universe_theorem(DefinitionState *s,const DefinitionChallenge *c) {
  theory_require(universe_proof_available(c),"universe indexing proof is not implemented yet");
  Request r={s,c,definition_require(s,&c->recipe)};char key[160];int n=snprintf(key,sizeof(key),"theorem.universes.%s.v%d",c->name,!strcmp(c->name,"ubd1-cardinality")?2:1);
  theory_require(n>0 && (size_t)n<sizeof(key),"universe theorem key");
  return lemma_require(key,(ThmBody){boolean.True,r.symbol,X,Y},build,&r);
}

#include "universe-closure.inc"
