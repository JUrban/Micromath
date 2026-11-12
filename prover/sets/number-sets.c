#include "number-sets.h"
#include "definitions/arithmetic.h"
#include "definitions/rationals.h"
#include "prover/sets/universe-index.h"
#include "prover/sets/ranks.h"
#include "prover/sets/theorems.h"
#include "prover/core/setup.h"
#include "prover/core/lemma-store.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include "prover/logic/ite-rewrite.h"
static DefinitionState *state;
static Symbol and(Symbol a,Symbol b){return term(boolean.And,a,b);}
static Symbol not(Symbol a){return unary(boolean.Not,a);}
static Theorem opened(Symbol f,Symbol x,Symbol y) {
  ScratchMark mark=theory_scratch_mark();Theorem def=theory_node(f).definition;
  theory_require(def!=0,"number-set definition");ThmBody d=*get_thm(def);
  Theorem a=proof_template_substitute(d.x,x,y),b=d.x==d.y?a:proof_template_substitute(d.y,x,y);
  Theorem app=proof_app(d.f,get_thm(a)->out,get_thm(b)->out),result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(def,a,b,app,result),"number-set definition expansion");
  return theory_scratch_return(mark,proof_equation_symm(result));
}
static Theorem matched(Theorem t,Symbol target){return get_thm(t)->y==target?t:logic_rewrite(t,fol_equal(get_thm(t)->y,target));}
typedef Theorem (*Loader)(DefinitionState *,const DefinitionChallenge *);
static Theorem fact(const DefinitionChallenge *c,Loader loader,Symbol x,Symbol y) {
  Theorem t=proof_equation(loader(state,c));
  t=proof_template_instantiate(t,x,y);
  Symbol symbol=definition_require(state,&c->recipe);
  Theorem target=opened(symbol,x,y);
  return proof_trans(t,fol_equal(get_thm(t)->f,get_thm(target)->f));
}
static Theorem universe(const char *name,Symbol x,Symbol y){return fact(universe_challenge(name),require_universe_theorem,x,y);}
static Theorem natural_inside(Symbol a,Theorem number) {
  Symbol u=definition_universe_zero(state),selected=require_selected_universe(state),guard=get_thm(number)->x;
  Theorem nonempty=universe("univ-zero-nonempty",X,Y);
  Theorem cases=logic_from_truth(guard,universe("univ-selected",boolean.False,boolean.False));
  Symbol sel=unary(selected,u),empty=eq_value(u,boolean.False),yes=and(guard,sel),no=and(guard,empty);
  Theorem chosen=logic_or_cases(cases,logic_extract(yes,sel),logic_contradiction(logic_extract(no,empty),logic_from_truth(no,nonempty),sel));
  Theorem origin=logic_rewrite(chosen,opened(selected,u,u));
  Symbol b=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
  Symbol raw=unary(definition_symbol(state,"universe.RawUniv"),b);
  Theorem same=matched(logic_and_right(origin),eq_value(raw,u));
  Theorem change=logic_eq_argument(equality_axioms.Eq,same,boolean.False,false);
  change=logic_eq_congruence(boolean.Not,change,change);
  Theorem raw_nonempty=logic_eq_rewrite(logic_from_truth(guard,nonempty),logic_eq_symmetry(change));
  Theorem law=fact(rank_challenge("universe-naturals"),require_rank_theorem,a,b);
  Symbol pre=and(unary(require_natural(state),a),not(eq_value(raw,boolean.False))),goal=set_in(a,raw);
  law=proof_trans(law,fol_equal(get_thm(law)->f,term(boolean.Impl,pre,goal)));
  Theorem inside=bool_implication_transitive(matched(bool_implications_conjoin(number,raw_nonempty),pre),proof_as_application(law,boolean.Impl,pre,goal));
  return logic_eq_rewrite(inside,logic_eq_argument(sets.In,same,a,true));
}
static Theorem carrier_member(Symbol carrier,Symbol predicate,Symbol a,Theorem typed,Theorem law) {
  law=proof_equation(proof_template_instantiate(law,a,a));
  Theorem member=logic_rewrite_reverse(matched(typed,get_thm(law)->f),law);
  Theorem def=proof_congruence(sets.In,proof_refl(a),opened(carrier,X,Y));
  member=logic_rewrite(member,def);
  Symbol u=definition_universe_zero(state),body=unary(predicate,context.Bvar0);
  member=logic_rewrite(member,set_select_membership(a,u,body));
  return logic_and_left(member);
}
static Theorem nat_inside(Symbol a,Theorem n) {
  return carrier_member(require_natural_set(state),require_natural(state),a,n,number_set_natural_membership(state));
}
static Theorem int_inside(Symbol a,Theorem n) {
  return carrier_member(require_integer_set(state),require_integer(state),a,n,number_set_integer_membership(state));
}
static Theorem upair_inside(Symbol a,Symbol b,Theorem ma,Theorem mb) {
  Symbol u=definition_universe_zero(state);
  Theorem law=universe("univ-upair",term(boolean.Pair,a,b),boolean.False);
  Symbol pre=and(set_in(a,u),set_in(b,u)),goal=set_in(set_upair(a,b),u);
  law=proof_trans(law,fol_equal(get_thm(law)->f,term(boolean.Impl,pre,goal)));
  return bool_implication_transitive(bool_implications_conjoin(ma,mb),proof_as_application(law,boolean.Impl,pre,goal));
}
static Theorem singleton_inside(Symbol a,Theorem ma) {
  Theorem t=upair_inside(a,a,ma,ma);
  Theorem def=proof_congruence(sets.In,opened(sets.Singleton,a,a),proof_refl(definition_universe_zero(state)));
  return logic_rewrite_reverse(matched(t,get_thm(def)->f),def);
}
static Theorem integer_inside(Symbol a,Theorem integer) {
  Symbol op=require_integer(state),nat=require_natural(state),guard=get_thm(integer)->x;
  Theorem def=opened(op,a,a),parts=logic_rewrite(integer,def);
  ThmBody d=*get_thm(theory_node(get_thm(def)->f).definition);
  Symbol yes=and(guard,d.x),no=and(guard,d.y);
  Theorem first=nat_inside(a,matched(logic_extract(yes,d.x),unary(nat,a)));
  Theorem rest=logic_extract(no,d.y);
  Symbol n=set_bigunion(a);
  Theorem natural=matched(logic_and_left(rest),unary(nat,n));
  Theorem same=matched(logic_and_right(logic_and_right(rest)),eq_value(a,set_singleton(n)));
  Theorem inside=singleton_inside(n,nat_inside(n,natural));
  Theorem change=logic_eq_argument(sets.In,logic_eq_symmetry(same),definition_universe_zero(state),false);
  Theorem second=logic_eq_rewrite(inside,change);
  return logic_or_cases(parts,first,second);
}
static Theorem rational_inside(Symbol a,Theorem rational) {
  Symbol rat=require_rational(state),valid=require_rational_pair_valid(state),num=require_rational_numerator(state),den=require_rational_denominator(state);
  Symbol n=unary(num,a),d=unary(den,a),code=require_rational_pair(state),guard=get_thm(rational)->x,u=definition_universe_zero(state);
  Theorem parts=logic_and_left(logic_rewrite(rational,opened(rat,a,a)));
  parts=logic_rewrite(matched(parts,unary(valid,a)),opened(valid,a,a));
  Theorem mn=int_inside(n,logic_and_left(parts));
  Theorem rest=logic_and_right(parts),positive=logic_and_left(rest),same=logic_and_right(rest);
  Theorem natural=logic_and_left(logic_rewrite(positive,opened(require_positive_natural(state),d,d)));
  Theorem md=nat_inside(d,natural);
  Symbol k=require_kuratowski_pair(state),pair=term(k,n,d);
  Theorem mp=upair_inside(set_singleton(n),set_upair(n,d),singleton_inside(n,mn),upair_inside(n,d,mn,md));
  Theorem kdef=proof_congruence(sets.In,opened(k,n,d),proof_refl(u));
  mp=logic_rewrite_reverse(matched(mp,get_thm(kdef)->f),kdef);
  /* The representation selects either its numerator or its Kuratowski pair.
   * Branch equality suffices; denominator-one arithmetic is unnecessary. */
  Symbol c=eq_value(d,boolean.True),selected=ite(c,n,pair);
  Theorem choices=logic_from_truth(guard,proof_equation(eq_ite_branches(c,n,pair)));
  Symbol e1=eq_value(selected,n),e2=eq_value(selected,pair),g1=and(guard,e1),g2=and(guard,e2);
  Theorem first=logic_eq_rewrite(logic_weaken(g1,mn),logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(g1,e1)),u,false));
  Theorem second=logic_eq_rewrite(logic_weaken(g2,mp),logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(g2,e2)),u,false));
  Theorem inside=logic_or_cases(choices,first,second);
  Theorem def=proof_congruence(sets.In,opened(code,n,d),proof_refl(u));
  inside=logic_rewrite_reverse(matched(inside,get_thm(def)->f),def);
  same=matched(same,eq_value(a,term(code,n,d)));
  return logic_eq_rewrite(inside,logic_eq_argument(sets.In,logic_eq_symmetry(same),u,false));
}
typedef Symbol (*Getter)(DefinitionState *);
typedef Theorem (*Containment)(Symbol,Theorem);
typedef struct {DefinitionState *state;Getter carrier,predicate;Containment inside;} Request;
static Theorem build(void *data) {
  Request *r=data;DefinitionState *previous=state;state=r->state;
  Symbol carrier=r->carrier(state),predicate=r->predicate(state),u=definition_universe_zero(state);
  /* The named predicates retain their already proved context laws. */
  fol_prove_constant(carrier);FolFold fold;fol_fold_begin(&fold,predicate);
  Symbol p=unary(predicate,X),body=unary(predicate,context.Bvar0);
  Theorem t=proof_congruence(sets.In,proof_refl(X),opened(carrier,X,Y));
  t=proof_trans(t,set_select_membership(X,u,body));
  t=proof_trans(t,proof_congruence(boolean.And,proof_refl(set_in(X,u)),fol_evaluate(X,body)));
  Theorem reverse=bool_implications_conjoin(r->inside(X,logic_assume(p)),logic_assume(p));
  Theorem forward=logic_and_right(logic_assume(and(set_in(X,u),p)));
  t=proof_trans(t,bool_implies_antisymm(forward,reverse));
  fol_fold_end(&fold);state=previous;return proof_equation(t);
}
static Theorem membership(DefinitionState *s,const char *key,Getter carrier,Getter predicate,Containment inside) {
  Request r={s,carrier,predicate,inside};Symbol a=carrier(s),p=predicate(s);
  fol_prove_unary(p);
  return lemma_require(key,(ThmBody){set_in(X,a),unary(p,X),X,Y},build,&r);
}
Theorem number_set_natural_membership(DefinitionState *s){return membership(s,"lemma.number-sets.natural-membership.v1",require_natural_set,require_natural,natural_inside);}
Theorem number_set_integer_membership(DefinitionState *s){return membership(s,"lemma.number-sets.integer-membership.v1",require_integer_set,require_integer,integer_inside);}
Theorem number_set_rational_membership(DefinitionState *s){return membership(s,"lemma.number-sets.rational-membership.v1",require_rational_set,require_rational,rational_inside);}
