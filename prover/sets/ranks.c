#include <string.h>
#include "prover/logic/boolean-prover.h"
#include "ranks.h"
#include "prover/sets/theorems.h"
#include "prover/sets/algebra.h"
#include "prover/sets/graphs.h"
#include "prover/core/setup.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include "definitions/auxiliary.h"
static DefinitionState *state;
static Symbol and(Symbol a,Symbol b){return term(boolean.And,a,b);}
static Symbol transitive(Symbol a){return set_subset(set_bigunion(a),a);}
static Symbol O(Symbol a){return and(transitive(a),quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),transitive(context.Bvar0)));}
static Theorem opened(Symbol f,Symbol x,Symbol y) {
  ScratchMark mark=theory_scratch_mark();Theorem def=theory_node(f).definition;
  theory_require(def!=0,"rank definition");ThmBody d=*get_thm(def);
  Theorem a=proof_template_substitute(d.x,x,y),b=d.x==d.y?a:proof_template_substitute(d.y,x,y);
  Theorem applied=proof_app(d.f,get_thm(a)->out,get_thm(b)->out),result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(def,a,b,applied,result),"rank definition expansion");
  return theory_scratch_return(mark,proof_equation_symm(result));
}
static Theorem matched(Theorem t,Symbol target) {
  return get_thm(t)->y==target?t:logic_rewrite(t,fol_equal(get_thm(t)->y,target));
}
static Theorem apply(Theorem law,Theorem argument) {
  ThmBody h=*get_thm(theory_node(get_thm(law)->y).definition);
  theory_require(h.f==boolean.Impl,"rank guarded implication");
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
static Theorem union_membership(Symbol x,Symbol a) {
  return proof_trans(proof_congruence(sets.In,proof_refl(x),set_definition(sets.Bigunion,a,a)),set_iunion_membership(x,a,context.Bvar0));
}
static Theorem ordinal_part(void) {
  Symbol part=require_ordinal_part(state),s=unary(part,X),predicate=O(context.Bvar0),guard=transitive(X);
  Symbol selected=set_select(X,predicate);
  Symbol z=set_subset_witness(set_bigunion(selected),selected),local=and(guard,set_in(z,set_bigunion(selected)));
  Theorem ex=logic_rewrite(logic_extract(local,set_in(z,set_bigunion(selected))),union_membership(z,selected));
  Symbol y=fol_witness(get_thm(ex)->y,true);Theorem yp=fol_exists_eliminate(ex);
  Theorem in_y=logic_and_left(yp);
  Theorem parts=logic_rewrite(in_y,select_equation(y,X,predicate));parts=matched(parts,and(set_in(y,X),O(y)));
  Theorem in_x=set_theory_transitive_member(X,y,z,logic_extract(local,guard),logic_and_left(parts),logic_and_right(yp));
  Symbol prem=and(O(y),set_in(z,y));
  Theorem oz=bool_implication_transitive(bool_implications_conjoin(logic_and_right(parts),logic_and_right(yp)),proof_as_application(set_fact("ordinal-member",y,z,term(boolean.Impl,prem,O(z))),boolean.Impl,prem,O(z)));
  Theorem member=rewrite_back(bool_implications_conjoin(in_x,oz),select_equation(z,X,predicate));
  Theorem trans=set_subset_intro(set_bigunion(selected),selected,logic_curry(member));
  Symbol target=quant_all_implies(set_in(context.Bvar0,ctx_lift(selected)),transitive(context.Bvar0));
  z=fol_witness(target,false);local=and(guard,set_in(z,selected));
  parts=logic_rewrite(logic_extract(local,set_in(z,selected)),select_equation(z,X,predicate));parts=matched(parts,and(set_in(z,X),O(z)));
  Theorem each=fol_all_intro(target,logic_curry(logic_and_left(logic_and_right(parts))));
  Theorem result=bool_implications_conjoin(trans,each);
  return matched(result,O(s));
}
static Theorem recursion_formula(bool hierarchy) {
  Symbol op=hierarchy?require_hierarchy(state):require_rank(state);
  Symbol step=hierarchy?require_hierarchy_step(state):require_rank_step(state);
  Symbol outer=hierarchy?sets.Powerset:require_successor(state);
  Symbol body=unary(step,unary(boolean.P1,context.Bvar0));
  Symbol challenge=definition_require(state,&set_theory_challenge("membership-recursion")->recipe);
  Theorem t=proof_equation(proof_instantiate(require_set_theory_theorem(state,set_theory_challenge("membership-recursion")),X,body));
  t=proof_trans(t,opened(challenge,X,body));
  ThmBody eq=*get_thm(theory_node(get_thm(t)->f).definition),rhs=*get_thm(theory_node(eq.y).definition);
  theory_require(rhs.f==context.Let,"rank recursion let");
  t=proof_trans(t,proof_congruence(equality_axioms.Eq,proof_refl(eq.x),fol_value(rhs.x,rhs.y)));
  Symbol values=unary(op,context.Bvar0),graphbody=term(boolean.Pair,context.Bvar0,values),graph=set_image(X,graphbody);
  Theorem graph_open=proof_congruence(sets.Image,proof_refl(X),proof_congruence(boolean.Pair,proof_refl(context.Bvar0),opened(op,context.Bvar0,context.Bvar0)));
  Theorem expansion=proof_congruence(equality_axioms.Eq,opened(op,X,X),proof_congruence(step,graph_open,graph_open));
  t=proof_trans(proof_trans(t,fol_equal(get_thm(t)->f,get_thm(expansion)->f)),proof_symm(expansion));
  Theorem rhs_open=opened(step,graph,graph);
  Symbol map=unary(outer,unary(boolean.P1,context.Bvar0));
  Theorem composed=set_image_composition(X,graphbody,map);
  rhs_open=proof_trans(rhs_open,fol_equal(get_thm(rhs_open)->f,set_bigunion(get_thm(composed)->out)));
  rhs_open=proof_trans(rhs_open,proof_diagonal_congruence(sets.Bigunion,composed));
  Symbol target=set_bigunion(set_image(X,unary(outer,values)));
  rhs_open=proof_trans(rhs_open,fol_equal(get_thm(rhs_open)->f,target));
  return proof_trans(t,proof_congruence(equality_axioms.Eq,proof_refl(unary(op,X)),rhs_open));
}
static Theorem rank_recursion(void){return recursion_formula(false);}
static Theorem hierarchy_recursion(void){return recursion_formula(true);}
static Theorem recursion_empty(bool hierarchy) {
  const char *name=hierarchy?"hierarchy-recursion":"rank-recursion";
  Symbol op=hierarchy?require_hierarchy(state):require_rank(state),outer=hierarchy?sets.Powerset:require_successor(state);
  Symbol body=unary(outer,unary(op,context.Bvar0)),rhs=set_bigunion(set_image(boolean.False,body));
  Theorem law=formula_fact(rank_challenge(name),require_rank_theorem,boolean.False,boolean.False,eq_value(unary(op,boolean.False),rhs));
  Theorem empty=proof_diagonal_congruence(sets.Bigunion,set_image_empty(body));
  /* Empty indexed union follows directly from its membership theorem. */
  Theorem zero=set_bigunion_empty();
  return proof_trans(law,proof_congruence(equality_axioms.Eq,proof_refl(unary(op,boolean.False)),proof_trans(empty,zero)));
}
static Theorem rank_empty(void){return recursion_empty(false);}
static Theorem hierarchy_empty(void){return recursion_empty(true);}

static Symbol rank_of(Symbol x){return unary(require_rank(state),x);}
static Symbol all_in(Symbol a,Symbol body){return quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),body);}
static Theorem rank_fact(const char *name,Symbol a,Symbol b,Symbol target) {
  return formula_fact(rank_challenge(name),require_rank_theorem,a,b,target);
}
static Theorem rank_ordinal(void) {
  Symbol predicate=O(rank_of(context.Bvar0));
  Symbol ind=definition_require(state,&set_theory_challenge("membership-induction")->recipe);
  Theorem induction=proof_equation(proof_instantiate(require_set_theory_theorem(state,set_theory_challenge("membership-induction")),predicate,predicate));
  induction=proof_trans(induction,opened(ind,predicate,predicate));
  Theorem progressive_open=opened(require_membership_progressive(state),predicate,predicate);
  Symbol progress=get_thm(progressive_open)->f,all=quant_all(predicate);
  induction=proof_trans(induction,proof_congruence(boolean.Impl,progressive_open,proof_refl(all)));
  Symbol a=fol_witness(progress,false),succ=require_successor(state);
  ThmBody point=*get_thm(theory_node(get_thm(fol_evaluate(a,fol_body(progress,false)))->f).definition);
  theory_require(point.f==boolean.Impl,"rank induction step");
  Symbol guard=point.x;
  Symbol body=unary(succ,rank_of(context.Bvar0)),im=set_image(a,body),u=set_bigunion(im);
  Symbol each=all_in(im,O(context.Bvar0)),w=fol_witness(each,false),local=and(guard,set_in(w,im));
  Theorem ex=logic_rewrite(logic_extract(local,set_in(w,im)),set_image_membership(w,a,body));
  Symbol b=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  parts=matched(parts,and(set_in(b,a),eq_value(w,unary(succ,rank_of(b)))));
  Theorem ob=apply(fol_all_eliminate(logic_extract(local,guard),b),logic_and_left(parts));
  ob=matched(ob,O(rank_of(b)));
  Symbol os=O(unary(succ,rank_of(b)));
  Theorem successor=set_fact("ordinal-successor",rank_of(b),rank_of(b),term(boolean.Impl,O(rank_of(b)),os));
  Theorem ow=bool_implication_transitive(ob,proof_as_application(successor,boolean.Impl,O(rank_of(b)),os));
  Theorem change=fol_predicate_congruence(logic_and_right(parts),O(context.Bvar0));
  change=matched(change,eq_value(O(w),os));
  ow=logic_eq_rewrite(ow,logic_eq_symmetry(change));
  Theorem all_ord=fol_all_intro(each,logic_curry(ow));
  Theorem union_ord=set_fact("ordinal-union",im,im,term(boolean.Impl,each,O(u)));
  Theorem result=bool_implication_transitive(all_ord,proof_as_application(union_ord,boolean.Impl,each,O(u)));
  Theorem rec=logic_from_truth(guard,rank_fact("rank-recursion",a,a,eq_value(rank_of(a),u)));
  Theorem rank_change=matched(fol_predicate_congruence(rec,O(context.Bvar0)),eq_value(O(rank_of(a)),O(u)));
  result=logic_eq_rewrite(result,logic_eq_symmetry(rank_change));
  result=matched(result,point.y);
  Theorem progressive=fol_all_intro(progress,logic_from_truth(boolean.True,proof_equation(result)));
  Theorem proven=apply(logic_from_truth(boolean.True,induction),progressive);
  return logic_close(matched(fol_all_eliminate(proven,X),O(rank_of(X))));
}

static Theorem rank_member(void) {
  Symbol guard=set_in(X,Y),a=rank_of(X),succ=require_successor(state),sa=unary(succ,a);
  Symbol body=unary(succ,rank_of(context.Bvar0)),im=set_image(Y,body),u=set_bigunion(im);
  Theorem image_law=set_image_membership(sa,Y,body);
  Theorem in_image=fol_exists_intro(get_thm(image_law)->f,X,bool_implications_conjoin(logic_assume(guard),logic_from_truth(guard,proof_equation(eq_reflexive(sa)))));
  in_image=logic_rewrite_reverse(in_image,image_law);
  Theorem inside=logic_from_truth(guard,proof_symm(set_singleton_contains(a)));
  inside=logic_or_intro(inside,set_in(a,a),true);
  inside=logic_rewrite_reverse(inside,set_union2_membership(a,a,set_singleton(a)));
  inside=logic_rewrite_reverse(inside,proof_congruence(sets.In,proof_refl(a),opened(succ,a,a)));
  Theorem union_law=union_membership(a,im);
  Theorem member=fol_exists_intro(get_thm(union_law)->f,sa,bool_implications_conjoin(in_image,inside));
  member=logic_rewrite_reverse(member,union_law);
  Theorem rec=logic_from_truth(guard,rank_fact("rank-recursion",Y,Y,eq_value(rank_of(Y),u)));
  Theorem change=logic_eq_argument(sets.In,rec,a,true);
  return logic_eq_rewrite(member,logic_eq_symmetry(change));
}


static Theorem rank_bound(void) {
  Symbol guard=O(Y),sub=set_subset(rank_of(X),Y),all=all_in(X,set_in(rank_of(context.Bvar0),ctx_lift(Y)));
  Symbol b=fol_witness(all,false),local=and(and(guard,sub),set_in(b,X));
  Theorem smaller=rank_fact("rank-member",b,X,term(boolean.Impl,set_in(b,X),set_in(rank_of(b),rank_of(X))));
  Theorem member=bool_implication_transitive(logic_extract(local,set_in(b,X)),proof_as_application(smaller,boolean.Impl,set_in(b,X),set_in(rank_of(b),rank_of(X))));
  member=apply(bool_implication_transitive(logic_extract(local,sub),set_subset_eliminate(rank_of(b),rank_of(X),Y)),member);
  Theorem forward=fol_all_intro(all,logic_curry(member));
  Symbol z=set_subset_witness(rank_of(X),Y);local=and(and(guard,all),set_in(z,rank_of(X)));
  Symbol succ=require_successor(state),body=unary(succ,rank_of(context.Bvar0)),im=set_image(X,body),u=set_bigunion(im);
  Theorem rec=logic_from_truth(local,rank_fact("rank-recursion",X,X,eq_value(rank_of(X),u)));
  member=logic_eq_rewrite(logic_extract(local,set_in(z,rank_of(X))),logic_eq_argument(sets.In,rec,z,true));
  Theorem ex=logic_rewrite(member,union_membership(z,im));
  Symbol a=fol_witness(get_thm(ex)->y,true);Theorem ap=fol_exists_eliminate(ex);
  ex=logic_rewrite(logic_and_left(ap),set_image_membership(a,X,body));
  b=fol_witness(get_thm(ex)->y,true);Theorem bp=fol_exists_eliminate(ex);
  Symbol rb=rank_of(b),sr=unary(succ,rb);
  bp=matched(bp,and(set_in(b,X),eq_value(a,sr)));
  Theorem in_y=apply(fol_all_eliminate(logic_extract(local,all),b),logic_and_left(bp));
  in_y=matched(in_y,set_in(rb,Y));
  Symbol bounds=eq_value(set_subset(sr,Y),set_in(rb,Y));
  Theorem law=set_fact("transitive-successor-subset",rb,Y,term(boolean.Impl,transitive(Y),bounds));
  Theorem subset=bool_implication_transitive(logic_and_left(logic_extract(local,guard)),proof_as_application(law,boolean.Impl,transitive(Y),bounds));
  subset=logic_eq_rewrite(in_y,logic_eq_symmetry(subset));
  member=logic_eq_rewrite(logic_and_right(ap),logic_eq_argument(sets.In,logic_and_right(bp),z,true));
  member=apply(bool_implication_transitive(subset,set_subset_eliminate(z,sr,Y)),member);
  Theorem backward=set_subset_intro(rank_of(X),Y,logic_curry(member));
  return logic_equivalence(logic_curry(forward),logic_curry(backward));
}
static Symbol hierarchy_of(Symbol x){return unary(require_hierarchy(state),x);}
static Symbol hierarchy_property(Symbol a) {
  return quant_all(eq_value(set_in(context.Bvar0,ctx_lift(hierarchy_of(a))),set_in(rank_of(context.Bvar0),ctx_lift(a))));
}
static Theorem ordinal_member_fact(Theorem ordinal,Theorem member,Symbol a,Symbol b) {
  Symbol premise=and(O(a),set_in(b,a));
  Theorem law=set_fact("ordinal-member",a,b,term(boolean.Impl,premise,O(b)));
  return bool_implication_transitive(bool_implications_conjoin(ordinal,member),proof_as_application(law,boolean.Impl,premise,O(b)));
}
/* Specialize the predecessor hypothesis once at its ordinal and once at
 * the set being classified. Both hypotheses keep their original guard. */
static Theorem hierarchy_predecessor(Theorem ih,Theorem ordinal,Theorem member,Symbol a,Symbol b,Symbol x) {
  Theorem ob=ordinal_member_fact(ordinal,member,a,b);
  Theorem earlier=apply(fol_all_eliminate(ih,b),member);
  earlier=matched(earlier,term(boolean.Impl,O(b),hierarchy_property(b)));
  earlier=apply(earlier,ob);
  return matched(fol_all_eliminate(earlier,x),eq_value(set_in(x,hierarchy_of(b)),set_in(rank_of(x),b)));
}
static Theorem hierarchy_membership(void) {
  Symbol predicate=term(boolean.Impl,O(context.Bvar0),hierarchy_property(context.Bvar0));
  Symbol ind=definition_require(state,&set_theory_challenge("membership-induction")->recipe);
  Theorem induction=proof_equation(proof_instantiate(require_set_theory_theorem(state,set_theory_challenge("membership-induction")),predicate,predicate));
  induction=proof_trans(induction,opened(ind,predicate,predicate));
  Theorem progressive_open=opened(require_membership_progressive(state),predicate,predicate);
  Symbol progress=get_thm(progressive_open)->f,all=quant_all(predicate);
  induction=proof_trans(induction,proof_congruence(boolean.Impl,progressive_open,proof_refl(all)));
  Symbol a=fol_witness(progress,false);
  ThmBody step=*get_thm(theory_node(get_thm(fol_evaluate(a,fol_body(progress,false)))->f).definition);
  Symbol ih=step.x,guard=and(ih,O(a)),goal=hierarchy_property(a),x=fol_witness(goal,false),ha=hierarchy_of(a),rx=rank_of(x);
  Symbol left=set_in(x,ha),right=set_in(rx,a),local=and(guard,left);
  Symbol body=unary(sets.Powerset,hierarchy_of(context.Bvar0)),im=set_image(a,body),u=set_bigunion(im);
  Theorem rec=logic_from_truth(local,rank_fact("hierarchy-recursion",a,a,eq_value(ha,u)));
  Theorem member=logic_eq_rewrite(logic_extract(local,left),logic_eq_argument(sets.In,rec,x,true));
  Theorem ex=logic_rewrite(member,union_membership(x,im));
  Symbol t=fol_witness(get_thm(ex)->y,true);Theorem tp=fol_exists_eliminate(ex);
  ex=logic_rewrite(logic_and_left(tp),set_image_membership(t,a,body));
  Symbol b=fol_witness(get_thm(ex)->y,true);Theorem bp=fol_exists_eliminate(ex);
  Symbol hb=hierarchy_of(b),phb=set_powerset(hb);
  bp=matched(bp,and(set_in(b,a),eq_value(t,phb)));
  member=logic_eq_rewrite(logic_and_right(tp),logic_eq_argument(sets.In,logic_and_right(bp),x,true));
  Theorem subset=logic_rewrite_reverse(member,set_powerset_membership(x,hb));
  Symbol each=all_in(x,set_in(rank_of(context.Bvar0),ctx_lift(b))),y=fol_witness(each,false),inner=and(local,set_in(y,x));
  Theorem in_hb=apply(bool_implication_transitive(logic_weaken(inner,subset),set_subset_eliminate(y,x,hb)),logic_extract(inner,set_in(y,x)));
  Theorem earlier=hierarchy_predecessor(logic_extract(inner,ih),logic_extract(inner,O(a)),logic_weaken(inner,logic_and_left(bp)),a,b,y);
  Theorem rank_in_b=logic_eq_rewrite(in_hb,earlier);
  Theorem every=fol_all_intro(each,logic_curry(rank_in_b));
  Theorem ob=ordinal_member_fact(logic_extract(local,O(a)),logic_and_left(bp),a,b);
  Symbol bound=eq_value(set_subset(rx,b),each);
  Theorem law=rank_fact("rank-bound",x,b,term(boolean.Impl,O(b),bound));
  Theorem bounds=bool_implication_transitive(ob,proof_as_application(law,boolean.Impl,O(b),bound));
  subset=logic_eq_rewrite(every,logic_eq_symmetry(bounds));
  Symbol either=term(boolean.Or,set_in(rx,b),eq_value(rx,b)),premise=and(O(rx),O(b)),order=eq_value(set_subset(rx,b),either);
  Theorem orx=logic_from_truth(local,rank_fact("rank-ordinal",x,x,O(rx)));
  law=set_fact("ordinal-subset-order",rx,b,term(boolean.Impl,premise,order));
  Theorem ordered=bool_implication_transitive(bool_implications_conjoin(orx,ob),proof_as_application(law,boolean.Impl,premise,order));
  Theorem cases=logic_eq_rewrite(subset,ordered);
  Symbol g1=and(local,set_in(rx,b)),g2=and(local,eq_value(rx,b));
  Theorem first=set_theory_transitive_member(a,b,rx,logic_and_left(logic_extract(g1,O(a))),logic_weaken(g1,logic_and_left(bp)),logic_extract(g1,set_in(rx,b)));
  Theorem second=logic_eq_rewrite(logic_weaken(g2,logic_and_left(bp)),logic_eq_symmetry(logic_eq_argument(sets.In,logic_extract(g2,eq_value(rx,b)),a,false)));
  Theorem forward=logic_curry(logic_or_cases(cases,first,second));

  local=and(guard,right);Symbol hr=hierarchy_of(rx),phr=set_powerset(hr);
  y=set_subset_witness(x,hr);inner=and(local,set_in(y,x));
  law=rank_fact("rank-member",y,x,term(boolean.Impl,set_in(y,x),set_in(rank_of(y),rx)));
  Theorem smaller=bool_implication_transitive(logic_extract(inner,set_in(y,x)),proof_as_application(law,boolean.Impl,set_in(y,x),set_in(rank_of(y),rx)));
  earlier=hierarchy_predecessor(logic_extract(inner,ih),logic_extract(inner,O(a)),logic_extract(inner,right),a,rx,y);
  member=logic_eq_rewrite(smaller,logic_eq_symmetry(earlier));
  subset=set_subset_intro(x,hr,logic_curry(member));
  member=logic_rewrite(subset,set_powerset_membership(x,hr));
  Theorem image_law=set_image_membership(phr,a,body);
  Theorem in_image=fol_exists_intro(get_thm(image_law)->f,rx,bool_implications_conjoin(logic_extract(local,right),logic_from_truth(local,proof_equation(eq_reflexive(phr)))));
  in_image=logic_rewrite_reverse(in_image,image_law);
  Theorem union_law=union_membership(x,im);
  member=fol_exists_intro(get_thm(union_law)->f,phr,bool_implications_conjoin(in_image,member));
  member=logic_rewrite_reverse(member,union_law);
  rec=logic_from_truth(local,rank_fact("hierarchy-recursion",a,a,eq_value(ha,u)));
  member=logic_eq_rewrite(member,logic_eq_symmetry(logic_eq_argument(sets.In,rec,x,true)));
  Theorem point=logic_equivalence(forward,logic_curry(member));
  Theorem property=fol_all_intro(goal,point);
  property=logic_curry(property);property=matched(property,step.y);
  Theorem progressive=fol_all_intro(progress,logic_from_truth(boolean.True,proof_equation(property)));
  Theorem proven=apply(logic_from_truth(boolean.True,induction),progressive);
  proven=fol_all_eliminate(proven,Y);proven=matched(proven,term(boolean.Impl,O(Y),hierarchy_property(Y)));
  proven=apply(logic_from_truth(O(Y),logic_close(proven)),logic_assume(O(Y)));
  return matched(fol_all_eliminate(proven,X),eq_value(set_in(X,hierarchy_of(Y)),set_in(rank_of(X),Y)));
}

#include "prover/sets/universes.inc"

static Theorem universe_height(void) {
  Symbol raw=definition_symbol(state,"universe.RawUniv"),u=unary(raw,X),part=require_ordinal_part(state);
  ThmBody expected={boolean.True,sets.IsTransitiveSet,raw,raw};
  Theorem axiom=lemma_store_lookup("axiom.universe.transitive",&expected);
  theory_require(axiom!=0,"universe transitivity axiom");
  Theorem trans=proof_equation(proof_instantiate(axiom,X,Y));
  trans=proof_trans(trans,fol_equal(get_thm(trans)->f,transitive(u)));
  Symbol target=O(unary(part,u));
  Theorem law=rank_fact("ordinal-part",u,u,term(boolean.Impl,transitive(u),target));
  Theorem result=logic_close(apply(logic_from_truth(boolean.True,law),logic_from_truth(boolean.True,trans)));
  Symbol ordinal=require_ordinal(state),value=unary(part,u);
  result=proof_trans(result,fol_equal(get_thm(result)->f,unary(ordinal,value)));
  return proof_trans(result,proof_diagonal_congruence(ordinal,proof_symm(opened(require_universe_height(state),X,X))));
}
typedef Theorem (*Derivation)(void);
static Derivation derivation(const char *n) {
  if(!strcmp(n,"hierarchy-membership"))return hierarchy_membership;
  if(!strcmp(n,"universe-characterization"))return universe_characterization;
  if(!strcmp(n,"universe-linearity"))return universe_linearity;
  if(!strcmp(n,"universe-rank-membership"))return universe_rank_membership;
  if(!strcmp(n,"universe-rank"))return universe_rank;
  if(!strcmp(n,"universe-hierarchy"))return universe_hierarchy;
  if(!strcmp(n,"universe-naturals"))return universe_naturals;
  if(!strcmp(n,"universe-height"))return universe_height;
  if(!strcmp(n,"rank-bound"))return rank_bound;
  if(!strcmp(n,"rank-member"))return rank_member;
  if(!strcmp(n,"rank-ordinal"))return rank_ordinal;
  if(!strcmp(n,"ordinal-part"))return ordinal_part;
  if(!strcmp(n,"rank-recursion"))return rank_recursion;
  if(!strcmp(n,"hierarchy-recursion"))return hierarchy_recursion;
  if(!strcmp(n,"rank-empty"))return rank_empty;
  if(!strcmp(n,"hierarchy-empty"))return hierarchy_empty;
  return NULL;
}
bool rank_proof_available(const DefinitionChallenge *c){return c && derivation(c->name);}
typedef struct {DefinitionState *state;const DefinitionChallenge *c;Symbol symbol;} Request;
static Theorem build(void *data) {
  Request *r=data;DefinitionState *previous=state;state=r->state;
  static bool prepared;if(!prepared){axioms_prove_metadata();prepared=true;}
  if(!strncmp(r->c->name,"universe-",9)) {
    Symbol raw=definition_symbol(state,"universe.RawUniv");
    ThmBody expected={raw,raw,X,X};Theorem unary_law=lemma_store_lookup("axiom.universe.unary",&expected);
    theory_require(unary_law!=0,"universe unary axiom");theory_unary(raw,unary_law);proof_recipes_add_constructor(raw);
    if(strcmp(r->c->name,"universe-naturals"))require_rank_theorem(state,rank_challenge("ordinal-part"));
    if(!strcmp(r->c->name,"universe-naturals"))require_set_theory_theorem(state,set_theory_challenge("nat-weak-induction"));
    if(!strcmp(r->c->name,"universe-rank-membership"))require_rank_theorem(state,rank_challenge("universe-characterization"));
    if(!strcmp(r->c->name,"universe-characterization")) {
      const char *deps[]={"universe-rank","universe-hierarchy","universe-height","rank-ordinal","hierarchy-membership"};
      for(size_t i=0;i<5;++i)require_rank_theorem(state,rank_challenge(deps[i]));
    }
    if(!strcmp(r->c->name,"universe-linearity")) {
      require_rank_theorem(state,rank_challenge("universe-characterization"));
      require_set_theory_theorem(state,set_theory_challenge("ordinal-comparison"));
    }
    if(!strcmp(r->c->name,"universe-rank") || !strcmp(r->c->name,"universe-hierarchy")) {
      require_rank_theorem(state,rank_challenge(!strcmp(r->c->name,"universe-rank")?"rank-recursion":"hierarchy-recursion"));
      require_set_theory_theorem(state,set_theory_challenge("membership-induction"));
    }
  }
  /* Establish the existing recursion library before folding its clients. */
  if(strstr(r->c->name,"rank-") || strstr(r->c->name,"hierarchy-"))require_set_theory_theorem(state,set_theory_challenge("membership-recursion"));
  else require_set_theory_theorem(state,set_theory_challenge("ordinal-member"));
  if(!strcmp(r->c->name,"hierarchy-membership")) {
    const char *deps[]={"rank-bound","rank-ordinal","hierarchy-recursion"};
    for(size_t i=0;i<3;++i)require_rank_theorem(state,rank_challenge(deps[i]));
    require_set_theory_theorem(state,set_theory_challenge("ordinal-subset-order"));
    require_set_theory_theorem(state,set_theory_challenge("membership-induction"));
  }
  if(!strcmp(r->c->name,"rank-bound")){require_rank_theorem(state,rank_challenge("rank-member"));require_set_theory_theorem(state,set_theory_challenge("transitive-successor-subset"));}
  if(!strcmp(r->c->name,"rank-member"))require_rank_theorem(state,rank_challenge("rank-recursion"));
  if(!strcmp(r->c->name,"rank-ordinal")) {
    require_rank_theorem(state,rank_challenge("rank-recursion"));
    const char *deps[]={"membership-induction","ordinal-successor","ordinal-union"};
    for(size_t i=0;i<3;++i)require_set_theory_theorem(state,set_theory_challenge(deps[i]));
  }
  bool rank=!strcmp(r->c->name,"universe-rank-membership") || !strncmp(r->c->name,"rank-",5) || !strcmp(r->c->name,"hierarchy-membership") || !strcmp(r->c->name,"universe-rank") || !strcmp(r->c->name,"universe-characterization") || !strcmp(r->c->name,"universe-linearity");
  bool hierarchy=!strcmp(r->c->name,"universe-rank-membership") || !strncmp(r->c->name,"hierarchy-",10) || !strcmp(r->c->name,"universe-hierarchy") || !strcmp(r->c->name,"universe-characterization") || !strcmp(r->c->name,"universe-linearity");
  Symbol ops[6];unsigned masks[6]={0};size_t count=0;
  if(rank){ops[count++]=require_rank(state);ops[count++]=require_rank_step(state);ops[count++]=require_successor(state);}
  if(hierarchy){ops[count++]=require_hierarchy(state);ops[count++]=require_hierarchy_step(state);}
  if(rank || hierarchy){masks[count]=2;ops[count++]=require_membership_recursion(state);}
  FolFold folds[6];
  for(size_t i=0;i<count;++i){proof_recipes_add_constructor(ops[i]);fol_fold_binder_begin(folds+i,ops[i],masks[i]);}
  proof_profile_enter(r->c->name);
  Theorem t=proof_equation(derivation(r->c->name)()),statement=opened(r->symbol,X,Y);
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(statement)->f));t=proof_trans(t,proof_symm(statement));
  proof_profile_leave();
  for(size_t i=count;i--;)fol_fold_end(folds+i);
  state=previous;return t;
}
Theorem require_rank_theorem(DefinitionState *s,const DefinitionChallenge *c) {
  theory_require(rank_proof_available(c),"rank proof is not implemented yet");
  Request r={s,c,definition_require(s,&c->recipe)};char key[160];
  int n=snprintf(key,sizeof(key),"theorem.ranks.%s.v1",c->name);theory_require(n>0 && (size_t)n<sizeof(key),"rank theorem key");
  return lemma_require(key,(ThmBody){boolean.True,r.symbol,X,Y},build,&r);
}
