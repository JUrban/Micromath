#include "prover/topology/internal.h"
#include "prover/lists/theorems.h"

/* Geometry consumes the basic indexed-sequence library. */
static Theorem finite_sequence_constant(void) {
  return list_truth(topology_state,"finite-sequence-constant",X,Y);
}

/* A finite graph of component labels packages the whole chain induction. */
Theorem topology_finite_label_value(Symbol domain,Symbol body,Symbol index,Theorem member) {
  Symbol g=get_thm(member)->x,graph=term(require_function_graph(topology_state),domain,body);
  Theorem value=bool_implication_transitive(member,fun_graph_value(topology_state,domain,body,index));
  value=topology_equal_chain(value,topology_exact_under(g,fol_value(index,body)));
  return topology_equal_chain(topology_exact_under(g,topology_opened(require_graph_apply(topology_state),graph,index)),value);
}
/* Shared domain bookkeeping for maps of a finite sequence. */
void topology_finite_index_bounds(Symbol n,Symbol k,Theorem nn,Theorem member,Theorem *oldBound,Theorem *nextBound) {
  Symbol nat=require_natural(topology_state),domain=unary(require_successor(topology_state),n);
  Theorem kn=topology_walk_set_apply("nat-member",n,k,bool_implications_conjoin(nn,member));
  Theorem on=logic_and_left(logic_rewrite(topology_matched(nn,unary(nat,n)),topology_opened(nat,n,n))),ok=logic_and_left(logic_rewrite(topology_matched(kn,unary(nat,k)),topology_opened(nat,k,k)));
  Theorem comparison=topology_walk_set_apply("ordinal-successor-comparison",k,n,bool_implications_conjoin(ok,on));
  *nextBound=logic_eq_rewrite(member,logic_eq_symmetry(comparison));
  *nextBound=logic_eq_rewrite(*nextBound,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(k,kn)),domain,false));
  *oldBound=logic_rewrite_reverse(logic_or_intro(member,eq_value(k,n),false),topology_exact_truth(topology_walk_set_truth("successor-membership",n,k)));
}
static Theorem finite_path_component_chain(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-sequence-constant"));
  require_topology_theorem(topology_state,jordan_challenge("path-component-equal"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));
  require_set_theory_theorem(topology_state,set_theory_challenge("ordinal-successor-comparison"));
  (void)fun_graph_value(topology_state,X,Y,X);
  Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),component=require_path_component(topology_state),graphOp=require_function_graph(topology_state),joined=require_path_joined(topology_state);
  Symbol ops[]={nat,succ,next,apply,component,joined};FolFold folds[6],graphFold;
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  fol_fold_binder_begin(&graphFold,graphOp,2);
  Symbol n=boolean.P0,f=boolean.P1,domain=unary(succ,n),body=term(component,term(apply,ctx_lift(f),context.Bvar0),ctx_lift(Y)),graph=term(graphOp,domain,body);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("finite-path-component-chain")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),natural=logic_and_left(given),edges=logic_and_right(given);
  Symbol constant=definition_require(topology_state,&jordan_challenge("finite-sequence-constant")->recipe);ThmBody rule=topology_application(get_thm(topology_opened(constant,n,graph))->f,boolean.Impl),premise=topology_application(rule.x,boolean.And);
  Symbol all=premise.y,k=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x),nk=unary(next,k);
  Theorem member=topology_matched(logic_and_right(logic_assume(h)),set_in(k,n)),nn=logic_weaken(h,natural);
  Theorem oldBound,nextBound;topology_finite_index_bounds(n,k,nn,member,&oldBound,&nextBound);
  Theorem step=fol_all_eliminate(logic_weaken(h,edges),k);
  step=logic_apply(step,topology_matched(member,topology_application(get_thm(step)->y,boolean.Impl).x));
  step=topology_implication("path-component-equal",term(boolean.Pair,term(apply,f,k),term(apply,f,nk)),Y,step);
  Theorem left=topology_finite_label_value(domain,body,k,oldBound),right=topology_finite_label_value(domain,body,nk,topology_matched(nextBound,set_in(nk,domain)));
  Theorem equal=topology_equal_chain(topology_equal_chain(left,step),logic_eq_symmetry(right));
  Theorem every=fol_all_intro(all,logic_curry(topology_matched(equal,at.y)));
  Theorem endpoints=topology_implication("finite-sequence-constant",n,graph,topology_matched(bool_implications_conjoin(natural,every),rule.x));
  Theorem zero=topology_natural_zero_successor(n,topology_matched(natural,unary(nat,n))),self=logic_from_truth(g,proof_equation(eq_reflexive(n)));
  Theorem last=logic_rewrite_reverse(logic_or_intro(self,set_in(n,n),true),topology_exact_truth(topology_walk_set_truth("successor-membership",n,n)));
  left=topology_finite_label_value(domain,body,boolean.False,zero);right=topology_finite_label_value(domain,body,n,last);
  Theorem result=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(left),endpoints),right);
  fol_fold_end(&graphFold);for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

static Theorem finite_predicate_chain(void) {
  return list_truth(topology_state,"finite-predicate-chain",X,Y);
}

/* Contraposition of the reusable induction, not a second induction. */
static Theorem finite_predicate_crossing(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-predicate-chain"));
  Symbol ops[]={require_natural(topology_state),require_natural_successor(topology_state),require_graph_apply(topology_state)};FolFold folds[3];
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol challenge=definition_require(topology_state,&jordan_challenge("finite-predicate-crossing")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol outer=law.x,exists=law.y,g=term(boolean.And,outer,unary(boolean.Not,exists));Theorem given=logic_and_left(logic_assume(g)),rest=logic_and_right(given);
  Symbol chainOp=definition_require(topology_state,&jordan_challenge("finite-predicate-chain")->recipe);ThmBody propagation=topology_application(get_thm(topology_opened(chainOp,X,Y))->f,boolean.Impl),premise=topology_application(propagation.x,boolean.And),tail=topology_application(premise.y,boolean.And);
  Symbol all=tail.y,k=fol_witness(all,false);ThmBody step=topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl),imp=topology_application(step.y,boolean.Impl);
  Symbol h=term(boolean.And,g,step.x),j=term(boolean.And,h,imp.x),denied=unary(boolean.Not,imp.y),local=term(boolean.And,j,denied);
  Theorem witness=bool_implications_conjoin(logic_extract(local,step.x),bool_implications_conjoin(logic_extract(local,imp.x),logic_and_right(logic_assume(local))));
  Theorem ex=fol_exists_intro(exists,k,witness);
  Theorem doubleNeg=topology_negate_after_contradiction(logic_contradiction(ex,logic_extract(local,unary(boolean.Not,exists)),boolean.False));
  Theorem next=logic_rewrite(doubleNeg,boolean_equation(get_thm(doubleNeg)->y,imp.y,1,&imp.y));
  Theorem every=fol_all_intro(all,logic_curry(logic_curry(next)));
  Theorem propagated=topology_implication("finite-predicate-chain",X,Y,bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_left(rest),every)));
  Theorem negated=topology_negate_after_contradiction(logic_contradiction(propagated,logic_and_right(rest),boolean.False));
  Theorem result=logic_rewrite(negated,boolean_equation(get_thm(negated)->y,exists,1,&exists));
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

/* A graph of Boolean labels reduces threshold crossing to predicate crossing. */
static Theorem finite_rounded_label(Symbol domain,Symbol body,Symbol index,Theorem member) {
  Symbol g=get_thm(member)->x,graph=term(require_function_graph(topology_state),domain,body),value=term(require_graph_apply(topology_state),graph,index);
  Theorem label=topology_finite_label_value(domain,body,index,member);Symbol target=topology_application(get_thm(label)->y,equality_axioms.Eq).y;
  Theorem rounded=fol_object_congruence(label,ite_round(context.Bvar0));
  rounded=topology_equal_chain(rounded,topology_exact_under(g,proof_symm(logic_proposition(target))));
  return topology_equal_chain(topology_exact_under(g,ite_round_definition(value)),rounded);
}
static Theorem finite_real_crossing(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-predicate-crossing"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));
  require_set_theory_theorem(topology_state,set_theory_challenge("ordinal-successor-comparison"));
  (void)fun_graph_value(topology_state,X,Y,X);
  Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),le=require_real_le(topology_state),lt=require_real_less(topology_state),graphOp=require_function_graph(topology_state),ops[]={nat,succ,next,apply,le,lt};
  FolFold folds[6],graphFold;for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}fol_fold_binder_begin(&graphFold,graphOp,2);
  Symbol n=boolean.P0,f=boolean.P1,domain=unary(succ,n),body=term(le,term(apply,ctx_lift(f),context.Bvar0),ctx_lift(Y)),graph=term(graphOp,domain,body);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("finite-real-crossing")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem given=logic_assume(g),nn=logic_and_left(given),ends=logic_and_right(given);
  Theorem zero=topology_natural_zero_successor(n,topology_matched(nn,unary(nat,n))),self=logic_from_truth(g,proof_equation(eq_reflexive(n)));
  Theorem last=logic_rewrite_reverse(logic_or_intro(self,set_in(n,n),true),topology_exact_truth(topology_walk_set_truth("successor-membership",n,n)));
  Theorem firstLabel=finite_rounded_label(domain,body,boolean.False,zero),lastLabel=finite_rounded_label(domain,body,n,last);
  Theorem initial=logic_eq_rewrite(logic_and_left(ends),logic_eq_symmetry(firstLabel));
  Theorem final=logic_rewrite(logic_and_right(ends),topology_opened(lt,Y,term(apply,f,n)));
  final=logic_eq_rewrite(final,fol_object_congruence(logic_eq_symmetry(lastLabel),unary(boolean.Not,context.Bvar0)));
  Theorem ex=topology_implication("finite-predicate-crossing",n,graph,bool_implications_conjoin(nn,bool_implications_conjoin(initial,final)));
  Symbol k=fol_witness(get_thm(ex)->y,true),nk=unary(next,k);Theorem chosen=fol_exists_eliminate(ex),member=logic_and_left(chosen),labels=logic_and_right(chosen),oldBound,nextBound;
  topology_finite_index_bounds(n,k,nn,member,&oldBound,&nextBound);
  Theorem left=finite_rounded_label(domain,body,k,oldBound),right=finite_rounded_label(domain,body,nk,nextBound);
  left=topology_equal_chain(topology_exact_under(g,proof_symm(ite_round_definition(term(apply,graph,k)))),left);
  right=topology_equal_chain(topology_exact_under(g,proof_symm(ite_round_definition(term(apply,graph,nk)))),right);
  Theorem lower=logic_eq_rewrite(topology_matched(logic_and_left(labels),topology_application(get_thm(left)->y,equality_axioms.Eq).x),left);
  Theorem change=fol_object_congruence(right,unary(boolean.Not,context.Bvar0));
  Theorem upper=logic_eq_rewrite(topology_matched(logic_and_right(labels),topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  upper=logic_rewrite_reverse(upper,topology_opened(lt,Y,term(apply,f,nk)));
  Theorem result=fol_exists_intro(law.y,k,bool_implications_conjoin(member,bool_implications_conjoin(lower,upper)));
  fol_fold_end(&graphFold);for(int i=5;i>=0;--i)fol_fold_end(folds+i);return result;
}

static Theorem coordinate_walk_crossing(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-real-crossing"));
  fol_prove_unary(require_walk_start(topology_state));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],extra[5];topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edges,extra);
  FolFold startView;fol_unfold_begin(&startView,require_walk_start(topology_state));
  Symbol w=boolean.P0,s=boolean.P1,n=topology_walk_count(w),f=(w),apply=require_graph_apply(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state),coord=require_coordinate_walk(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("coordinate-walk-crossing")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem given=logic_assume(g),cw=logic_and_left(given),bounds=logic_and_right(given),parts=logic_rewrite(cw,topology_opened(coord,w,s)),valid=logic_and_left(parts),nn=logic_and_left(fol_rewrite(valid,topology_walk_structure(w)));
  Theorem lower=logic_rewrite(logic_and_left(bounds),proof_congruence(le,topology_opened(require_walk_start(topology_state),w,w),proof_refl(Y)));
  Theorem end=topology_equal_chain(topology_exact_under(g,topology_opened(require_walk_end(topology_state),w,w)),topology_guarded_argument(apply,topology_walk_fixed_natural(n,nn),f,true));
  Theorem upper=logic_eq_rewrite(logic_and_right(bounds),topology_guarded_argument(lt,end,Y,true));
  Theorem ex=topology_implication("finite-real-crossing",term(boolean.Pair,n,f),Y,bool_implications_conjoin(nn,bool_implications_conjoin(lower,upper)));
  Symbol k=fol_witness(get_thm(ex)->y,true),nk=unary(require_natural_successor(topology_state),k);Theorem chosen=fol_exists_eliminate(ex),member=logic_and_left(chosen);
  Theorem oldEdges=logic_and_right(logic_and_right(logic_and_right(parts)));Symbol predicate=term(require_next_coordinate(topology_state),context.Bvar0,ctx_lift(s));
  Theorem all=logic_rewrite(topology_matched(oldEdges,term(require_walk_edges(topology_state),w,predicate)),topology_opened(require_walk_edges(topology_state),w,predicate));
  Theorem adjacent=fol_apply_bounded(fol_all_eliminate(all,k),member,NULL);
  Symbol pair=term(boolean.Pair,term(apply,f,k),term(apply,f,nk));
  Theorem result=fol_exists_intro(law.y,pair,bool_implications_conjoin(adjacent,logic_and_right(chosen)));
  fol_fold_end(&startView);topology_coordinate_walk_end(folds,coordinates,axis,walk,edges,extra);return result;
}
static Theorem finite_grid_bracket(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-coordinate-walk"));require_topology_theorem(topology_state,jordan_challenge("coordinate-walk-crossing"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],extra[5],finiteFold;topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edges,extra);fol_fold_begin(&finiteFold,require_finite(topology_state));
  Symbol a=boolean.P0,b=boolean.P1,s=unary(boolean.P0,Y),t=unary(boolean.P1,Y),le=require_real_le(topology_state),lt=require_real_less(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("finite-grid-bracket")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem given=logic_assume(g),rest=logic_and_right(given),tail=logic_and_right(rest),members=logic_and_left(tail),bounds=logic_and_right(tail);
  Theorem ordered=topology_strict_to_weak(a,b,topology_weak_strict(a,t,b,logic_and_left(bounds),logic_and_right(bounds)));
  Theorem walkEx=topology_implication("finite-coordinate-walk",X,s,bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_left(rest),bool_implications_conjoin(members,ordered))));
  Symbol w=fol_witness(get_thm(walkEx)->y,true);Theorem selected=fol_exists_eliminate(walkEx),ends=logic_and_right(selected);
  Theorem lowerChange=topology_guarded_argument(le,logic_eq_symmetry(logic_and_left(ends)),t,false);
  Theorem lower=logic_eq_rewrite(topology_matched(logic_and_left(bounds),topology_application(get_thm(lowerChange)->y,equality_axioms.Eq).x),lowerChange);
  Theorem upperChange=topology_guarded_argument(lt,logic_eq_symmetry(logic_and_right(ends)),t,true);
  Theorem upper=logic_eq_rewrite(topology_matched(logic_and_right(bounds),topology_application(get_thm(upperChange)->y,equality_axioms.Eq).x),upperChange);
  Theorem result=topology_implication("coordinate-walk-crossing",term(boolean.Pair,w,s),t,bool_implications_conjoin(logic_and_left(selected),bool_implications_conjoin(lower,upper)));
  result=topology_matched(result,law.y);fol_fold_end(&finiteFold);topology_coordinate_walk_end(folds,coordinates,axis,walk,edges,extra);return result;
}

/* Restrict the already-proved endpoint theorem to an arbitrary prefix.
 * In particular this transports a boundary-component pair to every cyclic
 * edge index, without another induction or graph validity assumption. */
static Theorem finite_sequence_constant_at(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-sequence-constant"));
  const char *deps[]={"nat-member","ordinal-subset-order","successor-membership"};
  for(unsigned i=0;i<3;++i)require_set_theory_theorem(topology_state,set_theory_challenge(deps[i]));
  Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),ops[]={nat,succ,next,apply};
  FolFold folds[4];for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol challenge=definition_require(topology_state,&jordan_challenge("finite-sequence-constant-at")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Symbol n=boolean.P0,f=boolean.P1,sn=unary(succ,n);
  Theorem given=logic_assume(g),parts=logic_and_left(given),natural=topology_matched(logic_and_left(parts),unary(nat,n)),edges=logic_and_right(parts),member=topology_matched(logic_and_right(given),set_in(Y,sn));
  Theorem ns=logic_eq_rewrite(logic_from_truth(g,topology_walk_natural_next(n)),fol_predicate_congruence(topology_walk_next_as_successor(n,natural),unary(nat,context.Bvar0)));
  Theorem nk=topology_walk_set_apply("nat-member",sn,Y,bool_implications_conjoin(ns,member));
  Theorem on=logic_and_left(logic_rewrite(natural,topology_opened(nat,n,n))),ok=logic_and_left(logic_rewrite(topology_matched(nk,unary(nat,Y)),topology_opened(nat,Y,Y)));
  Theorem comparison=topology_walk_set_apply("ordinal-subset-order",Y,n,bool_implications_conjoin(ok,on));
  Theorem order=logic_rewrite(member,topology_exact_truth(topology_walk_set_truth("successor-membership",n,Y)));
  Theorem subset=logic_eq_rewrite(order,logic_eq_symmetry(comparison));
  Symbol constant=definition_require(topology_state,&jordan_challenge("finite-sequence-constant")->recipe);ThmBody law=topology_application(get_thm(topology_opened(constant,Y,f))->f,boolean.Impl),premise=topology_application(law.x,boolean.And);
  Symbol all=premise.y,k=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x);
  Theorem local=topology_subset_member(k,Y,n,logic_weaken(h,subset),topology_matched(logic_and_right(logic_assume(h)),set_in(k,Y)));
  Theorem step=fol_all_eliminate(logic_weaken(h,edges),k);
  step=logic_apply(step,topology_matched(local,topology_application(get_thm(step)->y,boolean.Impl).x));
  Theorem every=fol_all_intro(all,logic_curry(topology_matched(step,at.y)));
  Theorem result=topology_implication("finite-sequence-constant",Y,f,bool_implications_conjoin(nk,every));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
/* The last step of the existing finite coordinate walk supplies a predecessor.
 * This reuses finite ordering; no second induction or reflected copy is needed. */
static Theorem finite_previous_coordinate(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-coordinate-walk"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-predecessor"));
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],extra[5],finiteFold;
  topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edges,extra);fol_fold_begin(&finiteFold,require_finite(topology_state));
  Symbol a=boolean.P0,b=boolean.P1,apply=require_graph_apply(topology_state),next=require_next_coordinate(topology_state),coord=require_coordinate_walk(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("finite-previous-coordinate")->recipe);
  ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem given=logic_assume(g),rest=logic_and_right(given),tail=logic_and_right(rest),members=logic_and_left(tail),order=logic_and_right(tail);
  proof_profile_enter("grid predecessor: choose coordinate walk");
  Theorem ex=topology_implication("finite-coordinate-walk",X,Y,bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_left(rest),bool_implications_conjoin(members,topology_strict_to_weak(a,b,order)))));
  Symbol w=fol_witness(get_thm(ex)->y,true),n=topology_walk_count(w),f=(w);
  Theorem chosen=fol_exists_eliminate(ex),ends=logic_and_right(chosen),parts=logic_rewrite(logic_and_left(chosen),topology_opened(coord,w,Y));
  Theorem valid=logic_and_left(parts),nn=logic_and_left(fol_rewrite(valid,topology_walk_structure(w)));
  Theorem start=topology_equal_chain(topology_exact_under(g,proof_symm(topology_opened(require_walk_start(topology_state),w,w))),logic_and_left(ends));
  Theorem endValue=topology_equal_chain(topology_exact_under(g,topology_opened(require_walk_end(topology_state),w,w)),topology_guarded_argument(apply,topology_walk_fixed_natural(n,nn),f,true));
  Theorem end=topology_equal_chain(logic_eq_symmetry(endValue),logic_and_right(ends));
  proof_profile_leave();proof_profile_enter("grid predecessor: positive length");
  Symbol zero=eq_value(n,boolean.False),h=term(boolean.And,g,zero);
  Theorem collapsed=topology_guarded_argument(apply,logic_and_right(logic_assume(h)),f,true);
  Theorem ab=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(logic_weaken(h,start)),logic_eq_symmetry(collapsed)),logic_weaken(h,end));
  Theorem nonzero=topology_negate_after_contradiction(logic_contradiction(ab,logic_weaken(h,topology_strict_unequal(a,b,order)),boolean.False));
  proof_profile_leave();proof_profile_enter("grid predecessor: last index");
  Theorem previous=topology_walk_set_apply("nat-predecessor",n,n,bool_implications_conjoin(nn,nonzero));
  Symbol k=set_bigunion(n),nk=unary(require_natural_successor(topology_state),k),value=term(apply,f,k);
  Theorem kn=logic_and_left(previous),successor=logic_and_right(previous);
  Theorem index=topology_ordinal_self_successor_member(k,g);
  index=logic_eq_rewrite(index,topology_guarded_argument(sets.In,successor,k,true));
  Theorem stepIndex=topology_equal_chain(topology_walk_next_as_successor(k,kn),successor);
  proof_profile_leave();proof_profile_enter("grid predecessor: last edge");
  Theorem oldEdges=logic_and_right(logic_and_right(logic_and_right(parts)));
  Symbol predicate=term(next,context.Bvar0,ctx_lift(Y));
  Theorem all=logic_rewrite(topology_matched(oldEdges,term(require_walk_edges(topology_state),w,predicate)),topology_opened(require_walk_edges(topology_state),w,predicate));
  Theorem adjacent=logic_apply(fol_all_eliminate(all,k),index);
  Theorem valueAtEnd=topology_equal_chain(topology_guarded_argument(apply,stepIndex,f,true),end);
  Theorem pairChange=topology_guarded_argument(boolean.Pair,valueAtEnd,value,true);
  Theorem change=topology_guarded_argument(next,pairChange,Y,false);
  adjacent=logic_eq_rewrite(topology_matched(adjacent,term(next,term(boolean.Pair,value,term(apply,f,nk)),Y)),change);
  Theorem result=fol_exists_intro(law.y,value,topology_matched(adjacent,term(next,term(boolean.Pair,value,b),Y)));
  proof_profile_leave();
  fol_fold_end(&finiteFold);topology_coordinate_walk_end(folds,coordinates,axis,walk,edges,extra);return result;
}

/* Both neighbors of a strict interior grid coordinate, in one paired witness. */
static Theorem finite_coordinate_neighbors(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-previous-coordinate"));
  require_topology_theorem(topology_state,jordan_challenge("finite-next-coordinate-bounded"));
  FolFold uniform[12],folds[3];topology_uniform_scopes(uniform);
  Symbol finite=require_finite(topology_state),next=require_next_coordinate(topology_state),following=require_following_coordinate(topology_state),ops[]={finite,next,following};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol a=boolean.P0,b=unary(boolean.P0,boolean.P1),c=unary(boolean.P1,boolean.P1);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("finite-coordinate-neighbors")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(law.x),rest=logic_and_right(given),tail=logic_and_right(rest),members=logic_and_left(tail),orders=logic_and_right(tail);
  Theorem am=logic_and_left(members),bm=logic_and_left(logic_and_right(members)),cm=logic_and_right(logic_and_right(members));
  Theorem ex=topology_implication("finite-previous-coordinate",term(boolean.Pair,a,b),Y,bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_left(rest),bool_implications_conjoin(bool_implications_conjoin(am,bm),logic_and_left(orders)))));
  Symbol p=fol_witness(get_thm(ex)->y,true),q=term(following,b,Y);
  Theorem left=fol_exists_eliminate(ex),right=topology_implication("finite-next-coordinate-bounded",term(boolean.Pair,b,c),Y,bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_left(rest),bool_implications_conjoin(bool_implications_conjoin(bm,cm),logic_and_right(orders)))));
  Theorem result=fol_exists_intro(law.y,term(boolean.Pair,p,q),bool_implications_conjoin(left,logic_and_left(right)));
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  topology_uniform_end(uniform);return result;
}

/* Feed the finite-order result directly into the local four-sector layout. */
static Theorem framed_grid_vertex_neighborhood(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-coordinate-neighbors"));
  require_topology_theorem(topology_state,jordan_challenge("open-rectangle-membership"));
  const char *deps[]={"cpx-set-membership","cpx-normalize","cpx-pair-roundtrip"};
  for(unsigned i=0;i<3;++i)require_complex_theorem(topology_state,complex_challenge(deps[i]));
  FolFold uniform[12],folds[7];topology_uniform_scopes(uniform);
  Symbol finite=require_finite(topology_state),next=require_next_coordinate(topology_state),vertex=require_grid_vertex(topology_state),open=require_open_rectangle(topology_state),pair=require_complex_pair(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),ops[]={finite,next,vertex,open,pair,re,im};
  for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol rectangle=boolean.P0,p=boolean.P1,hspan=unary(boolean.P0,rectangle),vspan=unary(boolean.P1,rectangle),rp=unary(re,p),ip=unary(im,p),sets[]={unary(boolean.P0,Y),unary(boolean.P1,Y)},spans[]={hspan,vspan},centers[]={rp,ip};
  Symbol challenge=definition_require(topology_state,&jordan_challenge("framed-grid-vertex-neighborhood")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem given=logic_assume(g),frame=logic_and_left(given),rest=logic_and_right(given);
  Theorem atVertex=logic_rewrite(topology_matched(logic_and_left(rest),term(vertex,p,Y)),topology_opened(vertex,p,Y));
  Theorem rectangleLaw=topology_exact_truth(topology_truth("open-rectangle-membership",rectangle,p));
  Theorem atRectangle=logic_rewrite(topology_matched(logic_and_right(rest),get_thm(rectangleLaw)->out),rectangleLaw);
  Theorem frames[]={logic_and_left(frame),logic_and_right(frame)},members[]={logic_and_left(logic_and_right(atVertex)),logic_and_right(logic_and_right(atVertex))};
  Theorem bounds=logic_and_right(atRectangle),orders[]={logic_and_left(bounds),logic_and_right(bounds)},coordinates[2];Symbol triples[2];
  for(unsigned i=0;i<2;++i){
    Theorem tail=logic_and_right(frames[i]),ends=logic_and_right(tail);
    Theorem input=bool_implications_conjoin(logic_and_left(frames[i]),bool_implications_conjoin(logic_and_left(tail),bool_implications_conjoin(bool_implications_conjoin(logic_and_left(ends),bool_implications_conjoin(members[i],logic_and_right(ends))),orders[i])));
    Symbol descriptor=term(boolean.Pair,unary(boolean.P0,spans[i]),term(boolean.Pair,centers[i],unary(boolean.P1,spans[i])));
    Theorem ex=topology_implication("finite-coordinate-neighbors",descriptor,sets[i],input);
    Symbol neighbors=fol_witness(get_thm(ex)->y,true);
    coordinates[i]=fol_exists_eliminate(ex);
    triples[i]=term(boolean.Pair,unary(boolean.P0,neighbors),term(boolean.Pair,centers[i],unary(boolean.P1,neighbors)));
  }
  Theorem type=logic_rewrite(topology_matched(logic_and_left(atVertex),set_in(p,require_complex_set(topology_state))),complex_equation(topology_state,"cpx-set-membership",p,p));
  Theorem normal=logic_from_truth(g,complex_truth(topology_state,"cpx-normalize",p,p));
  normal=logic_apply(normal,topology_matched(type,topology_application(get_thm(normal)->y,boolean.Impl).x));
  Theorem rebuild=logic_eq_symmetry(topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,"cpx-pair-roundtrip",p,p)),normal));
  Theorem facts=bool_implications_conjoin(bool_implications_conjoin(coordinates[0],coordinates[1]),rebuild);
  Theorem result=fol_exists_intro(law.y,term(boolean.Pair,triples[0],triples[1]),facts);
  for(int i=6;i>=0;--i)fol_fold_end(folds+i);
  topology_uniform_end(uniform);return result;
}

TopologyDerivation topology_finite_chains_derivation(const char *name) {
  if(!strcmp(name,"framed-grid-vertex-neighborhood"))return framed_grid_vertex_neighborhood;
  if(!strcmp(name,"finite-previous-coordinate"))return finite_previous_coordinate;
  if(!strcmp(name,"finite-coordinate-neighbors"))return finite_coordinate_neighbors;
  if(!strcmp(name,"finite-sequence-constant-at"))return finite_sequence_constant_at;
  if(!strcmp(name,"finite-path-component-chain"))return finite_path_component_chain;
  if(!strcmp(name,"finite-sequence-constant"))return finite_sequence_constant;
  if(!strcmp(name,"finite-predicate-chain"))return finite_predicate_chain;
  if(!strcmp(name,"finite-predicate-crossing"))return finite_predicate_crossing;
  if(!strcmp(name,"finite-real-crossing"))return finite_real_crossing;
  if(!strcmp(name,"coordinate-walk-crossing"))return coordinate_walk_crossing;
  if(!strcmp(name,"finite-grid-bracket"))return finite_grid_bracket;
  return NULL;
}
