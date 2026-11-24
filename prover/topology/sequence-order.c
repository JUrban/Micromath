#include "prover/topology/internal.h"

/* Order of a finite total graph. No function or range typing is needed. */
static Theorem sequence_le_reflexive(Symbol x) {
  return topology_chain(real_truth(topology_state,"real-le-linear",x,x),bool_or_idempotent(term(require_real_le(topology_state),x,x)));
}
static Symbol sequence_antitone_property(Symbol index,Symbol w) {
  Symbol graph=unary(boolean.P1,w),succ=require_successor(topology_state),apply=require_graph_apply(topology_state),le=require_real_le(topology_state);
  Symbol all=quant_all_implies(set_in(context.Bvar0,unary(succ,ctx_lift(index))),term(le,ctx_lift(term(apply,graph,index)),term(apply,ctx_lift(graph),context.Bvar0)));
  return term(boolean.Impl,set_in(index,unary(succ,unary(boolean.P0,w))),all);
}
static Theorem finite_sequence_antitone(void) {
  const char *deps[]={"nat-weak-induction","successor-membership","nat-member","ordinal-successor-comparison"};for(unsigned i=0;i<4;++i)require_set_theory_theorem(topology_state,set_theory_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  Symbol w=X,n=unary(boolean.P0,w);Theorem nextNatural=topology_walk_natural_next(n);
  FolFold folds[12],more[4];topology_uniform_scopes(folds);
  Symbol succ=require_successor(topology_state),nat=require_natural(topology_state),ops[]={succ,nat,require_graph_apply(topology_state),require_natural_successor(topology_state)};for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol apply=require_graph_apply(topology_state),graph=unary(boolean.P1,w),le=require_real_le(topology_state),outer=topology_application(get_thm(topology_opened(definition_require(topology_state,&jordan_challenge("finite-sequence-antitone")->recipe),X,Y))->f,boolean.Impl).x,zero=boolean.False;
  outer=topology_application(outer,boolean.And).x;
  Theorem given=logic_assume(outer),natn=topology_matched(logic_and_left(given),unary(nat,n)),edges=logic_and_right(given);
  Symbol predicate=sequence_antitone_property(context.Bvar0,ctx_lift(w));Theorem law=topology_walk_set_truth("nat-weak-induction",predicate,predicate);ThmBody statement=topology_application(get_thm(law)->f,boolean.Impl),premise=topology_application(statement.x,boolean.And);
  Symbol base=sequence_antitone_property(zero,w);ThmBody baseShape=topology_application(base,boolean.Impl);Symbol i=fol_witness(baseShape.y,false),h=term(boolean.And,outer,baseShape.x),g=term(boolean.And,h,set_in(i,unary(succ,zero)));
  Theorem shape=topology_exact_truth(topology_walk_set_truth("successor-membership",zero,i));Symbol same=eq_value(i,zero);
  shape=topology_chain(shape,proof_congruence(boolean.Or,set_empty(i),proof_refl(same)));shape=topology_chain(shape,boolean_equation(get_thm(shape)->f,same,1,&same));
  Theorem equal=logic_rewrite(logic_and_right(logic_assume(g)),shape),valueEqual=topology_guarded_argument(apply,equal,graph,true);
  Theorem transport=topology_guarded_argument(le,logic_eq_symmetry(valueEqual),term(apply,graph,zero),true);
  Theorem reflexive=logic_from_truth(g,sequence_le_reflexive(term(apply,graph,zero)));
  Theorem at=logic_eq_rewrite(topology_matched(reflexive,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem baseProof=logic_curry(fol_all_intro(baseShape.y,logic_curry(at)));
  Theorem evaluate=topology_chain(ite_round_definition(ctx_let(zero,predicate)),fol_evaluate(zero,predicate));
  baseProof=logic_rewrite_reverse(topology_matched(baseProof,get_thm(evaluate)->f),evaluate);
  Symbol stepAll=premise.y,j=fol_witness(stepAll,false),sn=unary(succ,n),sj=unary(succ,j);ThmBody step=topology_application(get_thm(fol_evaluate(j,fol_body(stepAll,false)))->f,boolean.Impl),stepBody=topology_application(step.y,boolean.Impl),newShape=topology_application(stepBody.y,boolean.Impl);
  h=term(boolean.And,outer,step.x);Symbol ihguard=term(boolean.And,h,stepBody.x);g=term(boolean.And,ihguard,newShape.x);
  Theorem natj=logic_extract(g,step.x),ordj=logic_and_left(logic_rewrite(natj,topology_opened(nat,j,j))),ordn=logic_and_left(logic_rewrite(topology_matched(logic_weaken(g,natn),unary(nat,n)),topology_opened(nat,n,n)));
  Theorem comparison=topology_walk_set_apply("ordinal-successor-comparison",j,n,bool_implications_conjoin(ordj,ordn));
  Theorem jn=logic_eq_rewrite(topology_matched(logic_and_right(logic_assume(g)),set_in(sj,sn)),comparison);
  Theorem oldBound=logic_rewrite_reverse(logic_or_intro(jn,eq_value(j,n),false),topology_exact_truth(topology_walk_set_truth("successor-membership",n,j)));
  Theorem oldAll=logic_apply(logic_weaken(g,logic_and_right(logic_assume(ihguard))),oldBound);
  Theorem edge=fol_all_eliminate(logic_weaken(g,edges),j);
  Theorem weak=logic_apply(edge,topology_matched(jn,topology_application(get_thm(edge)->y,boolean.Impl).x));
  Theorem nextEqual=topology_walk_next_as_successor(j,natj),leftValue=topology_guarded_argument(apply,nextEqual,graph,true);
  transport=topology_guarded_argument(le,leftValue,term(apply,graph,j),false);
  weak=logic_eq_rewrite(topology_matched(weak,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  i=fol_witness(newShape.y,false);Symbol local=term(boolean.And,g,set_in(i,unary(succ,sj)));
  Theorem cases=logic_rewrite(logic_and_right(logic_assume(local)),topology_exact_truth(topology_walk_set_truth("successor-membership",sj,i)));
  Symbol yes=term(boolean.And,local,set_in(i,sj)),no=term(boolean.And,local,eq_value(i,sj));
  Theorem previous=logic_apply(fol_all_eliminate(logic_weaken(yes,oldAll),i),logic_and_right(logic_assume(yes)));
  Theorem first=topology_transitive(term(apply,graph,sj),term(apply,graph,j),term(apply,graph,i),logic_weaken(yes,weak),previous);
  valueEqual=topology_guarded_argument(apply,logic_and_right(logic_assume(no)),graph,true);
  transport=topology_guarded_argument(le,logic_eq_symmetry(valueEqual),term(apply,graph,sj),true);
  Theorem second=logic_eq_rewrite(topology_matched(logic_from_truth(no,sequence_le_reflexive(term(apply,graph,sj))),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem each=fol_all_intro(newShape.y,logic_curry(logic_or_cases(cases,first,second)));
  Theorem steps=fol_all_intro(stepAll,logic_curry(logic_curry(logic_curry(each))));
  Theorem induction=logic_apply(logic_from_truth(outer,law),topology_matched(bool_implications_conjoin(baseProof,steps),statement.x));
  Symbol index=unary(boolean.P0,Y),last=unary(boolean.P1,Y),finalGuard=term(boolean.And,outer,term(boolean.And,set_in(last,sn),set_in(index,unary(succ,last))));
  Theorem finalGiven=logic_assume(finalGuard),bounds=logic_and_right(finalGiven);
  Theorem natSuccessor=logic_eq_rewrite(logic_from_truth(finalGuard,nextNatural),fol_predicate_congruence(topology_walk_next_as_successor(n,logic_weaken(finalGuard,natn)),unary(nat,context.Bvar0)));
  Theorem naturalLast=topology_walk_set_apply("nat-member",sn,last,bool_implications_conjoin(natSuccessor,logic_and_left(bounds)));
  Theorem result=logic_apply(fol_all_eliminate(logic_weaken(finalGuard,induction),last),naturalLast);
  result=logic_apply(result,logic_and_left(bounds));result=logic_apply(fol_all_eliminate(result,index),logic_and_right(bounds));
  for(int k=3;k>=0;--k)fol_fold_end(more+k);
  topology_uniform_end(folds);return result;
}

static Theorem finite_cycle_nonincreasing_constant(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-sequence-antitone"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));
  FolFold folds[12],more[4];topology_uniform_scopes(folds);
  Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state),ops[]={nat,succ,apply,next};
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol n=boolean.P0,f=boolean.P1,zero=boolean.False,sn=unary(succ,n);
  Symbol g=topology_application(get_thm(topology_opened(definition_require(topology_state,&jordan_challenge("finite-cycle-nonincreasing-constant")->recipe),X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),steps=logic_and_left(given),nn=topology_matched(logic_and_left(steps),unary(nat,n)),rest=logic_and_right(given),member=topology_matched(logic_and_right(rest),set_in(Y,sn));
  Theorem naturalNext=logic_from_truth(g,topology_walk_natural_next(n));
  naturalNext=logic_eq_rewrite(naturalNext,fol_predicate_congruence(topology_walk_next_as_successor(n,nn),unary(nat,context.Bvar0)));
  Theorem nk=topology_walk_set_apply("nat-member",sn,Y,bool_implications_conjoin(naturalNext,member));
  Theorem zeroBound=topology_natural_zero_successor(Y,nk),lastBound=topology_ordinal_self_successor_member(n,g);
  Theorem upper=topology_implication("finite-sequence-antitone",X,term(boolean.Pair,zero,Y),bool_implications_conjoin(steps,bool_implications_conjoin(member,zeroBound)));
  Theorem lower=topology_implication("finite-sequence-antitone",X,term(boolean.Pair,Y,n),bool_implications_conjoin(steps,bool_implications_conjoin(lastBound,member)));
  Symbol start=term(apply,f,zero),end=term(apply,f,n),value=term(apply,f,Y);
  lower=topology_transitive(start,end,value,logic_and_left(rest),lower);
  Theorem result=logic_rewrite(bool_implications_conjoin(upper,lower),real_equation(topology_state,"real-le-antisymmetric",value,start));
  for(int i=3;i>=0;--i)fol_fold_end(more+i);
  topology_uniform_end(folds);return result;
}

/* Attainment uses the finite-image/minimum library, not another induction. */
static Theorem finite_sequence_minimum(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-real-minimum"));
  require_cardinal_theorem(topology_state,cardinal_challenge("natural-cardinality"));
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-image"));
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),finite=require_finite(topology_state),card=require_cardinality(topology_state),least=require_real_least(topology_state),to=require_to_real(topology_state),le=require_real_le(topology_state),reals=require_real_set(topology_state);
  FolFold folds[12],more[7];topology_uniform_scopes(folds);Symbol ops[]={nat,succ,next,apply,finite,card,least};
  for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol g=unary(nat,X),domain=unary(succ,X),body=unary(to,term(apply,ctx_lift(Y),context.Bvar0)),image=set_image(domain,body);
  Theorem nn=logic_assume(g),nextNatural=logic_from_truth(g,topology_walk_natural_next(X));
  nextNatural=logic_eq_rewrite(nextNatural,fol_predicate_congruence(topology_walk_next_as_successor(X,nn),unary(nat,context.Bvar0)));
  Theorem fixed=topology_walk_fixed_natural(domain,nextNatural),cardinality=logic_from_truth(g,topology_cardinal_truth("natural-cardinality",domain,domain));
  cardinality=topology_equal_chain(logic_eq_symmetry(fol_object_congruence(fixed,unary(card,context.Bvar0))),topology_equal_chain(cardinality,fixed));
  Theorem finiteDomain=logic_eq_rewrite(nextNatural,fol_predicate_congruence(logic_eq_symmetry(cardinality),unary(nat,context.Bvar0)));
  finiteDomain=logic_rewrite_reverse(finiteDomain,topology_opened(finite,domain,domain));
  Theorem law=topology_cardinal_truth("finite-image",domain,body);ThmBody arrow=topology_application(get_thm(law)->f,boolean.Impl);
  Theorem imageFinite=logic_apply(logic_from_truth(g,law),topology_matched(finiteDomain,arrow.x));
  Symbol z=set_subset_witness(image,reals),h=term(boolean.And,g,set_in(z,image));
  Theorem origin=logic_rewrite(logic_and_right(logic_assume(h)),set_image_membership(z,domain,body));
  Symbol k=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
  Symbol value=unary(to,term(apply,Y,k));Theorem same=topology_matched(logic_and_right(origin),eq_value(z,value));
  Theorem real=logic_from_truth(h,real_truth(topology_state,"real-normalize-valid",term(apply,Y,k),term(apply,Y,k)));
  real=logic_rewrite_reverse(real,real_equation(topology_state,"real-set-membership",value,value));
  real=logic_eq_rewrite(real,topology_guarded_argument(sets.In,logic_eq_symmetry(same),reals,false));
  Theorem subset=set_subset_intro(image,reals,logic_curry(real));
  Symbol zero=boolean.False,first=unary(to,term(apply,Y,zero));
  Theorem zeroBound=topology_natural_zero_successor(X,nn),membership=set_image_membership(first,domain,body);
  Theorem firstMember=fol_exists_intro(get_thm(membership)->f,zero,bool_implications_conjoin(zeroBound,logic_from_truth(g,proof_equation(eq_reflexive(first)))));
  firstMember=logic_rewrite_reverse(firstMember,membership);
  Theorem nonempty=set_member_nonempty(image,first,firstMember);
  Theorem minimum=topology_implication("finite-real-minimum",image,image,bool_implications_conjoin(imageFinite,bool_implications_conjoin(subset,nonempty)));
  Symbol m=unary(require_real_set_minimum(topology_state),image);
  Theorem parts=logic_rewrite(topology_matched(minimum,term(least,m,image)),topology_opened(least,m,image));
  Theorem attained=logic_rewrite(logic_and_left(logic_and_right(parts)),set_image_membership(m,domain,body));
  k=fol_witness(get_thm(attained)->y,true);attained=fol_exists_eliminate(attained);
  same=topology_matched(logic_and_right(attained),eq_value(m,unary(to,term(apply,Y,k))));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("finite-sequence-minimum")->recipe),ex=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  ThmBody target=topology_application(get_thm(fol_evaluate(k,fol_body(ex,true)))->f,boolean.And);
  Symbol all=target.y,j=fol_witness(all,false),local=term(boolean.And,g,set_in(j,domain)),v=unary(to,term(apply,Y,j));
  membership=set_image_membership(v,domain,body);
  Theorem jm=fol_exists_intro(get_thm(membership)->f,j,bool_implications_conjoin(logic_and_right(logic_assume(local)),logic_from_truth(local,proof_equation(eq_reflexive(v)))));
  jm=logic_rewrite_reverse(jm,membership);
  Theorem lower=logic_apply(fol_all_eliminate(logic_weaken(local,logic_and_right(logic_and_right(parts))),v),jm);
  lower=logic_eq_rewrite(lower,topology_guarded_argument(le,logic_weaken(local,same),v,false));
  lower=logic_rewrite(lower,real_comparison_inputs_normalized(topology_state,le,term(apply,Y,k),term(apply,Y,j)));
  lower=fol_all_intro(all,logic_curry(lower));
  Theorem result=fol_exists_intro(ex,k,bool_implications_conjoin(logic_and_left(attained),lower));
  for(int i=6;i>=0;--i)fol_fold_end(more+i);
  topology_uniform_end(folds);return result;
}

TopologyDerivation topology_sequence_order_derivation(const char *name) {
  if(!strcmp(name,"finite-sequence-minimum"))return finite_sequence_minimum;
  if(!strcmp(name,"finite-cycle-nonincreasing-constant"))return finite_cycle_nonincreasing_constant;
  if(!strcmp(name,"finite-sequence-antitone"))return finite_sequence_antitone;
  return NULL;
}
