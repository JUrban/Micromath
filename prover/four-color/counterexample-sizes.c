#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/assembly.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "prover/core/profile.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/theorems.h"
#include <string.h>

static Symbol neg(Symbol value){return unary(boolean.Not,value);}

static Theorem truth(Symbol guard,Theorem proof){
  return logic_from_truth(guard,proof_equation(proof));
}

static Theorem chain(Theorem left,Theorem right){
  Symbol a=get_thm(left)->f,b=get_thm(right)->out;
  if(a!=b)left=proof_trans(left,fol_equal(a,b));
  return proof_trans(left,right);
}

static Theorem apply(Theorem rule,Theorem premise){
  Symbol condition=view(get_thm(rule)->y,boolean.Impl).x;
  return logic_apply(rule,fol_align_conclusion(premise,condition));
}

static Theorem fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol guard){
  return truth(guard,four_color_finitary_fact(s,name,x,y));
}

static Theorem set_fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol guard){
  const SetTheoryChallenge *lemma=set_theory_challenge(name);
  Theorem proof=require_set_theory_theorem(s,lemma);
  Theorem def=opened(require_set_theory_challenge(s,lemma),X,Y);
  return truth(guard,proof_template_instantiate(chain(proof_equation(proof),def),x,y));
}

static Theorem cases(Symbol g,Symbol test,Theorem yes,Theorem no){
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),yes,no);
}

static Theorem absurd(Theorem impossible,Symbol conclusion){
  Symbol guard=get_thm(impossible)->x;
  Theorem rule=boolean_tautology(term(boolean.Impl,boolean.False,conclusion),1,&conclusion);
  return apply(truth(guard,rule),impossible);
}

static Theorem empty_carrier_coloring(DefinitionState *s,Theorem empty){
  Symbol g=get_thm(empty)->x,zero=boolean.False,coloring=require_map_coloring(s);
  Theorem def=opened(coloring,X,zero);
  Symbol all=get_thm(def)->f,dart=fol_witness(all,false);
  Theorem evaluation=fol_evaluate(dart,fol_body(all,false));
  ThmBody row=view(get_thm(evaluation)->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem member=logic_and_right(logic_assume(h));
  Theorem changed=logic_eq_argument(sets.In,logic_weaken(h,empty),dart,true);
  Theorem absent=fol_rewrite(fol_eq_rewrite_bounded(member,changed,NULL),set_empty(dart));
  Theorem laws=fol_all_intro(all,logic_curry(absurd(absent,row.y)));
  Theorem witness=fol_rewrite_reverse(laws,def);
  Theorem colorable=opened(require_map_colorable(s),X,X);
  Theorem exists=fol_exists_intro(get_thm(colorable)->f,zero,witness);
  return fol_rewrite_reverse(exists,colorable);
}

/* The normalizer has reached the explicit empty record. Read only its carrier. */
static Theorem empty_darts(DefinitionState *s,Symbol map,Theorem normalized){
  Symbol empty=require_empty_finite_map(s),darts=require_map_darts(s),zero=boolean.False;
  Symbol g=get_thm(normalized)->x,raw=unary(boolean.P0,empty);
  Theorem projection=four_color_raw_map_field(s,darts,map,raw,normalized);
  FolFold transparent;
  fol_unfold_begin(&transparent,empty);
  Theorem emptyProjection=fol_equal(raw,zero);
  fol_fold_end(&transparent);
  return logic_eq_transitive(projection,truth(g,eq_introduce(emptyProjection)));
}

static Theorem empty_colorable(DefinitionState *s){
  Symbol empty=require_empty_finite_map(s),g=boolean.True;
  Theorem valid=fact(s,"map-empty-valid",X,Y,g);
  Theorem fixed=apply(fact(s,"to-finite-map-identity",empty,Y,g),valid);
  Theorem rule=fact(s,"map-empty-carrier-colorable",empty,Y,g);
  return apply(rule,empty_darts(s,empty,fixed));
}

static Theorem counterexample_valid(DefinitionState *s,Symbol g){
  Symbol valid=unary(require_is_finite_map(s),X),normal=require_to_finite_map(s);
  Symbol empty=require_empty_finite_map(s),yes=both(g,valid),no=both(g,neg(valid));
  Theorem invalid=logic_and_right(logic_assume(no));
  Theorem value=four_color_walkup_choose(valid,X,empty,false,invalid);
  Theorem def=truth(no,eq_introduce(opened(normal,X,X)));
  ThmBody endpoints=view(get_thm(def)->y,equality_axioms.Eq);
  value=fol_align_conclusion(value,eq_value(endpoints.y,empty));
  Theorem normalized=logic_eq_transitive(def,value);
  Theorem colorable=apply(fact(s,"map-empty-carrier-colorable",X,Y,no),empty_darts(s,X,normalized));
  Theorem noncolorable=logic_and_left(logic_assume(no));
  Theorem impossible=logic_contradiction(colorable,fol_align_conclusion(noncolorable,neg(get_thm(colorable)->y)),valid);
  Theorem alternatives=truth(g,proof_symm(bool_or_complement(valid)));
  Theorem raw=logic_or_cases(alternatives,logic_and_right(logic_assume(yes)),impossible);
  Theorem fixed=apply(fact(s,"to-finite-map-identity",X,Y,g),raw);
  return bool_implications_conjoin(raw,fixed);
}

static Theorem bad_size_member(DefinitionState *s){
  Symbol sizes=require_map_bad_sizes(s),select=require_select(s);
  Theorem def=opened(sizes,X,X);
  ThmBody selected=view(get_thm(def)->f,select);
  Theorem member=proof_congruence(sets.In,proof_refl(Y),def);
  member=chain(member,set_select_membership(Y,selected.x,selected.y));
  Theorem values=proof_congruence(boolean.And,proof_refl(set_in(Y,selected.x)),fol_evaluate(Y,selected.y));
  return eq_introduce(chain(member,values));
}

static Symbol dart_count(DefinitionState *s,Symbol map){
  return unary(require_nat_cardinality(s),unary(require_map_darts(s),map));
}

static Theorem introduce_bad_size(DefinitionState *s,Symbol map,Theorem eligible,Theorem noncolorable){
  Symbol g=get_thm(eligible)->x,size=dart_count(s,map);
  Symbol bad=require_map_bad_at_size(s);
  proof_profile_enter("bad sizes: apply raw validity");
  Theorem raw=logic_and_left(apply(fact(s,"map-counterexample-valid",map,Y,g),noncolorable));
  proof_profile_leave();
  Theorem sameSize=truth(g,eq_reflexive(size));
  Theorem instance=bool_implications_conjoin(raw,bool_implications_conjoin(eligible,bool_implications_conjoin(noncolorable,sameSize)));
  Theorem def=opened(bad,size,size);
  Theorem exists=fol_exists_intro(get_thm(def)->f,map,instance);
  return fol_rewrite_reverse(exists,def);
}

static Theorem counterexample_bad_sizes(DefinitionState *s,Symbol g){
  Symbol darts=unary(require_map_darts(s),X),size=unary(require_nat_cardinality(s),darts);
  Symbol succ=require_successor(s),sizes=require_map_bad_sizes(s);
  Symbol bound=unary(succ,size),selected=unary(sizes,size);
  Theorem hypothesis=logic_assume(g),eligible=logic_and_left(hypothesis),noncolorable=logic_and_right(hypothesis);
  Theorem badAt=introduce_bad_size(s,X,eligible,noncolorable);

  Theorem successor=opened(succ,size,size);
  ThmBody unionSet=view(get_thm(successor)->f,sets.Union2);
  Theorem singleton=truth(g,proof_symm(set_singleton_contains(size)));
  Theorem side=logic_or_intro(singleton,set_in(size,unionSet.x),true);
  Theorem boundProof=fol_rewrite_reverse(side,set_union2_membership(size,unionSet.x,unionSet.y));
  boundProof=fol_rewrite_reverse(boundProof,proof_congruence(sets.In,proof_refl(size),successor));
  boundProof=fol_align_conclusion(boundProof,set_in(size,bound));
  proof_profile_enter("bad sizes: apply membership");
  Theorem rule=fact(s,"map-bad-size-member",size,size,g);
  Theorem listed=logic_eq_rewrite(bool_implications_conjoin(boundProof,badAt),logic_eq_symmetry(rule));
  proof_profile_leave();
  Theorem nonempty=set_member_nonempty(selected,size,listed);
  proof_profile_enter("bad sizes: apply natural cardinality");
  Theorem natural=truth(g,cardinal_truth(s,"nat-cardinality-natural",darts,Y));
  proof_profile_leave();
  return bool_implications_conjoin(natural,bool_implications_conjoin(listed,nonempty));
}

/* Every strict predecessor of the selected size is still in the bound. */
static Theorem smaller_colorable(DefinitionState *s,Symbol bound,Symbol count,Symbol smallest,Symbol all,
    Theorem transitive,Theorem minimumInBound,Theorem noMember,Theorem sameSize){
  Symbol g=get_thm(sameSize)->x,map=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(map,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),yes=both(h,row.y),no=both(h,neg(row.y));
  Symbol size=dart_count(s,map);
  Theorem data=logic_weaken(no,logic_and_right(logic_assume(h)));
  Theorem smaller=logic_and_right(data);
  Theorem move=logic_eq_argument(sets.In,logic_weaken(no,sameSize),size,true);
  smaller=fol_eq_rewrite_bounded(smaller,move,NULL);
  smaller=fol_align_conclusion(smaller,set_in(size,smallest));
  Theorem inBound=set_theory_transitive_member(bound,smallest,size,logic_weaken(no,transitive),
    logic_weaken(no,minimumInBound),smaller);
  Theorem bad=introduce_bad_size(s,map,logic_and_left(data),logic_and_right(logic_assume(no)));
  Theorem rule=fact(s,"map-bad-size-member",count,size,no);
  Theorem inSet=logic_eq_rewrite(bool_implications_conjoin(inBound,bad),logic_eq_symmetry(rule));
  Theorem notIn=apply(fol_all_eliminate(logic_weaken(no,noMember),size),smaller);
  Theorem noCase=logic_contradiction(inSet,fol_align_conclusion(notIn,neg(get_thm(inSet)->y)),row.y);
  Theorem at=cases(h,row.y,logic_and_right(logic_assume(yes)),noCase);
  return fol_all_intro(all,logic_curry(at));
}

static Theorem exists_minimal(DefinitionState *s,Symbol g,Symbol goal){
  Symbol count=dart_count(s,X),succ=require_successor(s),bound=unary(succ,count);
  Symbol sizes=unary(require_map_bad_sizes(s),count),b=context.Bvar0;
  Symbol predicate=set_in(b,ctx_lift(sizes)),minimum=unary(require_membership_minimum(s),predicate);
  Theorem data=apply(fact(s,"map-counterexample-bad-sizes",X,Y,g),logic_assume(g));
  Theorem member=logic_and_left(logic_and_right(data));
  Theorem natural=logic_and_left(data);
  Theorem exists=fol_exists_intro(quant_exists(predicate),count,member);
  proof_profile_enter("minimal map: apply membership minimum");
  Theorem found=apply(set_fact(s,"membership-minimum",predicate,predicate,g),exists);
  proof_profile_leave();
  Theorem evaluate=chain(ite_round_definition(ctx_let(minimum,predicate)),fol_evaluate(minimum,predicate));
  Theorem minMember=fol_rewrite(logic_and_left(found),evaluate);
  Theorem noMember=logic_and_right(found);
  Theorem law=fact(s,"map-bad-size-member",count,minimum,g);
  Theorem selected=logic_eq_rewrite(fol_align_conclusion(minMember,view(get_thm(law)->y,equality_axioms.Eq).x),law);
  Symbol bad=require_map_bad_at_size(s);
  Theorem maps=fol_rewrite(logic_and_right(selected),opened(bad,minimum,minimum));
  Symbol map=fol_witness(get_thm(maps)->y,true);
  Theorem witness=logic_and_right(fol_exists_eliminate(maps)),badProperties=logic_and_right(witness);
  Theorem sameSize=logic_and_right(badProperties);
  Symbol nat=require_natural(s),ord=require_ordinal(s);
  Theorem ordinal=logic_and_left(fol_rewrite(natural,opened(nat,count,count)));
  Theorem ordBound=apply(set_fact(s,"ordinal-successor",count,Y,g),ordinal);
  Theorem transitive=logic_and_left(fol_rewrite(ordBound,opened(ord,bound,bound)));
  Symbol rawTransitive=definition_symbol(s,"set.IsTransitiveSet");
  transitive=fol_rewrite(transitive,set_definition(rawTransitive,bound,bound));
  Theorem def=opened(require_map_minimal_counterexample(s),map,map);
  ThmBody definition=view(get_thm(def)->f,boolean.And);
  Symbol all=view(definition.y,boolean.And).y;
  Theorem every=smaller_colorable(s,bound,count,minimum,all,transitive,logic_and_left(selected),noMember,sameSize);
  Theorem parts=bool_implications_conjoin(logic_and_left(witness),bool_implications_conjoin(logic_and_left(badProperties),every));
  Theorem minimal=fol_rewrite_reverse(fol_align_conclusion(parts,get_thm(def)->f),def);
  return fol_exists_intro(goal,map,minimal);
}

static Theorem minimality_reduction(DefinitionState *s,ThmBody rule){
  Symbol g=rule.x;
  Theorem noMinimal=fol_rewrite(logic_assume(g),opened(g,X,Y));
  Theorem def=opened(rule.y,X,Y);
  Symbol all=get_thm(def)->f,map=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(map,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),yes=both(h,row.y),no=both(h,neg(row.y));
  Theorem eligible=logic_weaken(no,logic_and_right(logic_assume(h)));
  Theorem input=bool_implications_conjoin(eligible,logic_and_right(logic_assume(no)));
  Theorem exists=apply(fact(s,"map-counterexample-exists-minimal",map,Y,no),input);
  Symbol witness=fol_witness(get_thm(exists)->y,true);
  Theorem minimal=fol_exists_eliminate(exists);
  Theorem denied=apply(fol_all_eliminate(logic_weaken(no,noMinimal),witness),truth(no,proof_refl(boolean.True)));
  Theorem noCase=logic_contradiction(minimal,fol_align_conclusion(denied,neg(get_thm(minimal)->y)),row.y);
  Theorem at=cases(h,row.y,logic_and_right(logic_assume(yes)),noCase);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(at)),def);
}

Theorem four_color_counterexample_sizes(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool empty=!strcmp(name,"map-empty-colorable"),valid=!strcmp(name,"map-counterexample-valid"),
    member=!strcmp(name,"map-bad-size-member"),bounded=!strcmp(name,"map-counterexample-bad-sizes"),
    minimal=!strcmp(name,"map-counterexample-exists-minimal"),reduction=!strcmp(name,"minimal-counterexample-reduction");
  if(empty||valid){
    (void)four_color_finitary_fact(s,"map-empty-carrier-colorable",X,Y);
    (void)four_color_finitary_fact(s,"to-finite-map-identity",X,Y);
    if(empty)(void)four_color_finitary_fact(s,"map-empty-valid",X,Y);
  }
  if(bounded){
    (void)four_color_finitary_fact(s,"map-counterexample-valid",X,Y);
    (void)four_color_finitary_fact(s,"map-bad-size-member",X,Y);
    (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
  }
  if(minimal){
    (void)four_color_finitary_fact(s,"map-counterexample-bad-sizes",X,Y);
    (void)four_color_finitary_fact(s,"map-bad-size-member",X,Y);
    (void)four_color_finitary_fact(s,"map-counterexample-valid",X,Y);
    (void)require_set_theory_theorem(s,set_theory_challenge("membership-minimum"));
    (void)require_set_theory_theorem(s,set_theory_challenge("ordinal-successor"));
  }
  if(reduction)(void)four_color_finitary_fact(s,"map-counterexample-exists-minimal",X,Y);
  FolOperator ops[]={{require_is_finite_map(s),0,1},{require_to_finite_map(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},
    {require_map_coloring(s),0,2},{require_map_colorable(s),0,1},{require_graph_apply(s),0,2},
    {require_to_four_color(s),0,1},{require_map_eligible(s),0,1},{require_nat_cardinality(s),0,1},
    {require_natural(s),0,1},{require_successor(s),0,1},{require_select(s),2,2},
    {require_map_bad_at_size(s),0,1},{require_map_bad_sizes(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  FolOperator minimalOps[]={{require_map_minimal_counterexample(s),0,1},
    {require_membership_minimum(s),1,1},{require_ordinal(s),0,1}};
  FolFold minimalFolds[3];
  if(minimal||reduction)fol_operators_begin(minimalFolds,3,minimalOps);
  Symbol statement=get_thm(opened(target,X,Y))->f;
  Theorem result;
  if(member)result=bad_size_member(s);
  else if(empty)result=empty_colorable(s);
  else{
    ThmBody rule=view(statement,boolean.Impl);
    if(valid)result=counterexample_valid(s,rule.x);
    else if(bounded)result=counterexample_bad_sizes(s,rule.x);
    else if(minimal)result=exists_minimal(s,rule.x,rule.y);
    else if(reduction)result=minimality_reduction(s,rule);
    else result=empty_carrier_coloring(s,logic_assume(rule.x));
    result=fol_align_conclusion(result,rule.y);
  }
  if(empty)result=logic_close(fol_align_conclusion(result,statement));
  if(minimal||reduction)fol_operators_end(minimalFolds,3);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
