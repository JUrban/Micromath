#include <string.h>
#include "internal.h"
#include "semantic-bounds.h"
#include "semantic-charge.h"
#include "semantic-pointwise.h"
#include "semantic-refinement.h"
#include "semantic-exclusions.h"
#include "part-fit.h"
#include "presentation-logic.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/semantic-bound.h"
#include "definitions/four-color/scalar-count.h"
#include "definitions/four-color/source-bound.h"
#include "definitions/four-color/structure.h"
#include "prover/arithmetic/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/lists/theorems.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/theorems.h"

typedef struct {
  DefinitionState *s;
  Symbol len, lt, norm, natural, finite, card, select, count, row, allows, upper, lower;
} Bounds;

static Symbol pair(Symbol a,Symbol b) { return term(boolean.Pair,a,b); }
static Symbol no(Symbol value) { return unary(boolean.Not,value); }
static Theorem chain(Theorem first,Theorem second) {
  ThmBody a=*get_thm(first),b=*get_thm(second);
  if(a.f!=b.out)first=proof_trans(first,fol_equal(a.f,b.out));
  return proof_trans(first,second);
}
static Theorem named(DefinitionState *s,const char *name,Symbol a,Symbol b,bool arithmetic) {
  const DefinitionChallenge *c=arithmetic?arithmetic_challenge(name):set_theory_challenge(name);
  Theorem result=arithmetic?require_arithmetic_theorem(s,c):require_set_theory_theorem(s,c);
  result=chain(proof_equation(result),opened(definition_require(s,&c->recipe),X,Y));
  return proof_equation(proof_template_instantiate(result,a,b));
}
static Theorem use(Theorem law,Theorem premise) {
  law=proof_equation(law);
  ThmBody impl=view(get_thm(law)->f,boolean.Impl);
  return bool_implication_transitive(fol_align_conclusion(premise,impl.x),
    proof_as_application(law,boolean.Impl,impl.x,impl.y));
}
static Theorem nonnegative(const Bounds *b,Symbol value) {
  Symbol z=boolean.False;
  Theorem normal=named(b->s,"to-nat-identity",z,Y,true);
  Theorem zero_number=named(b->s,"nat-zero",X,Y,false);
  Theorem zero=proof_equation(logic_close(use(normal,logic_from_truth(boolean.True,zero_number))));
  ThmBody eq=view(get_thm(zero)->f,equality_axioms.Eq);
  zero=eq_eliminate(proof_as_application(zero,equality_axioms.Eq,eq.x,eq.y));
  Theorem order=chain(opened(b->lt,value,z),proof_congruence(sets.In,proof_refl(value),zero));
  order=chain(order,set_empty(value));
  order=chain(proof_congruence(b->lt,proof_refl(value),zero),order);
  Theorem result=proof_diagonal_congruence(boolean.Not,order);
  return proof_symm(chain(result,bool_evaluate(no(z))));
}

static Theorem fit_upper_at(const Bounds *b,Symbol list,Symbol observation,Symbol guard) {
  Symbol length=unary(b->len,list),data=pair(list,observation),value=term(b->count,length,data);
  Symbol test=term(b->row,context.Bvar0,ctx_lift(data)),filtered=set_select(length,test);
  Symbol size=unary(b->card,filtered),bound=term(b->lt,unary(b->norm,length),value);
  Theorem counted=use(four_color_finitary_fact(b->s,"local-fit-count-cardinality",length,data),
    logic_from_truth(guard,list_truth(b->s,"list-length-natural",list,Y)));
  Theorem length_natural=logic_from_truth(guard,list_truth(b->s,"list-length-natural",list,Y));
  Theorem card_length=use(cardinal_natural_value(b->s,length),length_natural);
  Theorem length_finite=fol_eq_rewrite_bounded(length_natural,fol_object_congruence(logic_eq_symmetry(card_length),
    unary(b->natural,context.Bvar0)),NULL);
  length_finite=fol_rewrite_reverse(length_finite,opened(b->finite,length,length));
  Theorem selected=logic_from_truth(guard,proof_equation(set_select_subset(length,test)));
  Theorem bounded=use(cardinal_truth(b->s,"finite-subset-cardinality",filtered,length),
    bool_implications_conjoin(length_finite,selected));
  Theorem subset_view=fol_object_congruence(logic_eq_symmetry(counted),set_subset(context.Bvar0,ctx_lift(unary(b->card,length))));
  bounded=logic_eq_rewrite(bounded,subset_view);
  subset_view=fol_object_congruence(card_length,set_subset(ctx_lift(value),context.Bvar0));
  bounded=logic_eq_rewrite(bounded,subset_view);
  Theorem selected_finite=use(cardinal_truth(b->s,"finite-subset",filtered,length),
    bool_implications_conjoin(length_finite,selected));
  Theorem selected_natural=fol_rewrite(selected_finite,opened(b->finite,filtered,filtered));
  Theorem counted_natural=logic_eq_rewrite(fol_align_conclusion(selected_natural,unary(b->natural,size)),
    fol_object_congruence(logic_eq_symmetry(counted),unary(b->natural,context.Bvar0)));

  /* An ordinal containing its own length would contradict irreflexivity. */
  Symbol local=both(guard,bound);
  Theorem too_large=fol_rewrite(logic_extract(local,bound),opened(b->lt,unary(b->norm,length),value));
  Theorem normal_value=use(named(b->s,"to-nat-identity",value,Y,true),logic_weaken(local,counted_natural));
  Theorem normal_length=use(named(b->s,"to-nat-identity",length,Y,true),logic_weaken(local,length_natural));
  too_large=logic_eq_rewrite(too_large,logic_eq_argument(sets.In,normal_value,unary(b->norm,length),true));
  too_large=logic_eq_rewrite(too_large,logic_eq_argument(sets.In,normal_length,value,false));
  Theorem self=use(proof_equation(set_subset_eliminate(length,value,length)),logic_weaken(local,bounded));
  self=logic_apply(self,fol_align_conclusion(too_large,view(get_thm(self)->y,boolean.Impl).x));
  Theorem impossible=logic_from_truth(local,named(b->s,"membership-irreflexive",length,Y,false));
  Theorem conclusion=logic_refute(self,fol_align_conclusion(impossible,no(get_thm(self)->y)));
  Theorem equivalence=bool_implies_not_and(guard,no(bound));
  Theorem nn=proof_symm(proof_equation(proof_instantiate(boolean.involution,bound,Y)));
  equivalence=chain(equivalence,proof_diagonal_congruence(boolean.Not,
    proof_congruence(boolean.And,proof_refl(guard),nn)));
  return proof_as_application(chain(conclusion,proof_symm(equivalence)),boolean.Impl,guard,no(bound));
}

static Theorem build_fit_count_limit(void *input) {
  DefinitionState *s=input;
  Bounds b={.s=s,.len=require_list_length(s),.lt=four_color_structure_require(s,SC_LT),
    .norm=require_to_nat(s),.natural=require_natural(s),.finite=require_finite(s),.card=require_cardinality(s),
    .select=require_select(s),.count=four_color_local_bound_require(s,LB_FIT_COUNT),
    .row=four_color_local_bound_require(s,LB_FIT_ROW)};
  Symbol count=require_local_pattern_count(s),upper=require_pattern_count_upper(s);
  (void)four_color_finitary_fact(s,"local-fit-count-cardinality",X,Y);
  (void)cardinal_natural_value(s,X);
  (void)cardinal_truth(s,"finite-subset-cardinality",X,Y);
  (void)cardinal_truth(s,"finite-subset",X,Y);
  (void)list_truth(s,"list-length-natural",X,Y);
  (void)named(s,"membership-irreflexive",X,Y,false);
  (void)named(s,"to-nat-identity",X,Y,true);

  FolOperator operators[]={{b.len,0,1},{b.lt,0,2},{b.norm,0,1},{b.natural,0,1},{b.finite,0,1},
    {b.card,0,1},{b.select,2,2},{b.count,0,2},{b.row,0,2},{count,0,2},{upper,0,2}};
  FolFold folds[sizeof operators/sizeof *operators];
  fol_operators_begin(folds,sizeof folds/sizeof *folds,operators);
  Symbol width=unary(b.len,X),value=term(count,X,Y),t=boolean.True;
  Theorem result=fit_upper_at(&b,X,Y,t);
  Theorem natural_width=logic_from_truth(t,list_truth(s,"list-length-natural",X,Y));
  Theorem norm=use(named(s,"to-nat-identity",width,Y,true),natural_width);
  ThmBody equality=view(get_thm(norm)->y,equality_axioms.Eq);
  Theorem normalize=eq_eliminate(proof_as_application(logic_close(norm),equality_axioms.Eq,equality.x,equality.y));
  ThmBody comparison=view(view(get_thm(result)->y,boolean.Not).x,b.lt);
  ThmBody row_count=view(comparison.y,b.count);
  Theorem as_count=theory_node(count).definition;
  ThmBody raw=*get_thm(as_count);
  Theorem count_view=proof_equation_symm(proof_rewrite_arguments(as_count,fol_equal(raw.x,row_count.x),
    fol_equal(raw.y,row_count.y)));
  normalize=chain(fol_equal(comparison.x,get_thm(normalize)->out),normalize);
  Theorem forward=proof_congruence(b.lt,normalize,count_view);
  Theorem exact_bound=proof_diagonal_congruence(boolean.Not,forward);
  result=fol_rewrite(result,exact_bound);
  Theorem definition=opened(upper,value,width);
  result=fol_rewrite_reverse(fol_align_conclusion(result,get_thm(definition)->f),definition);
  result=logic_close(result);
  fol_operators_end(folds,sizeof folds/sizeof *folds);
  return result;
}

Theorem four_color_fit_count_limit(DefinitionState *s,Symbol list,Symbol observation) {
  Symbol count=require_local_pattern_count(s),upper=require_pattern_count_upper(s),len=require_list_length(s);
  (void)fol_prove_unary(len);
  Symbol formula=term(upper,term(count,X,Y),unary(len,X));
  ThmBody shape={boolean.True,formula,X,Y};
  Theorem law=lemma_require("lemma.fourcolor.fit-count.list-limit.v1",shape,build_fit_count_limit,s);
  return proof_equation(proof_template_instantiate(law,list,observation));
}

static Theorem count_limit(const Bounds *b,Symbol goal,bool upper) {
  Symbol limits_op=upper?b->upper:b->lower,list=Y,length=unary(b->len,list);
  Theorem def=opened(limits_op,X,pair(list,upper?length:boolean.False));
  Symbol quantified=get_thm(def)->f,observation=fol_witness(quantified,false);
  Theorem guard_value=fol_evaluate(observation,view(quantified,quantifiers.AllImpl).x);
  Symbol guard=get_thm(guard_value)->f;
  Theorem bound;
  if(upper)bound=fit_upper_at(b,list,observation,guard);
  else {
    Symbol value=term(b->count,length,pair(list,observation));
    bound=logic_from_truth(guard,nonnegative(b,value));
  }
  bound=logic_from_truth(boolean.True,proof_equation(bound));
  Theorem result=logic_close(fol_all_intro(quantified,bound));
  result=chain(result,proof_symm(def));
  return chain(result,fol_equal(get_thm(result)->f,goal));
}

bool four_color_semantic_bound_law_available(const char *name) {
  return !strcmp(name,"semantic-upper-default")||!strcmp(name,"semantic-lower-zero")||
    four_color_semantic_pointwise_available(name)||four_color_native_predicate_available(name)||four_color_semantic_refinement_available(name)||
    four_color_semantic_charge_available(name)||four_color_semantic_exclusions_available(name)||
    four_color_semantic_cover_available(name)||!strcmp(name,"semantic-box-same")||
    !strcmp(name,"box-meet-length")||!strcmp(name,"box-meet-list")||four_color_part_meet_read_available(name)||four_color_part_mask_read_available(name);
}

Theorem four_color_semantic_bound_theorem(DefinitionState *s,const char *name,Symbol target) {
  if(four_color_semantic_pointwise_available(name)||!strncmp(name,"local-table-band-",17))return four_color_semantic_pointwise(s,name,target);
  if(four_color_semantic_refinement_available(name))return four_color_semantic_refinement(s,name,target);
  if(four_color_semantic_charge_available(name))return four_color_semantic_charge(s,name,target);
  if(four_color_semantic_exclusions_available(name)||!strcmp(name,"local-exclusions-cover-image")||
     !strcmp(name,"local-fit-count-zero-image"))return four_color_semantic_exclusions(s,name,target);
  if(four_color_semantic_cover_available(name)||four_color_part_meet_read_available(name)||four_color_part_mask_read_available(name)||!strcmp(name,"semantic-box-same"))
    return four_color_part_fit_theorem(s,name,target);
  ScratchMark mark=theory_scratch_mark();
  Bounds b={s,require_list_length(s),four_color_structure_require(s,SC_LT),require_to_nat(s),
    require_natural(s),require_finite(s),require_cardinality(s),require_select(s),
    four_color_local_bound_require(s,LB_FIT_COUNT),four_color_local_bound_require(s,LB_FIT_ROW),
    require_local_state_allows(s),require_local_count_upper(s),require_local_count_lower(s)};
  if(!strcmp(name,"local-fit-count-cardinality")) {
    Theorem result=four_color_count_cardinality_operations(s,b.count,b.row,false,target);
    return theory_scratch_return(mark,result);
  }
  bool upper=!strcmp(name,"semantic-upper-default");
  theory_require(upper||!strcmp(name,"semantic-lower-zero"),"unknown semantic bound theorem");
  if(upper) {
    (void)four_color_finitary_fact(s,"local-fit-count-cardinality",X,Y);
    (void)cardinal_natural_value(s,X);
    (void)cardinal_truth(s,"finite-subset-cardinality",X,Y);
    (void)cardinal_truth(s,"finite-subset",X,Y);
    (void)list_truth(s,"list-length-natural",X,Y);
    (void)named(s,"membership-irreflexive",X,Y,false);
  } else (void)named(s,"nat-zero",X,Y,false);
  (void)named(s,"to-nat-identity",X,Y,true);
  FolOperator ops[]={{b.len,0,1},{b.lt,0,2},{b.norm,0,1},{b.natural,0,1},{b.finite,0,1},
    {b.card,0,1},{b.select,2,2},{b.count,0,2},{b.row,0,2},{b.allows,0,2},{b.upper,0,2},{b.lower,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(folds)/sizeof(*folds),ops);
  Symbol goal=get_thm(opened(target,X,Y))->f;
  Theorem result=count_limit(&b,goal,upper);
  fol_operators_end(folds,sizeof(folds)/sizeof(*folds));
  return theory_scratch_return(mark,result);
}

static Theorem box_meet_object_law(DefinitionState *s,bool length) {
  Theorem shape=logic_from_truth(boolean.True,four_color_finitary_fact(s,"part-fit-meet-shape",X,Y));
  Theorem equality;
  if(length)equality=logic_and_right(shape);
  else {
    Theorem valid=logic_and_left(shape);
    ThmBody list=view(get_thm(valid)->y,require_is_list(s));
    equality=use(list_truth(s,"to-list-identity",list.x,Y),valid);
  }
  equality=proof_equation(logic_close(equality));
  ThmBody statement=view(get_thm(equality)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(equality,equality_axioms.Eq,statement.x,statement.y));
}

Theorem four_color_semantic_bound_law(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs) {
  if(four_color_native_predicate_available(name))return four_color_native_predicate(s,name,lhs,rhs);
  ScratchMark mark=theory_scratch_mark();
  bool width=!strcmp(name,"box-meet-length");
  if(width||!strcmp(name,"box-meet-list")) {
    Theorem fact=box_meet_object_law(s,width);
    fact=chain(fol_equal(lhs,get_thm(fact)->out),fact);
    fact=chain(fact,fol_equal(get_thm(fact)->f,rhs));
    return theory_scratch_return(mark,fact);
  }
  Theorem law=proof_equation(four_color_finitary_fact(s,name,X,Y)),result;
  if(four_color_part_mask_read_available(name)||four_color_part_meet_read_available(name)||
     !strcmp(name,"table-band-cons")||!strcmp(name,"table-band-cat")) {
    if(four_color_part_mask_read_available(name)||!strcmp(name,"box-meet-range-unrestricted")) {
      ThmBody rule=view(get_thm(law)->f,boolean.Impl);
      Theorem implication=proof_as_application(law,boolean.Impl,rule.x,rule.y);
      result=proof_symm(eq_conditional_select(logic_eq_symmetry(implication)));
    } else {
      ThmBody eq=view(get_thm(law)->f,equality_axioms.Eq);
      result=eq_eliminate(proof_as_application(law,equality_axioms.Eq,eq.x,eq.y));
    }
  } else if(rhs==boolean.True)result=proof_symm(law);
  else {
    ThmBody implication=view(get_thm(law)->f,boolean.Impl);
    Symbol claim=implication.y;
    /* Select the proved result under the existing guard. No roundedness
     * premise on the witness condition is needed for this direction. */
    Theorem round;
    bool source_map=!strcmp(name,"semantic-source-map");
    if(source_map||!strcmp(name,"semantic-map-root")){
      Symbol conclusion=source_map?four_color_source_bound_require(s,SB_MAP_CONCLUSION):
        four_color_guarded_bound_require(s,GB_MAP_CONCLUSION);
      FolOperator op={conclusion,0,1};FolFold fold;fol_operators_begin(&fold,1,&op);
      Theorem definition=opened(conclusion,X,X);
      definition=chain(fol_equal(claim,get_thm(definition)->out),definition);
      ThmBody point=view(get_thm(definition)->f,boolean.Impl);
      Theorem safe=four_color_guarded_safe_meaning(s,unary(boolean.P1,X));
      definition=chain(definition,proof_congruence(boolean.Impl,safe,proof_refl(point.y)));
      round=chain(definition,proof_symm(logic_round_result(definition)));
      fol_operators_end(&fold,1);
    }else if(!strcmp(name,"semantic-source-root")){
      Symbol vector=four_color_source_bound_require(s,SB_ACTIVE_VECTOR);
      ThmBody args=view(claim,vector);
      Theorem definition=opened(vector,args.x,args.y);
      round=chain(definition,proof_symm(logic_round_result(definition)));
    }else round=logic_proposition(claim);
    Theorem eq=eq_symmetric_values(boolean.True,claim);
    eq=chain(eq,proof_congruence(equality_axioms.Eq,round,proof_refl(boolean.True)));
    eq=chain(eq,eq_round_true(claim));
    eq=chain(eq,proof_symm(round));
    law=proof_as_application(law,boolean.Impl,implication.x,claim);
    result=proof_symm(eq_conditional_select(logic_rewrite_reverse(law,eq)));
  }
  result=chain(fol_equal(lhs,get_thm(result)->out),result);
  result=chain(result,fol_equal(get_thm(result)->f,rhs));
  return theory_scratch_return(mark,result);
}
