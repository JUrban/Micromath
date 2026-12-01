/* Outgoing discharge counts rule positions in the full symmetrized multiset.
 * The public score remains the difference of the two actual outgoing counts. */
#include <string.h>
#include "internal.h"
#include "discharge-count.h"
#include "presentation-logic.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"
#include "bounded-rows.h"
#include "semantic-bounds.h"
#include "structural-laws.h"
#include "natural-fold.h"
#include "local-fit-count.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "definitions/four-color/discharge-score.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/assembly.h"
#include "definitions/four-color/presentation-root.h"
#include "definitions/four-color/uniform-bound.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/hubcap-assembly.h"
#include "definitions/four-color/part-map.h"
#include "definitions/four-color/quiz-match.h"
#include "definitions/four-color/replacements.h"
#include "definitions/four-color/scalar-count.h"
#include "definitions/four-color/spoke.h"
#include "prover/arithmetic/theorems.h"
#include "prover/arithmetic/linear.h"
#include "prover/arithmetic/numerals.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/algebra.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"

static Theorem chain(Theorem a,Theorem b){
 Symbol first=get_thm(a)->f,second=get_thm(b)->out;
 if(first!=second)a=proof_trans(a,fol_equal(first,second));
 return proof_trans(a,b);
}
static Theorem use(Theorem law,Theorem input){
 return fol_apply_bounded(logic_from_truth(get_thm(input)->x,proof_equation(law)),input,NULL);
}
static Theorem under(Symbol g,Theorem eq){return logic_from_truth(g,proof_equation(eq_introduce(eq)));}
static Theorem exact_value(Theorem truth){
 truth=proof_equation(truth);
 ThmBody e=view(get_thm(truth)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(truth,equality_axioms.Eq,e.x,e.y));
}
static Theorem arithmetic_template(DefinitionState *s,const char *name){
 const DefinitionChallenge *c=arithmetic_challenge(name);
 Theorem t=proof_equation(require_arithmetic_theorem(s,c));
 return chain(t,opened(definition_require(s,&c->recipe),X,Y));
}
#include "discharge-fit-geometry.inc"
#include "discharge-converse-range.inc"
#include "discharge-converse-fit.inc"
#include "discharge-converse-c5.inc"
#include "discharge-converse-c4.inc"
#include "discharge-converse-c3.inc"
#include "discharge-converse-c12.inc"
#include "discharge-incoming-count.inc"
#include "discharge-table-count.inc"
#include "discharge-rotation-index.inc"
#include "discharge-aligned-shift.inc"
#include "discharge-aligned-fit.inc"
#include "discharge-map-table.inc"
#include "discharge-catalog-valid.inc"
#include "discharge-score-positions.inc"
#include "discharge-score-arithmetic.inc"
#include "discharge-site-normalization.inc"
#include "discharge-local-score.inc"
#include "discharge-part-equality.inc"
#include "discharge-typed-split.inc"
#include "hubcap-score.inc"
#include "hubcap-local-score.inc"
#include "hubcap-sums.inc"
#include "hubcap-weighted.inc"
#include "discharge-face-charge.inc"
#include "discharge-mirror-charge.inc"
#include "discharge-mirror-prefix.inc"
#include "discharge-mirror-rays.inc"
#include "discharge-mirror-cycle.inc"
#include "discharge-mirror-fan.inc"
#include "discharge-mirror-index.inc"
#include "discharge-mirror-fields.inc"
#include "discharge-mirror-valid.inc"
#include "discharge-mirror-fit.inc"
#include "discharge-comparison.inc"
#include "discharge-comparison-min.inc"
#include "discharge-comparison-sector.inc"
#include "discharge-comparison-fit.inc"
#include "discharge-reflect-index.inc"
#include "discharge-reflect-fit.inc"
#include "discharge-fit-selectors.inc"
#include "discharge-mirror-block-geometry.inc"
#include "discharge-mirror-block-fit.inc"
#include "discharge-mirror-block-count.inc"
#include "uniform-charge.inc"
#include "discharge-face-total.inc"
#include "uniform-source.inc"
#include "uniform-source-coverage.inc"
#include "initial-part.inc"
#include "initial-part-full.inc"

typedef struct {
 DefinitionState *s;
 Symbol nat,finite,card,select,count,row,len,out,face,inverse,at,rec,rules;
} DischargeCount;

static Theorem fit_count_natural(const DischargeCount *v,Symbol formula){
 DefinitionState *s=v->s;ThmBody rule=view(formula,boolean.Impl);Symbol g=rule.x,b=context.Bvar0;
 Symbol filter=term(v->row,b,ctx_lift(Y)),chosen=set_select(X,filter),value=term(v->count,X,Y);
 Theorem number=logic_assume(g);
 Theorem count=use(four_color_finitary_fact(s,"discharge-fit-count-cardinality",X,Y),number);
 Theorem natural_card=use(cardinal_natural_value(s,X),number);
 Theorem natural=fol_eq_rewrite_bounded(number,fol_object_congruence(logic_eq_symmetry(natural_card),unary(v->nat,b)),NULL);
 Theorem finite=fol_rewrite_reverse(natural,opened(v->finite,X,X));
 Theorem bounded=logic_from_truth(g,proof_equation(set_select_subset(X,filter)));
 Theorem selected=use(cardinal_truth(s,"finite-subset",chosen,X),bool_implications_conjoin(finite,bounded));
 Theorem typed=fol_rewrite(selected,opened(v->finite,chosen,chosen));
 count=fol_align_conclusion(count,eq_value(value,unary(v->card,chosen)));
 return fol_align_conclusion(fol_eq_rewrite_bounded(typed,fol_object_congruence(logic_eq_symmetry(count),unary(v->nat,b)),NULL),rule.y);
}

static Theorem lift_pair(Symbol a,Symbol b){
 Symbol pair=term(boolean.Pair,a,b);
 Theorem d=opened(context.Lift,pair,pair);
 d=chain(d,ctx_congruence(boolean.Pair,a,b,context.Tail));
 return chain(d,proof_congruence(boolean.Pair,proof_symm(opened(context.Lift,a,a)),proof_symm(opened(context.Lift,b,b))));
}
static Theorem outgoing_count(const DischargeCount *v,Symbol data,Symbol n){
 Theorem old=opened(v->out,X,Y),count=opened(v->count,n,data);
 ThmBody run=view(get_thm(count)->f,v->rec),branch=view(run.y,conditional.Ite);
 ThmBody row=view(branch.x,v->row);
 Theorem predicate=opened(v->row,row.x,row.y);
 ThmBody arguments=view(data,boolean.Pair),position=view(arguments.y,boolean.Pair);
 Theorem fields=lift_pair(arguments.x,arguments.y);
 Theorem list=proof_diagonal_congruence(boolean.P0,fields),map_args=proof_diagonal_congruence(boolean.P1,fields);
 list=chain(list,fol_equal(get_thm(list)->f,ctx_lift(arguments.x)));
 map_args=chain(map_args,lift_pair(position.x,position.y));
 ThmBody old_step=view(view(get_thm(old)->f,v->rec).y,conditional.Ite);
 ThmBody old_fit=view(old_step.x,require_discharge_map_exact_fit(v->s)),old_pair=view(old_fit.y,boolean.Pair);
 ThmBody new_pair=view(get_thm(map_args)->f,boolean.Pair);
 Theorem location=proof_congruence(boolean.Pair,fol_equal(new_pair.x,old_pair.x),fol_equal(new_pair.y,old_pair.y));
 map_args=chain(map_args,location);
 Symbol at=four_color_structure_require(v->s,SC_AT);
 Theorem value=proof_congruence(at,list,proof_refl(row.x));
 predicate=chain(predicate,proof_congruence(require_discharge_map_exact_fit(v->s),value,map_args));
 Theorem update=proof_congruence(conditional.Ite,predicate,proof_refl(branch.y));
 count=chain(count,proof_congruence(v->rec,proof_refl(run.x),update));
 return chain(old,proof_symm(count));
}

static Theorem outgoing_count_law(const DischargeCount *v,Symbol formula,bool natural){
 DefinitionState *s=v->s;Symbol g=boolean.True;
 Symbol step=unary(v->inverse,unary(v->face,X)),anchor=term(v->at,step,term(v->at,step,Y));
 Symbol data=term(boolean.Pair,v->rules,term(boolean.Pair,X,anchor)),n=unary(v->len,v->rules);
 Theorem number=logic_from_truth(g,list_truth(s,"list-length-natural",v->rules,Y));
 Theorem equation=outgoing_count(v,data,n),result;
 if(natural){
  Theorem typed=use(four_color_finitary_fact(s,"discharge-fit-count-natural",n,data),number);
  result=fol_rewrite_reverse(typed,proof_diagonal_congruence(v->nat,equation));
 }else{
  Theorem counted=use(four_color_finitary_fact(s,"discharge-fit-count-cardinality",n,data),number);
  result=logic_eq_transitive(under(g,equation),counted);
 }
 return logic_close(fol_align_conclusion(result,formula));
}
#include "discharge-outgoing-mirror.inc"

Theorem four_color_discharge_count_theorem(DefinitionState *s,const char *name,Symbol target){
 ScratchMark mark=theory_scratch_mark();
 if(!strcmp(name,"map-discharge-face-charge"))
  return theory_scratch_return(mark,discharge_face_charge_formula(s,target));
 if(!strcmp(name,"discharge-part-normal")){
  (void)four_color_finitary_fact(s,"discharge-part-valid-rows",X,Y);
  (void)list_truth(s,"to-list-identity",X,Y);
  Symbol norm=require_to_discharge_part(s);
  FolOperator operators[]={{norm,0,1},{require_is_list(s),0,1},{require_to_list(s),0,1},{four_color_discharge_require(s,DR_VALID),0,1}};
  FolFold scopes[4];fol_operators_begin(scopes,4,operators);
  ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(goal.x);
  Theorem result=typed_part_identity(s,norm,X,logic_and_left(given),logic_and_right(given));
  result=fol_align_conclusion(result,goal.y);
  fol_operators_end(scopes,4);
  return theory_scratch_return(mark,result);
 }
 if(!strcmp(name,"map-initial-part-fits"))
  return theory_scratch_return(mark,map_initial_part_fits(s,target));
 if(!strcmp(name,"map-initial-sector-fits"))
  return theory_scratch_return(mark,map_initial_sector_fits(s,target));
 if(!strcmp(name,"uniform-charge-range"))
  return theory_scratch_return(mark,uniform_charge_range(s,target));
 if(!strcmp(name,"uniform-source-unsupported"))
  return theory_scratch_return(mark,uniform_source_unsupported(s,target));
 if(!strcmp(name,"uniform-source-case-index"))
  return theory_scratch_return(mark,uniform_source_case_index(s,target));
 if(!strcmp(name,"uniform-source-coverage"))
  return theory_scratch_return(mark,uniform_source_coverage(s,target));
 if(!strcmp(name,"map-discharge-source-at-anchor"))
  return theory_scratch_return(mark,discharge_source_at_anchor(s,target));
 if(!strcmp(name,"map-discharge-charge-cap"))
  return theory_scratch_return(mark,map_discharge_charge_cap(s,target));
 if(!strcmp(name,"hubcap-weighted-aggregation"))
  return theory_scratch_return(mark,hubcap_weighted_aggregation(s,target));
 if(!strcmp(name,"hubcap-weight-sum-meaning"))
  return theory_scratch_return(mark,hubcap_natural_sum(s,target,HC_WEIGHT_SUM,HC_WEIGHT_ROW));
 if(!strcmp(name,"hubcap-positive-sum-meaning"))
  return theory_scratch_return(mark,hubcap_natural_sum(s,target,HC_POS_SUM,HC_POS_ROW));
 if(!strcmp(name,"hubcap-negative-sum-meaning"))
  return theory_scratch_return(mark,hubcap_natural_sum(s,target,HC_NEG_SUM,HC_NEG_ROW));
 if(!strcmp(name,"hubcap-total-sum-meaning"))
  return theory_scratch_return(mark,hubcap_integer_total(s,target));
 if(!strcmp(name,"hubcap-score-map")||!strcmp(name,"hubcap-count-score"))
  return theory_scratch_return(mark,hubcap_score_theorem(s,target,!strcmp(name,"hubcap-count-score")));
 if(!strcmp(name,"discharge-sector-box-same")||!strcmp(name,"discharge-part-box-same"))
  return theory_scratch_return(mark,discharge_part_equality(s,target,!strcmp(name,"discharge-sector-box-same")));
 if(!strcmp(name,"map-discharge-local-score"))
  return theory_scratch_return(mark,discharge_local_map_score(s,target));
 if(!strcmp(name,"discharge-source-normalized")||!strcmp(name,"discharge-target-normalized")||!strcmp(name,"discharge-align-normalized"))
  return theory_scratch_return(mark,discharge_site_normalization(s,target,!strcmp(name,"discharge-align-normalized"),!strcmp(name,"discharge-target-normalized")));
 if(!strcmp(name,"discharge-score-count-bound"))
  return theory_scratch_return(mark,discharge_score_count_bound(s,target));
 if(!strcmp(name,"map-discharge-score-position"))
  return theory_scratch_return(mark,discharge_score_positions(s,target));
 if(!strcmp(name,"map-discharge-charge-same-face")||!strcmp(name,"map-discharge-charge-congruent-faces"))
  return theory_scratch_return(mark,map_discharge_charge_faces(s,target,!strcmp(name,"map-discharge-charge-congruent-faces")));
 if(!strcmp(name,"map-discharge-score-mirror"))
  return theory_scratch_return(mark,discharge_score_mirror(s,target));
 if(!strcmp(name,"map-discharge-charge-mirror"))
  return theory_scratch_return(mark,discharge_charge_mirror(s,target));
 if(!strcmp(name,"discharge-mirror-prefix")||!strcmp(name,"discharge-mirror-rows"))
  return theory_scratch_return(mark,discharge_reoriented_rows(s,target,!strcmp(name,"discharge-mirror-prefix"),false));
 if(!strcmp(name,"discharge-reflect-prefix")||!strcmp(name,"discharge-reflect-rows"))
  return theory_scratch_return(mark,discharge_reoriented_rows(s,target,!strcmp(name,"discharge-reflect-prefix"),true));
 if(!strcmp(name,"discharge-rotation-predecessor"))
  return theory_scratch_return(mark,discharge_rotation_predecessor(s,target));
 if(!strcmp(name,"discharge-reflect-indexed-row"))
  return theory_scratch_return(mark,discharge_reflect_indexed_row(s,target));
 if(!strcmp(name,"discharge-reflect-valid"))
  return theory_scratch_return(mark,discharge_reflect_valid(s,target));
 if(!strcmp(name,"discharge-cyclic-predecessor-inverse"))
  return theory_scratch_return(mark,discharge_cyclic_predecessor_inverse(s,target));
 if(!strcmp(name,"map-discharge-prefix-face-advance"))
  return theory_scratch_return(mark,discharge_prefix_face_advance(s,target));
 if(!strcmp(name,"map-discharge-prefix-predecessor-site"))
  return theory_scratch_return(mark,discharge_prefix_predecessor_site(s,target));
 if(!strcmp(name,"map-discharge-reflect-fit"))
  return theory_scratch_return(mark,discharge_reflect_fit(s,target));
 if(!strcmp(name,"map-discharge-fit-selectors"))
  return theory_scratch_return(mark,discharge_fit_selectors(s,target));
 if(!strcmp(name,"map-discharge-mirror-field-pairs"))
  return theory_scratch_return(mark,discharge_mirror_field_pairs(s,target));
 if(!strcmp(name,"map-discharge-mirror-block-sites"))
  return theory_scratch_return(mark,discharge_mirror_block_sites(s,target));
 if(!strcmp(name,"map-discharge-mirror-block-fit"))
  return theory_scratch_return(mark,discharge_mirror_block_fit(s,target));
 if(!strcmp(name,"map-discharge-mirror-block-count"))
  return theory_scratch_return(mark,discharge_mirror_block_count(s,target));
 if(!strcmp(name,"map-discharge-sym-prefix-count"))
  return theory_scratch_return(mark,discharge_sym_prefix_count(s,target));
 if(!strcmp(name,"map-discharge-outgoing-fit-count"))
  return theory_scratch_return(mark,discharge_outgoing_native_count(s,target));
 if(!strcmp(name,"map-discharge-outgoing-mirror"))
  return theory_scratch_return(mark,discharge_outgoing_mirror(s,target));
 if(!strcmp(name,"discharge-comparison-map-fit"))
  return theory_scratch_return(mark,discharge_comparison_map_fit(s,target));
 if(!strcmp(name,"discharge-fit-count-empty"))
  return theory_scratch_return(mark,discharge_fit_count_empty(s,target));
 if(!strcmp(name,"discharge-fit-count-concat")||!strcmp(name,"discharge-fit-count-cons")){
  ThmBody formula=view(get_thm(opened(target,X,Y))->f,equality_axioms.Eq);
  Theorem value=four_color_map_fit_count_constructor(s,!strcmp(name,"discharge-fit-count-concat"),formula.x,formula.y);
  return theory_scratch_return(mark,eq_introduce(value));
 }
 if(!strcmp(name,"map-discharge-mirror-rays"))
  return theory_scratch_return(mark,discharge_mirror_rays(s,target));
 if(!strcmp(name,"map-discharge-mirror-cycle"))
  return theory_scratch_return(mark,discharge_mirror_cycle(s,target));
 if(!strcmp(name,"map-discharge-mirror-fan"))
  return theory_scratch_return(mark,discharge_mirror_fan(s,target));
 if(!strcmp(name,"map-discharge-mirror-fit"))
  return theory_scratch_return(mark,discharge_mirror_fit(s,target));
 if(!strcmp(name,"discharge-comparison-rows"))
  return theory_scratch_return(mark,discharge_comparison_rows(s,target));
 if(!strcmp(name,"discharge-comparison-minimum"))
  return theory_scratch_return(mark,comparison_minimum(s,target));
 if(!strcmp(name,"discharge-comparison-sector"))
  return theory_scratch_return(mark,discharge_comparison_sector(s,target));
 if(!strcmp(name,"discharge-comparison-cell"))
  return theory_scratch_return(mark,discharge_comparison_cell(s,target));
 if(!strcmp(name,"discharge-comparison-box"))
  return theory_scratch_return(mark,discharge_comparison_box(s,target));
 if(!strcmp(name,"discharge-mirror-indices"))
  return theory_scratch_return(mark,discharge_mirror_indices(s,target));
 if(!strcmp(name,"discharge-mirror-fields"))
  return theory_scratch_return(mark,discharge_mirror_fields(s,target));
 if(!strcmp(name,"discharge-mirror-row-valid"))
  return theory_scratch_return(mark,discharge_mirror_row_valid(s,target));
 if(!strcmp(name,"discharge-mirror-valid"))
  return theory_scratch_return(mark,discharge_mirror_valid(s,target));
 if(!strcmp(name,"discharge-catalog-validity")||!strcmp(name,"discharge-base-validity"))
  return theory_scratch_return(mark,discharge_catalog_validity(s,target,!strcmp(name,"discharge-base-validity")));
 if(!strcmp(name,"discharge-part-validation")||!strcmp(name,"discharge-rule-validation"))
  return theory_scratch_return(mark,discharge_list_validation(s,target,!strcmp(name,"discharge-rule-validation")));
 if(!strcmp(name,"discharge-map-exact-fit-observations"))
  return theory_scratch_return(mark,discharge_exact_observations(s,target));
 if(!strcmp(name,"discharge-map-fit-sector"))
  return theory_scratch_return(mark,discharge_fit_sector(s,target));
 if(!strcmp(name,"discharge-part-positive"))
  return theory_scratch_return(mark,discharge_part_positive(s,target));
 if(!strcmp(name,"discharge-valid-sector"))
  return theory_scratch_return(mark,discharge_valid_sector(s,target));
 if(!strcmp(name,"discharge-converse-spoke-range"))
  return theory_scratch_return(mark,discharge_converse_spoke_range(s,target));
 if(!strcmp(name,"discharge-converse-range"))
  return theory_scratch_return(mark,discharge_converse_range(s,target));
 if(!strcmp(name,"map-discharge-converse-range"))
  return theory_scratch_return(mark,discharge_minimal_converse_range(s,target));
 if(!strcmp(name,"discharge-plain-sector-fit"))
  return theory_scratch_return(mark,discharge_plain_sector_fit(s,target));
 if(!strcmp(name,"discharge-sector-in-range"))
  return theory_scratch_return(mark,discharge_sector_in_range(s,target));
 if(!strcmp(name,"discharge-fit-source-rule"))
  return theory_scratch_return(mark,discharge_fit_source_rule(s,target));
 if(!strcmp(name,"discharge-sector-fields"))
  return theory_scratch_return(mark,discharge_sector_fields(s,target));
 if(!strcmp(name,"discharge-sector-valid-fields"))
  return theory_scratch_return(mark,discharge_sector_valid_fields(s,target));
 if(!strcmp(name,"discharge-part-valid-rows"))
  return theory_scratch_return(mark,discharge_part_valid_rows(s,target));
 if(!strcmp(name,"discharge-typed-split-fields"))
  return theory_scratch_return(mark,discharge_typed_split_fields(s,target));
 if(!strcmp(name,"discharge-typed-split-intervals"))
  return theory_scratch_return(mark,discharge_typed_split_intervals(s,target));
 if(!strcmp(name,"discharge-typed-split-valid-intervals"))
  return theory_scratch_return(mark,discharge_typed_split_valid_intervals(s,target));
 if(!strcmp(name,"discharge-typed-split-retained-location"))
  return theory_scratch_return(mark,discharge_typed_split_retained_location(s,target));
 if(!strcmp(name,"discharge-typed-split-retained-sector"))
  return theory_scratch_return(mark,discharge_typed_split_sector(s,target,false));
 if(!strcmp(name,"discharge-typed-promotion-sector"))
  return theory_scratch_return(mark,discharge_typed_split_sector(s,target,true));
 if(!strcmp(name,"discharge-typed-split-sector-valid"))
  return theory_scratch_return(mark,discharge_typed_split_sector_valid(s,target));
 if(!strcmp(name,"discharge-typed-split-retained-part"))
  return theory_scratch_return(mark,discharge_typed_split_retained_part(s,target));
 if(!strcmp(name,"discharge-typed-split-part-shape"))
  return theory_scratch_return(mark,discharge_typed_split_part_shape(s,target));
 if(!strcmp(name,"discharge-typed-split-good-round")||!strcmp(name,"discharge-typed-split-good-sector-round"))
  return theory_scratch_return(mark,discharge_typed_check_round(s,target,!strcmp(name,"discharge-typed-split-good-sector-round")));
 if(!strcmp(name,"discharge-typed-split-opposite"))
  return theory_scratch_return(mark,discharge_typed_split_opposite(s,target));
 if(!strcmp(name,"discharge-typed-split-valid-part"))
  return theory_scratch_return(mark,discharge_typed_split_valid_part(s,target));
 if(!strcmp(name,"map-discharge-sector-minimum"))
  return theory_scratch_return(mark,map_discharge_sector_minimum(s,target));
 if(!strcmp(name,"map-discharge-sector-cut"))
  return theory_scratch_return(mark,map_discharge_sector_cut(s,target));
 if(!strcmp(name,"map-discharge-sector-raw-cell"))
  return theory_scratch_return(mark,map_discharge_sector_raw_cell(s,target));
 if(!strcmp(name,"map-discharge-typed-split-cell"))
  return theory_scratch_return(mark,map_discharge_typed_split_cell(s,target));
 if(!strcmp(name,"map-discharge-typed-retained-fit"))
  return theory_scratch_return(mark,map_discharge_typed_retained_fit(s,target));
 if(!strcmp(name,"map-discharge-typed-sector-fit"))
  return theory_scratch_return(mark,map_discharge_typed_sector_fit(s,target));
 if(!strcmp(name,"map-discharge-typed-split-fit"))
  return theory_scratch_return(mark,map_discharge_typed_split_fit(s,target));
 if(!strcmp(name,"discharge-typed-promotion-range"))
  return theory_scratch_return(mark,discharge_typed_promotion_range(s,target));
 if(!strcmp(name,"discharge-typed-promotion-location"))
  return theory_scratch_return(mark,discharge_typed_promotion_location(s,target));
 if(!strcmp(name,"discharge-sector-fit-active"))
  return theory_scratch_return(mark,discharge_sector_fit_active(s,target));
 if(!strcmp(name,"discharge-map-sector-constraints"))
  return theory_scratch_return(mark,discharge_map_sector_constraints(s,target));
 if(!strcmp(name,"discharge-converse-c5-fit"))
  return theory_scratch_return(mark,discharge_c5_fit(s,target));
 if(!strcmp(name,"map-discharge-converse-c5-fit"))
  return theory_scratch_return(mark,discharge_minimal_c5_fit(s,target));
 if(!strcmp(name,"map-discharge-converse-c4-fit"))
  return theory_scratch_return(mark,discharge_c4_fit(s,target));
 if(!strcmp(name,"map-discharge-converse-c3-fit"))
  return theory_scratch_return(mark,discharge_c3_fit(s,target));
 if(!strcmp(name,"map-discharge-converse-c12-fit"))
  return theory_scratch_return(mark,discharge_c12_fit(s,target));
 if(!strcmp(name,"map-discharge-converse-fit"))
  return theory_scratch_return(mark,discharge_converse_fit(s,target));
 if(!strcmp(name,"structure-subtract-remainder"))
  return theory_scratch_return(mark,discharge_subtract_remainder(s,target));
 if(!strcmp(name,"discharge-alignment-shift"))
  return theory_scratch_return(mark,prove_alignment_shift(s,target));
 if(!strcmp(name,"map-discharge-source-table"))
  return theory_scratch_return(mark,discharge_source_table_native(s,target));
 if(!strcmp(name,"map-discharge-source-table-exact"))
  return theory_scratch_return(mark,map_discharge_table(s,target,false));
 if(!strcmp(name,"map-discharge-target-table-bound"))
  return theory_scratch_return(mark,map_discharge_table(s,target,true));
 if(!strcmp(name,"map-discharge-aligned-fit"))
  return theory_scratch_return(mark,aligned_map_fit(s,target));
 if(!strcmp(name,"map-discharge-raw-fit-full"))
  return theory_scratch_return(mark,raw_fit_full(s,target));
 if(!strcmp(name,"map-discharge-aligned-anchor"))
  return theory_scratch_return(mark,prove_aligned_anchor(s,target));
 if(!strcmp(name,"discharge-rotation-indices"))
  return theory_scratch_return(mark,discharge_rotation_indices(s,target));
 if(!strcmp(name,"discharge-source-table-count")||!strcmp(name,"discharge-target-table-count"))
  return theory_scratch_return(mark,discharge_filter_count(s,target,!strcmp(name,"discharge-target-table-count")));
 if(!strcmp(name,"map-discharge-incoming-bound"))
  return theory_scratch_return(mark,discharge_incoming_bound(s,target));
 if(!strcmp(name,"map-discharge-outgoing-anchor"))
  return theory_scratch_return(mark,discharge_outgoing_anchor(s,target));
 if(!strcmp(name,"map-discharge-converse-anchor"))
  return theory_scratch_return(mark,discharge_converse_anchor(s,target));
 if(!strcmp(name,"map-discharge-face-step"))
  return theory_scratch_return(mark,discharge_face_step(s,target));
 if(!strcmp(name,"map-discharge-face-back"))
  return theory_scratch_return(mark,discharge_face_back(s,target));
 if(!strcmp(name,"map-discharge-converse-outgoing-site"))
  return theory_scratch_return(mark,discharge_converse_outgoing_site(s,target));
 if(!strcmp(name,"map-discharge-converse-advance"))
  return theory_scratch_return(mark,discharge_converse_advance(s,target));
 DischargeCount v={.s=s,.nat=require_natural(s),.finite=require_finite(s),.card=require_cardinality(s),
  .select=require_select(s),.count=require_map_discharge_fit_count(s),.row=require_map_discharge_fit_row(s),
  .len=require_list_length(s),.out=require_map_discharge_outgoing(s),.face=require_map_face(s),
  .inverse=require_inverse(s),.at=require_graph_apply(s),.rec=require_natural_recursion(s),
  .rules=unary(four_color_discharge_require(s,DR_SYM),require_discharge_base_rules(s))};
 if(!strcmp(name,"discharge-fit-count-cardinality"))
  return theory_scratch_return(mark,four_color_count_cardinality_operations(s,v.count,v.row,false,target));
 bool fit=!strcmp(name,"discharge-fit-count-natural"),natural=!strcmp(name,"map-discharge-outgoing-natural");
 (void)four_color_finitary_fact(s,natural?"discharge-fit-count-natural":"discharge-fit-count-cardinality",X,Y);
 if(fit){(void)cardinal_natural_value(s,X);(void)cardinal_truth(s,"finite-subset",X,Y);}
 (void)list_truth(s,"list-length-natural",X,Y);
 FolOperator ops[]={{v.nat,0,1},{v.finite,0,1},{v.card,0,1},{v.select,2,2},{v.count,0,2},
  {v.len,0,1},{v.out,0,2},{v.face,0,1},{v.inverse,0,1},{v.at,0,2},{v.rec,2,2},
  {four_color_structure_require(s,SC_AT),0,2},{require_discharge_map_exact_fit(s),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Symbol statement=get_thm(opened(target,X,Y))->f;
 Theorem result=fit?fit_count_natural(&v,statement):outgoing_count_law(&v,statement,natural);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return theory_scratch_return(mark,result);
}
