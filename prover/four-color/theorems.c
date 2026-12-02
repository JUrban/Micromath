#include "definitions/four-color/witnesses.h"
#include "definitions/four-color/decoded.h"
#include "definitions/four-color/matching-code.h"
#include "definitions/four-color/masks.h"
#include "prover/lists/theorems.h"
#include "prover/sets/theorems.h"
#include "definitions/four-color/interpreters.h"
#include "prover/logic/boolean-prover.h"
#include "internal.h"
#include "prover/sets/graphs.h"
#include <string.h>
#include "theorems.h"
#include "interpreter-laws.h"
#include "color-bits.h"
#include "color-words.h"
#include "palette.h"
#include "mask-program.h"
#include "predecessor-laws.h"
#include "matching-folds.h"
#include "counted-trace.h"
#include "support-coloring.h"
#include "semantic-bounds.h"
#include "part-fit.h"
#include "part-map.h"
#include "discharge-count.h"

Theorem four_color_occurrence_cone_fields(DefinitionState *,Symbol);
Theorem four_color_occurrence_cone_node(DefinitionState *,Symbol);
Theorem four_color_occurrence_cone_faces(DefinitionState *,Symbol);
Theorem four_color_occurrence_cone_geometry(DefinitionState *,Symbol);
Theorem four_color_occurrence_cone_component(DefinitionState *,Symbol);
Theorem four_color_occurrence_cone_counts(DefinitionState *,Symbol);
Theorem four_color_occurrence_cone_eligible(DefinitionState *,Symbol);
#include "local-fit-count.h"
#include "quiz-geometry.h"
#include "quiz-support.h"
#include "prover/sets/boolean-support.h"
#include "prover/core/lemma-store.h"
#include "prover/core/setup.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include "prover/logic/ite-rewrite.h"
#include "definitions/lists.h"
#include "definitions/auxiliary.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"

Theorem four_color_normalization_identity(Symbol normal,Symbol value) {
  Theorem def=opened(normal,value,value);
  ThmBody d=view(get_thm(def)->f,conditional.Ite);
  ThmBody choices=view(d.y,boolean.Pair);
  theory_require(choices.x==value,"normalization identity branch");
  Theorem t=proof_trans(ite_same_then(d.x,value,choices.y,value),ite_diagonal(d.x,value));
  t=conditional_predicate_with_round(conditional_selection(d.x,ite(d.x,value,choices.y),value,t),logic_proposition(d.x));
  Theorem eq=logic_from_truth(d.x,proof_equation(eq_introduce(def)));
  return logic_eq_transitive(eq,t);
}
static Theorem normalize_idempotent(Symbol normal) {
  fol_prove_unary(normal);FolFold fold;fol_fold_begin(&fold,normal);
  Theorem d=opened(normal,X,X),z=opened(normal,boolean.False,boolean.False);
  ThmBody branch=view(get_thm(d)->f,conditional.Ite),zero=view(get_thm(z)->f,conditional.Ite);
  ThmBody choices=view(branch.y,boolean.Pair),zs=view(zero.y,boolean.Pair);
  theory_require(choices.x==X&&choices.y==boolean.False&&zs.x==boolean.False&&zs.y==boolean.False,"zero-default normalizer");
  z=proof_trans(z,ite_diagonal(zero.x,boolean.False));
  Theorem t=proof_diagonal_congruence(normal,d);
  t=proof_trans(t,fol_ite_argument(normal,branch.x,X,boolean.False,X,false));
  t=proof_trans(t,ite_rewrite(proof_refl(branch.x),d,z));
  t=proof_trans(t,ite_same_then(branch.x,X,boolean.False,boolean.False));
  t=proof_trans(t,proof_symm(d));fol_fold_end(&fold);
  return proof_equation(eq_introduce(t));
}
static Theorem extension_witness(DefinitionState*s) {
 Symbol ext=require_diagram_extension_at_trace(s),space=require_trace_space(s),len=require_list_length(s),color=require_four_coloring(s),trace=require_diagram_trace(s),f=unary(boolean.P0,Y),t=unary(boolean.P1,Y);
 FolOperator ops[]={{require_function_graph(s),2,2},{color,0,2},{trace,0,2},{space,0,1},{len,0,1}};FolFold folds[5];fol_operators_begin(folds,5,ops);
 Symbol valid=set_in(t,unary(space,unary(len,boolean.P1))),proper=term(color,boolean.P0,f),same=eq_value(term(trace,X,f),t),guard=both(valid,both(proper,same));
 Theorem h=logic_assume(guard),d=opened(ext,X,t);ThmBody rhs=view(get_thm(d)->f,boolean.And);
 Theorem witness=fol_exists_intro(rhs.y,f,logic_and_right(h));
 Theorem result=fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(h),witness),d);fol_operators_end(folds,5);return result;
}
static Theorem seed_good_at(DefinitionState *s) {
  Symbol ext=require_diagram_extension_at_trace(s),good=require_diagram_good_at_trace(s),closed=require_kempe_closed(s),
    trace=require_to_trace(s),space=require_trace_space(s),len=require_list_length(s),raw=require_diagram_extension_at_trace(s);
  /* Prepare named transport once; keep all mathematical operations folded. */
  FolOperator ops[]={{require_select(s),2,2},{sets.Image,2,2},{require_function_graph(s),2,2},
    {ext,0,2},{good,0,2},{closed,0,2},{trace,0,1},{space,0,1},{len,0,1},{raw,0,2}};
  FolFold folds[10];fol_operators_begin(folds,10,ops);
  Symbol g=term(ext,X,Y);
  Theorem gooddef=opened(good,X,Y);
  ThmBody gd=view(get_thm(gooddef)->f,boolean.And);
  Symbol t=Y;
  Theorem witness=logic_assume(g);
  Theorem valid=logic_and_left(fol_rewrite(witness,opened(raw,X,t)));
  Symbol p=fol_witness(gd.y,false);
  Theorem evaluated=fol_evaluate(p,view(gd.y,quantifiers.AllImpl).x);
  Symbol premise=get_thm(evaluated)->f;
  Symbol h=both(g,premise);
  Theorem member=logic_and_right(logic_and_right(logic_assume(h)));
  Symbol body=view(gd.y,quantifiers.AllImpl).y;
  Symbol ex=get_thm(fol_evaluate(p,body))->f;
  Theorem exists=fol_exists_intro(ex,t,bool_implications_conjoin(member,logic_weaken(h,witness)));
  Theorem all=fol_all_intro(gd.y,logic_curry(exists));
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(valid,all),gooddef);
  fol_operators_end(folds,10);return result;
}
static Theorem seed_good(DefinitionState *s) {
 const DefinitionChallenge*c=four_color_finitary_challenge("diagram-extension-at-good");
 Theorem t=require_four_color_finitary_theorem(s,c);Symbol statement=definition_require(s,&c->recipe);
 t=proof_trans(proof_equation(t),opened(statement,X,Y));
 Symbol trace=unary(require_to_trace(s),Y),goodraw=require_diagram_good_at_trace(s),good=require_diagram_good(s),ext=require_diagram_extends(s);
 FolOperator ops[]={{require_select(s),2,2},{sets.Image,2,2},{require_function_graph(s),2,2},{require_diagram_extension_at_trace(s),0,2},{require_kempe_closed(s),0,2},{require_to_trace(s),0,1},{require_trace_space(s),0,1},{require_list_length(s),0,1}};FolFold folds[8];fol_operators_begin(folds,8,ops);
 FolFold gf;fol_fold_begin(&gf,goodraw);
 t=proof_equation(proof_template_instantiate(t,X,trace));
 fol_fold_end(&gf);
 Theorem lhs=opened(ext,X,Y),rhs=fol_equal(term(good,X,Y),term(goodraw,X,trace));
 Theorem bridge=proof_congruence(boolean.Impl,lhs,rhs);
 FolFold expose;fol_unfold_begin(&expose,require_diagram_extension_at_trace(s));
 t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(bridge)->f));fol_fold_end(&expose);
 t=proof_trans(t,proof_symm(bridge));fol_operators_end(folds,8);return t;
}
static Theorem interpreter_empty(DefinitionState*s,Symbol op) {
  Theorem d=opened(op,boolean.False,Y);
  return eq_introduce(proof_trans(d,four_color_recursion_at_empty(s,get_thm(d)->f)));
}
typedef struct {DefinitionState *s;const DefinitionChallenge *c;Symbol target;} Request;
Theorem four_color_contract_lift(DefinitionState *,const char *,Symbol);
Theorem four_color_contract_endpoints(DefinitionState *,const char *,Symbol);
Theorem four_color_contract_sparse(DefinitionState *,const char *,Symbol);
Theorem four_color_minimal_charge_baseline(DefinitionState *,Symbol);
Theorem four_color_face_partition_theorem(DefinitionState *,const char *,Symbol);
static Theorem build(void *data) {
  Request *r=data;axioms_prove_metadata();Theorem result;
  const char *n=r->c->name;
  if(!strncmp(n,"degree-range-",13))result=four_color_degree_range_theorem(r->s,n,r->target);
  else if(!strncmp(n,"excluded-degree-",16))result=four_color_assembly_law(r->s,n,r->target);
  else if(!strcmp(n,"map-minimal-charge-baseline"))result=four_color_minimal_charge_baseline(r->s,r->target);
  else if(!strcmp(n,"map-face-partition")||!strcmp(n,"map-face-representative")||
          !strcmp(n,"map-discharge-class-charge")||!strcmp(n,"map-discharge-score-conservation")||
          !strcmp(n,"map-discharge-face-total")||!strcmp(n,"minimal-positive-charge"))
    result=four_color_face_partition_theorem(r->s,n,r->target);
  else if(!strncmp(n,"part-fit-",9)||!strcmp(n,"local-table-prefix")||!strcmp(n,"local-align-prefix")||
    !strcmp(n,"local-table-map")||!strcmp(n,"box-align-length")||!strcmp(n,"box-align-at")||!strcmp(n,"box-align-range"))
    result=four_color_part_fit_theorem(r->s,n,r->target);
  else if(!strncmp(n,"local-fit-count-",16)&&strcmp(n,"local-fit-count-cardinality")&&strcmp(n,"local-fit-count-zero-image"))
    result=four_color_local_fit_count_theorem(r->s,n,r->target);
  else if(four_color_semantic_bound_law_available(n)||!strcmp(n,"local-fit-count-cardinality")||
      !strcmp(n,"local-fit-count-zero-image")||!strcmp(n,"local-exclusions-cover-image")||!strncmp(n,"local-table-band-",17))
    result=four_color_semantic_bound_theorem(r->s,n,r->target);
  else if(!strncmp(n,"map-quiz-",9)||!strncmp(n,"map-face-cycle-",15))result=four_color_quiz_geometry(r->s,n,r->target);
  else if(!strncmp(n,"quiz-checked-",13)||!strncmp(n,"quiz-occurrence-",16)||!strncmp(n,"quiz-source-",12)||!strcmp(n,"quiz-match-occurrence"))
   result=four_color_quiz_support(r->s,n,r->target);
  else if(!strcmp(n,"indexed-cycle-valid")||!strcmp(n,"indexed-cycle-membership")||!strcmp(n,"indexed-structure-dense"))
   result=four_color_map_foundation(r->s,n,r->target);
  else if(!strncmp(n,"structure-quiz-",15))result=four_color_map_foundation(r->s,n,r->target);
  else if(!strncmp(n,"map-degree-",11)||!strncmp(n,"discharge-box-",14))result=four_color_part_map_theorem(r->s,n,r->target);
  else if(!strcmp(n,"map-discharge-c4-rotations")||!strcmp(n,"map-discharge-c4-faces")||!strncmp(n,"map-discharge-c4-wrap-",22)||
    !strcmp(n,"map-discharge-c12-faces")||!strncmp(n,"map-discharge-c12-wrap-",23))
    result=four_color_quiz_geometry(r->s,n,r->target);
  else if(!strncmp(n,"discharge-fit-count-",20)||!strncmp(n,"map-discharge-",14)||!strncmp(n,"uniform-source-",15)||!strcmp(n,"discharge-map-exact-fit-observations")||
          !strcmp(n,"discharge-map-fit-sector")||!strcmp(n,"discharge-part-positive")||!strcmp(n,"discharge-valid-sector")||
          !strncmp(n,"discharge-converse-",19)||!strcmp(n,"discharge-plain-sector-fit")||
          !strncmp(n,"discharge-sector-",17)||!strncmp(n,"discharge-typed-split-",22)||
          !strncmp(n,"discharge-typed-promotion-",26)||!strcmp(n,"discharge-part-valid-rows")||!strcmp(n,"discharge-part-normal")||
          !strcmp(n,"discharge-fit-source-rule")||!strcmp(n,"discharge-map-sector-constraints")||
          !strcmp(n,"discharge-source-normalized")||!strcmp(n,"discharge-target-normalized")||!strcmp(n,"discharge-align-normalized")||
          !strncmp(n,"discharge-mirror-",17)||!strncmp(n,"discharge-comparison-",21)||
          !strncmp(n,"discharge-reflect-",18)||!strcmp(n,"discharge-rotation-predecessor")||!strcmp(n,"discharge-cyclic-predecessor-inverse")||
          !strcmp(n,"discharge-base-validity")||
          !strcmp(n,"discharge-score-count-bound")||!strcmp(n,"discharge-catalog-validity")||!strcmp(n,"hubcap-weight-sum-meaning")||!strcmp(n,"hubcap-positive-sum-meaning")||
          !strcmp(n,"hubcap-negative-sum-meaning")||!strcmp(n,"hubcap-total-sum-meaning")||!strcmp(n,"hubcap-weighted-aggregation")||!strcmp(n,"map-discharge-charge-cap")||!strcmp(n,"uniform-charge-range")||!strcmp(n,"map-initial-sector-fits")||!strcmp(n,"map-initial-part-fits")||!strcmp(n,"hubcap-score-map")||!strcmp(n,"hubcap-count-score")||!strcmp(n,"discharge-part-box-same")||!strcmp(n,"discharge-part-validation")||!strcmp(n,"discharge-rule-validation")||
          !strcmp(n,"discharge-source-table-count")||!strcmp(n,"discharge-target-table-count")||
          !strcmp(n,"structure-subtract-remainder")||!strcmp(n,"discharge-rotation-indices")||!strcmp(n,"discharge-alignment-shift"))
    result=four_color_discharge_count_theorem(r->s,n,r->target);
  else if(!strncmp(n,"presentation-",13))result=four_color_presentation_logic(r->s,n,r->target);
  else if(!strncmp(n,"color-program-identity",22))result=eq_introduce(four_color_program_identity(r->s,
      !strcmp(n,"color-program-identity-emit")?0:!strcmp(n,"color-program-identity-advance")?1:2));
  else if(!strcmp(n,"color-program-state-cons"))result=four_color_program_state_cons(r->s);
  else if(!strcmp(n,"color-program-cons"))result=eq_introduce(four_color_program_cons(r->s));
  else if(!strcmp(n,"color-mask-action-empty")||!strcmp(n,"color-mask-action-shape"))result=four_color_mask_action_bases(r->s,!strcmp(n,"color-mask-action-shape"));
  else if(!strcmp(n,"color-mask-action-cons"))result=four_color_mask_action_cons(r->s);
  else if(!strcmp(n,"color-mask-program-empty"))result=four_color_mask_program_empty_tables(r->s);
  else if(!strcmp(n,"color-mask-program-bits"))result=four_color_mask_program_bits(r->s);
  else if(!strcmp(n,"color-mask-program-normalized"))result=eq_introduce(four_color_mask_program_normalized(r->s));
  else if(!strcmp(n,"color-mask-program-decomposition"))result=eq_introduce(four_color_mask_program_decomposition(r->s));
  else if(!strcmp(n,"color-nonzero-membership"))result=eq_introduce(four_color_nonzero_membership(r->s,X));
  else if(!strcmp(n,"color-mask-program-rows"))result=four_color_mask_program_rows(r->s);
  else if(!strcmp(n,"color-mask-program-empty-tail"))result=four_color_mask_program_empty_tail(r->s);
  else if(!strcmp(n,"color-mask-program-advance"))result=four_color_mask_program_advances(r->s);
  else if(!strcmp(n,"color-mask-program-emit"))result=four_color_mask_program_emits(r->s);
  else if(!strcmp(n,"color-program-normalized"))result=eq_introduce(four_color_program_normalized(r->s));
  else if(!strcmp(n,"color-mask-program-action"))result=four_color_mask_program_actions(r->s);
  else if(!strcmp(n,"color-predecessors-round"))result=four_color_predecessors_rounds(r->s);
  else if(!strcmp(n,"color-xor-prefix-zero"))result=proof_equation(eq_introduce(four_color_xor_prefix_zero(r->s)));
  else if(!strcmp(n,"color-xor-prefix-head"))result=four_color_xor_prefix_head(r->s);
  else if(!strcmp(n,"color-trace-xor-empty"))result=proof_equation(eq_introduce(four_color_trace_xor_empty(r->s)));
  else if(!strcmp(n,"color-trace-xor-cons"))result=proof_equation(eq_introduce(four_color_trace_xor_cons(r->s)));
  else if(!strcmp(n,"color-trace-xor-closed"))result=proof_equation(eq_introduce(four_color_trace_xor_closed(r->s)));
  else if(!strcmp(n,"color-active-count-empty"))result=proof_equation(eq_introduce(four_color_active_count_empty(r->s)));
  else if(!strcmp(n,"color-active-count-cons"))result=proof_equation(eq_introduce(four_color_active_count_cons(r->s)));
  else if(!strcmp(n,"color-count-zero-length"))result=proof_equation(eq_introduce(four_color_count_zero_length(r->s)));
  else if(!strcmp(n,"color-count-zero-ticks"))result=four_color_count_zero_ticks(r->s);
  else if(!strcmp(n,"color-trace-xor-normalized"))result=proof_equation(eq_introduce(four_color_trace_xor_normalized(r->s)));
  else if(!strcmp(n,"color-trace-support-cons"))result=proof_equation(eq_introduce(four_color_trace_support_cons(r->s)));
  else if(!strcmp(n,"color-xor-target"))result=four_color_xor_target(r->s);
  else if(!strcmp(n,"color-count-cons-components"))result=proof_equation(eq_introduce(four_color_count_cons_components(r->s)));
  else if(!strcmp(n,"color-count-fixed-heads"))result=four_color_count_fixed_heads(r->s);
  else if(!strcmp(n,"color-count-positive"))result=proof_equation(eq_introduce(four_color_count_positive(r->s)));
  else if(!strcmp(n,"color-count-positive-ticks"))result=four_color_count_positive_ticks(r->s);
  else if(!strcmp(n,"color-predecessors-palette"))result=four_color_predecessors_palettes(r->s);
  else if(!strcmp(n,"color-predecessors-semantic"))result=four_color_predecessors_semantics(r->s);
  else if(!strcmp(n,"color-sufficient-flips"))result=four_color_sufficient_tables(r->s);
  else if(!strcmp(n,"color-predecessors-cons")||!strcmp(n,"color-predecessors-append"))result=four_color_predecessors_constructors(r->s,!strcmp(n,"color-predecessors-append"));
  else if(!strcmp(n,"color-mask-program-cons"))result=eq_introduce(four_color_mask_program_cons(r->s));
  else if(!strncmp(n,"color-reverse-index-",20))result=four_color_mask_index(r->s,n);
  else if(!strcmp(n,"color-mask-selection-member"))result=eq_introduce(four_color_mask_selection_member(r->s));
  else if(!strcmp(n,"color-mask-bit-member"))result=eq_introduce(four_color_mask_bit_member(r->s));
  else if(!strcmp(n,"color-mask-valid-selection"))result=four_color_mask_valid_selection(r->s);
  else if(!strcmp(n,"color-mask-trace"))result=four_color_mask_trace_tables(r->s);
  else if(!strncmp(n,"color-mask-",11)||!strcmp(n,"color-code-head-cons")||!strcmp(n,"color-code-append-normalized")||!strcmp(n,"color-code-append-cons")||!strncmp(n,"color-chord-rows-",17))result=four_color_mask_constructor(r->s,n);
  else if(!strcmp(n,"diagram-model-definition"))result=eq_introduce(four_color_model_definition(r->s));
  else if(!strcmp(n,"diagram-path-cons"))result=eq_introduce(four_color_path_cons(r->s));
  else if(!strcmp(n,"diagram-observation-cons"))result=four_color_observation_conses(r->s);
  else if(!strcmp(n,"diagram-compatibility-cons"))result=four_color_compatibility_conses(r->s);
  else if(!strcmp(n,"diagram-weighted-recurrences"))result=four_color_weighted_recurrences(r->s);
  else if(!strcmp(n,"diagram-trace-selectors"))result=four_color_trace_selectors(r->s);
  else if(!strcmp(n,"diagram-weighted-bases"))result=four_color_weighted_bases(r->s);
  else if(!strcmp(n,"diagram-scan-cons"))result=eq_introduce(four_color_weighted_scan_cons(r->s));
  else if(!strcmp(n,"diagram-scan-scale"))result=eq_introduce(four_color_weighted_scan_scale(r->s));
  else if(!strcmp(n,"diagram-weighted-scale"))result=eq_introduce(four_color_weighted_scale(r->s));
  else if(!strcmp(n,"diagram-weighted-step-scale"))result=eq_introduce(four_color_weighted_step_scale(r->s));
  else if(!strcmp(n,"diagram-weighted-trace"))result=eq_introduce(four_color_weighted_trace(r->s));
  else if(!strcmp(n,"diagram-weighted-cons"))result=eq_introduce(four_color_weighted_cons(r->s));
  else if(!strcmp(n,"diagram-fold-concat"))result=four_color_interpreter_concats(r->s);
  else if(!strcmp(n,"diagram-fold-cons"))result=four_color_interpreter_conses(r->s);
  else if(!strcmp(n,"diagram-check-cons"))result=eq_introduce(four_color_interpreter_cons(r->s,FC_INTERPRETER_CHECK,0));
  else if(!strcmp(n,"diagram-fold-singleton"))result=four_color_interpreter_singletons(r->s);
  else if(!strcmp(n,"diagram-fold-empty"))result=four_color_interpreter_bases(r->s,0);
  else if(!strcmp(n,"diagram-weighted-empty"))result=four_color_interpreter_bases(r->s,1);
  else if(!strcmp(n,"diagram-compatibility-empty"))result=four_color_interpreter_bases(r->s,2);
  else if(!strcmp(n,"diagram-observation-empty"))result=four_color_interpreter_bases(r->s,3);
  else if(!strcmp(n,"bulk-readback"))result=eq_introduce(four_color_bulk_readback(r->s));
  else if(!strcmp(n,"bulk-readback-block"))result=four_color_bulk_readback_block(r->s);
  else if(!strcmp(n,"bulk-range-length"))result=four_color_bulk_range_length(r->s);
  else if(!strcmp(n,"bulk-list-valid"))result=four_color_bulk_list_valid(r->s);
  else if(!strcmp(n,"bulk-fold-default"))result=four_color_bulk_default(r->s);
  else if(!strcmp(n,"bulk-rule-fork"))result=eq_introduce(four_color_bulk_rule_fork(r->s));
  else if(!strcmp(n,"bulk-fold-fork"))result=eq_introduce(four_color_bulk_fold_fork(r->s));
  else if(!strcmp(n,"bulk-fold-agreement"))result=four_color_bulk_agreement(r->s);
  else if(!strcmp(n,"bulk-fold-solution"))result=four_color_bulk_solution(r->s);
  else if(!strcmp(n,"bulk-rule-leaf"))result=eq_introduce(four_color_bulk_rule_leaf(r->s));
  else if(!strcmp(n,"bulk-fold-leaf"))result=eq_introduce(four_color_bulk_fold_leaf(r->s));
  else if(!strcmp(n,"bulk-fold-valuation"))result=four_color_bulk_valuation(r->s);
  else if(!strcmp(n,"bulk-rule-locality"))result=four_color_bulk_rule_locality(r->s);
  else if(!strcmp(n,"embedding-mirror-kernel-step")||!strcmp(n,"embedding-mirror-preembedding")||
          !strcmp(n,"embedding-mirror-occurrence")||!strcmp(n,"embedding-occurs-normal-ring"))
    result=four_color_embedding_transport(r->s,n,r->target);
  else if(!strcmp(n,"map-ring-kernel-face-closed")||!strcmp(n,"map-ring-kernel-face-contained")||!strcmp(n,"embedding-occurs-face-image")||
          !strcmp(n,"embedding-occurs-face-injective")||!strcmp(n,"embedding-occurs-central-triangle")||
          !strcmp(n,"embedding-occurs-central-cover")||!strcmp(n,"embedding-occurs-central-walk")||
          !strcmp(n,"embedding-occurs-central-edge")||!strcmp(n,"embedding-occurs-central-cycle")||
          !strcmp(n,"embedding-occurs-exceptional-proper")||!strcmp(n,"embedding-occurs-oriented-exception")||
          !strcmp(n,"embedding-occurs-rooted-exception")||!strcmp(n,"embedding-occurs-splice-data")||
          !strcmp(n,"embedding-occurs-second-child-nohit")||!strcmp(n,"embedding-occurs-second-child-contact")||
          !strcmp(n,"embedding-occurs-first-child")||!strcmp(n,"embedding-occurs-exception-descent")||
          !strcmp(n,"embedding-occurs-kernel-edge-preserving")||!strcmp(n,"embedding-occurs-kernel-face-step")||
          !strcmp(n,"embedding-occurs-kernel-face-predecessor")||!strcmp(n,"embedding-kernel-face-predecessor")||
          !strcmp(n,"map-ring-kernel-node-cubic")||!strcmp(n,"embedding-central-edge-typed")||!strcmp(n,"embedding-central-carrier")||
          !strcmp(n,"embedding-occurs-lift-face-dart")||!strcmp(n,"embedding-occurs-kernel-rlink")||!strcmp(n,"embedding-occurs-kernel-path-image")||
          !strcmp(n,"embedding-occurs-hom-ring-intro")||!strcmp(n,"embedding-occurs-hom-ring-proper")||!strcmp(n,"embedding-hom-face-labels")||
          !strcmp(n,"embedding-occurs-mirror-kernel-word-image")||!strcmp(n,"embedding-occurs-hom-ring-closing-image")||
          !strcmp(n,"embedding-occurs-kernel-path-prefix-mates")||!strcmp(n,"embedding-occurs-hom-ring-reverse")||
          !strcmp(n,"embedding-occurs-kernel-path-collision")||!strcmp(n,"embedding-occurs-short-hom-ring-side")||
          !strcmp(n,"embedding-occurs-empty-hom-ring-contact")||!strcmp(n,"embedding-occurs-hom-ring-reflect-link")||
          !strcmp(n,"embedding-occurs-empty-hom-ring-child")||!strcmp(n,"embedding-occurs-empty-hom-ring-close")||
          !strcmp(n,"embedding-occurs-spoke-link-lift")||!strcmp(n,"embedding-occurs-spoke-link-close")||
          !strcmp(n,"embedding-occurs-pentagon-hom-ring-close")||!strcmp(n,"embedding-occurs-short-hom-ring-close")||
          !strcmp(n,"embedding-occurs-kernel-full-path")||!strcmp(n,"embedding-occurs-kernel-full")||
          !strcmp(n,"embedding-occurs-kernel-injective"))
    result=four_color_occurrence_faces(r->s,n,r->target);
  else if(!strncmp(n,"embedding-patch-perimeter-",26)||!strcmp(n,"embedding-patch-kernel-radius-path")||
          !strncmp(n,"embedding-patch-off-perimeter-",30)||!strcmp(n,"embedding-patch-kernel-off-perimeter")||!strcmp(n,"embedding-patch-disk-data")||!strcmp(n,"embedding-patch-disk-coloring")||!strcmp(n,"embedding-patch-disk-colors")||
          !strcmp(n,"embedding-patch-kernel-incidence-bounds")||!strncmp(n,"embedding-patch-source-",23)||!strcmp(n,"embedding-patch-contract-disk-colors")||
          !strcmp(n,"embedding-patch-kernel-mate-off")||!strcmp(n,"embedding-patch-disk-face-membership")||
          !strcmp(n,"map-contract-ring-empty-child")||!strcmp(n,"map-contract-ring-rooted-interior")||
          !strcmp(n,"map-contract-ring-nontrivial")||!strcmp(n,"map-contract-ring-tail-injection")||
          !strcmp(n,"map-contract-ring-length")||!strcmp(n,"map-contract-ring-five")||
          !strcmp(n,"map-short-contract-no-ring")||!strcmp(n,"map-rlink-ring-reverse-proper")||
          !strcmp(n,"map-snip-pentagon-center-band")||!strcmp(n,"map-contract-ring-endpoint-band")||
          !strcmp(n,"map-contract-triad-band-impossible")||!strcmp(n,"map-four-contract-no-ring")||
          !strcmp(n,"map-valid-contract-no-ring"))
    result=four_color_embedding_perimeter(r->s,n,r->target);
  else if(!strncmp(n,"embedding-occurs-extension-",27))
    result=four_color_embedding_extension(r->s,n,r->target);
  else if(!strcmp(n,"embedding-occurs-patch-footprint")||!strcmp(n,"embedding-occurs-actual-patch")||!strcmp(n,"embedding-occurs-remainder-geometry")||
          !strcmp(n,"embedding-occurs-contract-node-relation")||!strcmp(n,"embedding-occurs-contract-basic")||
          !strcmp(n,"embedding-occurs-contract-face-forward")||!strcmp(n,"embedding-occurs-contract-kernel-face")||
          !strcmp(n,"embedding-occurs-contract-triad")||!strcmp(n,"embedding-occurs-ambient-valid-contract")||
          !strcmp(n,"embedding-occurs-contract-remainder-coloring")||!strcmp(n,"embedding-occurs-contract-source-coloring")||
          !strcmp(n,"embedding-occurs-contract-patch-trace"))
    result=four_color_embedding_patch(r->s,n,r->target);
  else if(!strcmp(n,"embedding-occurs-exterior-closed")||!strcmp(n,"map-perimeter-exterior-seam")||
          !strcmp(n,"patch-reverse-involution")||!strcmp(n,"embedding-occurs-seam-glue")||!strcmp(n,"embedding-occurs-exterior-orientation")||
          !strcmp(n,"embedding-occurs-contract-exterior-trace"))
    result=four_color_embedding_cotrace(r->s,n,r->target);
  else if(!strcmp(n,"map-diagram-coloring-pullback")||!strcmp(n,"embedding-occurs-diagram-good-contradiction")||
          !strcmp(n,"encoding-diagram-labeling")||!strcmp(n,"encoding-occurs-good-contradiction")||!strcmp(n,"encoding-contract-graph-coloring")||
          !strcmp(n,"encoding-occurrence-coloring-witness")||!strcmp(n,"encoding-occurrence-code-valid")||
          !strcmp(n,"encoding-occurrence-normalize-candidate")||!strcmp(n,"encoding-color-edge-rule"))
    result=four_color_embedding_diagram(r->s,n,r->target);
  else if(!strcmp(n,"configuration-exclusion-witness"))
    result=four_color_configuration_exclusion_witness(r->s);
  else if(!strcmp(n,"encoding-occurrence-transport"))
    result=four_color_encoding_occurrence_transport(r->s);
  else if(!strncmp(n,"map-contract-edge-",18)||!strcmp(n,"map-contract-residual-no-ring"))
    result=four_color_contract_edge(r->s,n,r->target);
  else if(!strcmp(n,"map-walkup-f-face-surgery"))
    result=four_color_walkup_face_surgery(r->s,r->target);
  else if(!strcmp(n,"map-contract-joined-face-class")||!strcmp(n,"map-contract-lift-coloring")||
          !strcmp(n,"map-contract-coloring-under-bound")||!strcmp(n,"map-valid-contract-coloring"))
    result=four_color_contract_lift(r->s,n,r->target);
  else if(!strcmp(n,"map-contract-coloring-face-orbit"))
    result=four_color_snip_region(r->s,n,r->target);
  else if(!strcmp(n,"contract-endpoints-cons")||!strcmp(n,"contract-endpoints-list")||!strcmp(n,"contract-endpoints-range")||
          !strcmp(n,"contract-endpoints-normalized")||!strcmp(n,"contract-endpoints-support")||!strcmp(n,"contract-endpoints-edge")||
          !strcmp(n,"contract-endpoints-map")||!strcmp(n,"map-contract-residual-word")||!strcmp(n,"map-contract-residual-endpoints"))
    result=four_color_contract_endpoints(r->s,n,r->target);
  else if(!strcmp(n,"map-sparse-index")||!strcmp(n,"map-sparse-node-separated")||!strcmp(n,"map-sparse-map"))
    result=four_color_contract_sparse(r->s,n,r->target);
  else if(!strcmp(n,"structure-diagram-label-rows")||!strcmp(n,"structure-diagram-face-representatives")||
          !strcmp(n,"sparse-structure-soundness"))
    result=four_color_map_foundation(r->s,n,r->target);
  else if(!strncmp(n,"embedding-mirror-",17))result=four_color_embedding_mirror(r->s,n);
  else if(!strncmp(n,"embedding-",10))result=four_color_embedding_theorem(r->s,n);
  else if(!strcmp(n,"reflection-rows")||!strcmp(n,"reflection-ring")||
          !strcmp(n,"reflection-map")||!strcmp(n,"reflection-patch")||!strcmp(n,"reflection-soundness"))
    result=four_color_reflection_theorem(r->s,n);
  else if(!strncmp(n,"patch-glue-",11))result=four_color_patch_coloring(r->s,n,r->target);
  else if(!strncmp(n,"patch-restrict-",15)||!strcmp(n,"patch-disk-color-face"))
    result=four_color_patch_restriction(r->s,n,r->target);
  else if(!strcmp(n,"boundary-agreement-empty")||!strcmp(n,"boundary-agreement-cons")||!strcmp(n,"boundary-color-transport"))
    result=four_color_boundary_agreement(r->s,n,r->target);
  else if(!strncmp(n,"palette-first-",14)||!strcmp(n,"palette-key-rank-order")||!strcmp(n,"palette-order-coloring-normal"))
    result=four_color_palette_order(r->s,n,r->target);
  else if(!strcmp(n,"palette-interval-split")||!strcmp(n,"palette-interval-rule"))
    result=four_color_palette_interval(r->s,n);
  else if(!strncmp(n,"boundary-color-",15)||!strcmp(n,"patch-agreement-trace")||
    !strcmp(n,"patch-trace-agreement")||!strcmp(n,"patch-colorability")||!strcmp(n,"patch-colorability-trace-families"))
    result=four_color_patch_trace(r->s,n,r->target);
  else if(!strncmp(n,"replacement-",12))result=four_color_replacement_theorem(r->s,n,r->target);
  else if(!strcmp(n,"map-rlink-path-retarget-start"))result=four_color_rlink_retarget(r->s,r->target);
  else if(!strcmp(n,"map-rlink-path-linear"))result=four_color_rlink_linear(r->s,r->target);
  else if(!strcmp(n,"map-rlink-path-empty-tail")||!strcmp(n,"map-rlink-path-prepend-link")||!strcmp(n,"map-rlink-path-extend-terminal"))
    result=four_color_rlink_path_construct(r->s,n,r->target);
  else if(!strcmp(n,"map-rlink-single-face")||!strcmp(n,"map-rlink-face-attachment"))
    result=four_color_rlink_face_attachment(r->s,n,r->target);
  else if(!strcmp(n,"map-rlink-path-simplify")||!strcmp(n,"map-rlink-path-close"))
    result=four_color_rlink_simplify(r->s,r->target,!strcmp(n,"map-rlink-path-close"));
  else if(!strcmp(n,"map-rlink-ring-list-cycle")||!strcmp(n,"map-rlink-ring-from-list-cycle"))
    result=four_color_rlink_ring_list_cycle(r->s,r->target,!strcmp(n,"map-rlink-ring-list-cycle"));
  else if(!strcmp(n,"map-rlink-cycle-from-tail"))result=four_color_rlink_cycle_from_tail(r->s,r->target);
  else if(!strcmp(n,"map-rlink-retarget-end")||!strcmp(n,"map-rlink-list-path-snoc"))
    result=four_color_rlink_list_step(r->s,r->target,!strcmp(n,"map-rlink-list-path-snoc"));
  else if(!strcmp(n,"map-independent-face-classes-colorable"))result=four_color_face_palette(r->s,r->target);
  else if(!strcmp(n,"orbit-cycle-word")||!strncmp(n,"map-spoke-",10)||!strcmp(n,"map-minimal-spoke-node")||
    !strcmp(n,"map-minimal-node-third-adjacent")||!strcmp(n,"map-minimal-four-cycle-chord"))
    result=four_color_spoke_theorem(r->s,n,r->target);
  else if(!strcmp(n,"patch-planar-from-sides")||!strcmp(n,"patch-planar-sides"))result=four_color_snip_region(r->s,n,r->target);
  else if(!strncmp(n,"patch-",6))result=four_color_patch_theorem(r->s,n,r->target);
  else if(!strncmp(n,"permutation-skip-",17)||!strncmp(n,"delete-dart-carrier-",20))
    result=four_color_permutation_skip(r->s,n,r->target);
  else if(!strncmp(n,"skip-orbit-",11)||!strcmp(n,"map-walkup-e-skip-counts")||
    !strcmp(n,"map-walkup-e-edge-count")||!strcmp(n,"map-walkup-e-edge-join"))
    result=four_color_walkup_count(r->s,n,r->target);
  else if(!strncmp(n,"permutation-swap-",17))
    result=four_color_swap_orbits(r->s,n,r->target);
  else if(!strcmp(n,"map-walkup-e-dart-count")||!strcmp(n,"map-walkup-n-dart-count")||!strcmp(n,"map-walkup-f-dart-count")||
    !strcmp(n,"map-walkup-e-euler-left")||!strcmp(n,"map-walkup-e-euler-right"))
    result=four_color_walkup_euler(r->s,n,r->target);
  else if(!strcmp(n,"map-euler-empty")||!strcmp(n,"map-walkup-e-euler-order")||!strcmp(n,"map-euler-inequality")||
    !strcmp(n,"map-planarity-euler")||!strcmp(n,"map-walkup-e-planar"))
    result=four_color_walkup_planarity(r->s,n,r->target);
  else if(!strncmp(n,"map-paired-walkup-",18))
    result=four_color_paired_walkup(r->s,n,r->target);
  else if(!strcmp(n,"permutation-orbit-two")||!strcmp(n,"permutation-orbit-three"))
    result=four_color_short_orbit(r->s,r->target,!strcmp(n,"permutation-orbit-three"));
  else if(!strcmp(n,"orbit-period-two-count"))result=four_color_orbit_period_two(r->s,r->target);
  else if(!strcmp(n,"map-three-dart-nonplanar"))result=four_color_three_dart_map(r->s,r->target);
  else if(!strcmp(n,"map-clink-extend"))result=four_color_clink_extend(r->s,r->target);
  else if(!strcmp(n,"map-clink-extension-singleton"))result=four_color_clink_extension_singleton(r->s,r->target);
  else if(!strcmp(n,"map-face-pair-seed-exists"))result=four_color_face_pair_seed(r->s,r->target);
  else if(!strcmp(n,"map-face-pair-segment-exists"))result=four_color_face_pair_segment(r->s,r->target);
  else if(!strcmp(n,"map-perimeter-select"))result=four_color_perimeter_select(r->s,r->target);
  else if(!strcmp(n,"map-perimeter-selected-reduction"))result=four_color_perimeter_reduction(r->s,r->target);
  else if(!strcmp(n,"map-moebius-covers-if-minimal")||!strcmp(n,"map-planar-jordan-step")||!strcmp(n,"map-planar-jordan"))
    result=four_color_moebius_path(r->s,n,r->target);
  else if(!strcmp(n,"map-node-perimeter-cycle"))result=four_color_node_perimeter_cycle(r->s);
  else if(!strncmp(n,"map-paired-perimeter-",21))result=four_color_paired_perimeter(r->s,n,r->target);
  else if(!strcmp(n,"map-rotation-products")||!strcmp(n,"map-node-inverse-normalized")||!strcmp(n,"map-face-inverse-normalized")||
    !strcmp(n,"map-walkup-n-path-predecessor")||!strcmp(n,"map-walkup-f-path-bypass")||!strcmp(n,"map-walkup-n-path-unchanged")||
    (!strncmp(n,"map-walkup-",11)&&(!strcmp(n+12,"-normalized-values")||!strcmp(n+12,"-clink")||!strcmp(n+12,"-clink-path"))))
    result=four_color_walkup_path(r->s,n,r->target);
  else if(!strcmp(n,"map-walkup-e-component-partition")||!strcmp(n,"map-walkup-e-component-seeds")||
    !strcmp(n,"map-walkup-e-affected-count")||!strcmp(n,"map-walkup-e-component-count"))
    result=four_color_component_accounting(r->s,n,r->target);
  else if(!strcmp(n,"map-closed-node-face")||!strcmp(n,"map-closed-edge-face")||!strcmp(n,"map-orbits-in-component")||
    !strcmp(n,"map-walkup-e-closed-subset")||!strcmp(n,"map-walkup-e-component-restrict")||
    !strcmp(n,"map-walkup-e-component-region")||!strcmp(n,"map-clink-closure")||
    !strcmp(n,"map-walkup-e-clink-region")||!strcmp(n,"component-class-image")||!strcmp(n,"map-walkup-e-seed-joins"))
    result=four_color_walkup_components(r->s,n,r->target);
  else if(!strcmp(n,"map-cycle-component")||!strcmp(n,"map-cycle-components")||!strcmp(n,"map-cycle-planar")||
    !strncmp(n,"map-same-fields-",16)||
    !strcmp(n,"map-walkup-n-planar")||!strcmp(n,"map-walkup-f-planar"))
    result=four_color_cyclic_planarity(r->s,n,r->target);
  else if(!strncmp(n,"map-cycle-",10)||!strcmp(n,"map-walkup-n-valid")||
    !strcmp(n,"map-walkup-f-valid")||!strcmp(n,"map-walkup-e-unchanged")||
    !strcmp(n,"map-walkup-e-values")||!strcmp(n,"map-walkup-n-values")||!strcmp(n,"map-walkup-f-values"))
    result=four_color_walkup_cycle(r->s,n,r->target);
  else if(!strncmp(n,"map-walkup-e-",13))result=four_color_walkup_edge(r->s,n,r->target);
  else if(!strncmp(n,"contract-",9))result=four_color_contract_theorem(r->s,n,r->target);
  else if(!strcmp(n,"graph-contract-edge")||!strcmp(n,"palette-normal-prefix")||!strcmp(n,"diagram-candidate-contract"))
    result=four_color_constraint_theorem(r->s,n,r->target);
  else if(!strcmp(n,"color-cases")||!strcmp(n,"color-distinct")||!strncmp(n,"color-codec-",12)||!strcmp(n,"color-edge-clauses")||!strcmp(n,"color-contract-clauses"))
    result=four_color_bits_theorem(r->s,n);
  else if(!strcmp(n,"diagram-matching-witness-data")) {
    Symbol witness=require_diagram_matching_witness(r->s,1);
    fol_prove_unary(witness);
    result=eq_introduce(fol_equal(witness,term(witness,X,boolean.False)));
  }else if(!strcmp(n,"color-matching-matrix-empty")) {
    Theorem d=opened(require_color_matching_matrix(r->s),boolean.False,Y);
    d=proof_trans(d,four_color_recursion_at_zero(r->s,get_thm(d)->f));
    result=eq_introduce(d);
  }else if(!strcmp(n,"diagram-decode-graph")||!strcmp(n,"diagram-decode-ring")) {
    Symbol proj=!strcmp(n,"diagram-decode-graph")?boolean.P0:boolean.P1;
    Theorem d=opened(require_diagram_decode(r->s),X,X);ThmBody pair=view(get_thm(d)->f,boolean.Pair);
    Theorem t=proof_diagonal_congruence(proj,d);
    t=proof_trans(t,fol_equal(get_thm(t)->f,proj==boolean.P0?pair.x:pair.y));
    result=eq_introduce(t);
  }else if(!strcmp(n,"diagram-bad-valid")) {
    Symbol bad=term(require_diagram_code_bad(r->s),X,Y);
    result=logic_and_left(fol_rewrite(logic_assume(bad),opened(require_diagram_code_bad(r->s),X,Y)));
  }else if(!strcmp(n,"diagram-invalid-good")) {
    Theorem d=opened(require_diagram_code_good(r->s),X,Y);
    ThmBody implication=view(get_thm(d)->f,boolean.Impl),condition=view(implication.x,boolean.And);
    Symbol neg=unary(boolean.Not,condition.x),atoms[]={condition.x,condition.y,implication.y};
    Symbol formula=term(boolean.Impl,neg,get_thm(d)->f);
    result=proof_equation(boolean_tautology(formula,3,atoms));
    result=proof_trans(result,proof_symm(proof_congruence(boolean.Impl,proof_refl(neg),d)));
  }else if(!strcmp(n,"diagram-model-empty")) {
    Theorem d=opened(require_diagram_model_good(r->s),term(boolean.Pair,X,boolean.False),Y);
    ThmBody parts=view(get_thm(d)->f,boolean.Or),seed=view(parts.x,require_diagram_seed_evaluation(r->s));
    Theorem sd=opened(seed.f,seed.x,seed.y);
    sd=proof_trans(sd,four_color_recursion_at_empty(r->s,get_thm(sd)->f));
    d=proof_trans(d,proof_congruence(boolean.Or,sd,proof_refl(parts.y)));
    d=proof_trans(d,boolean_equation(get_thm(d)->f,parts.y,1,&parts.y));
    result=eq_introduce(d);
  }else if(!strcmp(n,"color-predecessors-empty")) {
    Symbol good=require_diagram_good_at_trace(r->s);
    Symbol g=term(good,X,unary(boolean.P0,Y));
    result=eq_introduce(four_color_predecessors_empty(r->s,1,g));
  }else if(!strcmp(n,"color-matching-factor-fold"))result=eq_introduce(four_color_matching_factor_fold(r->s));
  else if(!strcmp(n,"color-matching-product-fold"))result=eq_introduce(four_color_matching_product_fold(r->s));
  else if(!strcmp(n,"color-matching-factor-upper-bound"))result=eq_introduce(four_color_matching_factor_bound(r->s));
  else if(!strcmp(n,"color-matching-factor-weighted-bound"))result=eq_introduce(four_color_matching_factor_weighted_bound(r->s));
  else if(!strcmp(n,"color-matching-factor-cons-bound"))result=four_color_matching_factor_cons_bound(r->s);
  else if(!strcmp(n,"color-matching-factor-cons"))result=eq_introduce(four_color_matching_factor_cons(r->s));
  else if(!strcmp(n,"color-matching-product-round"))result=eq_introduce(four_color_matching_product_round(r->s));
  else if(!strcmp(n,"color-chord-round"))result=eq_introduce(four_color_matching_chord_round(r->s));
  else if(!strcmp(n,"diagram-code-cover-good"))result=four_color_code_good_step(r->s,r->target,false);
  else if(!strcmp(n,"diagram-code-palette-good"))result=four_color_code_good_step(r->s,r->target,true);
  else if(!strcmp(n,"color-matching-factor-round"))result=eq_introduce(four_color_matching_factor_round(r->s));
  else if(!strcmp(n,"color-move-coverage-round"))result=eq_introduce(four_color_coverage_round(r->s));
  else if(!strcmp(n,"color-row-realization"))result=four_color_chord_rows_realize(r->s);
  else if(!strcmp(n,"color-matrix-realization"))result=four_color_chord_matrix_realize(r->s);
  else if(!strcmp(n,"color-chord-valuation"))result=four_color_chord_valuation(r->s);
  else if(!strcmp(n,"color-matching-factor-selected"))result=four_color_matching_factor_selected(r->s,r->target);
  else if(!strcmp(n,"color-matching-coverage-reflection"))result=four_color_matching_coverage_reflection(r->s,r->target);
  else if(!strcmp(n,"matching-oriented-selection"))result=four_color_matching_oriented(r->s,r->target,false);
  else if(!strcmp(n,"matching-oriented-equality"))result=four_color_matching_oriented(r->s,r->target,true);
  else if(!strcmp(n,"color-matching-product-interval"))result=four_color_matching_product_interval(r->s);
  else if(!strcmp(n,"color-matching-chord-restrict"))result=four_color_matching_chord_restrict(r->s);
  else if(!strcmp(n,"color-matching-chord-zero-mate"))result=four_color_matching_chord_zero_mate(r->s);
  else if(!strcmp(n,"color-matching-chord-shift"))result=four_color_matching_chord_shift(r->s);
  else if(!strcmp(n,"color-matching-product-shift"))result=four_color_matching_product_shift(r->s);
  else if(!strcmp(n,"color-matching-product-cut"))result=four_color_matching_product_cut(r->s);
  else if(!strcmp(n,"color-matching-product-subgraph"))result=four_color_matching_product_subgraph(r->s);
  else if(!strcmp(n,"color-matching-product-join"))result=four_color_matching_product_join(r->s);
  else if(!strcmp(n,"color-matching-product-decomposition"))result=four_color_matching_product_decomposition(r->s,r->target);
  else if(!strcmp(n,"color-matching-choices-empty"))result=eq_introduce(four_color_matching_choices_empty(r->s));
  else if(!strcmp(n,"color-matching-choices-last"))result=eq_introduce(four_color_matching_choices_last(r->s));
  else if(!strcmp(n,"color-matching-suffix-cons"))result=four_color_matching_suffix_cons(r->s);
  else if(!strcmp(n,"color-matching-first-weight"))result=four_color_matching_first_weight(r->s);
  else if(!strcmp(n,"color-matching-first-offset"))result=four_color_matching_first_offset(r->s);
  else if(!strcmp(n,"color-matching-cons-slices"))result=four_color_matching_cons_slices(r->s);
  else if(!strcmp(n,"color-matching-cons-join"))result=four_color_matching_cons_join(r->s);
  else if(!strcmp(n,"color-matching-choices-shift"))result=four_color_matching_choices_shift(r->s);
  else if(!strcmp(n,"color-matching-choices-next"))result=eq_introduce(four_color_matching_choices_next(r->s));
  else if(!strcmp(n,"color-matching-chord-normalized"))result=eq_introduce(four_color_matching_normalized(r->s,0));
  else if(!strcmp(n,"color-matching-product-normalized"))result=eq_introduce(four_color_matching_normalized(r->s,1));
  else if(!strcmp(n,"color-matching-factor-normalized"))result=eq_introduce(four_color_matching_normalized(r->s,2));
  else if(!strcmp(n,"color-move-coverage-empty"))result=eq_introduce(four_color_coverage_equation(r->s,FC_COVERAGE_EMPTY));
  else if(!strcmp(n,"color-move-coverage-cons"))result=eq_introduce(four_color_coverage_equation(r->s,FC_COVERAGE_CONS));
  else if(!strcmp(n,"color-move-coverage-concat"))result=eq_introduce(four_color_coverage_equation(r->s,FC_COVERAGE_CONCAT));
  else if(!strcmp(n,"color-move-cover-definition"))result=eq_introduce(four_color_coverage_equation(r->s,FC_COVERAGE_DEFINITION));
  else if(!strcmp(n,"color-move-cover-empty")) {
    Symbol op=require_color_move_cover(r->s);
    Theorem d=opened(op,X,term(boolean.Pair,boolean.False,Y));ThmBody implication=view(get_thm(d)->f,boolean.Impl);
    /* Opening this definition already exposes the coverage fold. Reuse that
     * exact node instead of unfolding/refolding its named application. */
    Theorem zero=four_color_recursion_at_empty(r->s,implication.y);
    d=proof_trans(d,proof_congruence(boolean.Impl,proof_refl(implication.x),zero));
    Symbol atom=implication.x;Theorem neg=boolean_equation(get_thm(d)->f,unary(boolean.Not,atom),1,&atom);
    result=eq_introduce(proof_trans(d,neg));
  }else if(!strcmp(n,"color-code-append-empty")||!strcmp(n,"color-code-head-empty")) {
    Symbol op=!strcmp(n,"color-code-head-empty")?require_color_code_head(r->s):require_color_code_append(r->s);
    Theorem length=list_equation(r->s,"list-length-empty",X,Y);
    Theorem d=opened(op,boolean.False,!strcmp(n,"color-code-head-empty")?boolean.False:Y);
    ThmBody choice=view(get_thm(d)->f,conditional.Ite),branches=view(choice.y,boolean.Pair);
    Theorem condition=proof_congruence(equality_axioms.Eq,length,proof_refl(boolean.False));
    condition=proof_trans(condition,proof_symm(proof_equation(eq_reflexive(boolean.False))));
    /* The compiler may already have registered listLength as a constructor.
     * Align its named and exposed forms once, before rewriting the condition. */
    condition=proof_trans(fol_equal(choice.x,get_thm(condition)->out),condition);
    d=proof_trans(d,ite_rewrite(condition,proof_refl(branches.x),proof_refl(branches.y)));
    result=eq_introduce(proof_trans(d,ite_true(branches.x,branches.y)));
  }else if(!strcmp(n,"diagram-path-empty")||!strcmp(n,"diagram-seeds-empty")||!strcmp(n,"diagram-interior-empty")) {
    Symbol op=!strcmp(n,"diagram-path-empty")?require_diagram_bit_at(r->s):
      !strcmp(n,"diagram-seeds-empty")?require_diagram_seed_evaluation(r->s):require_diagram_interior_check(r->s);
    result=interpreter_empty(r->s,op);
  }else if(!strcmp(n,"diagram-edge-irreflexive")||!strcmp(n,"diagram-colors-partition")) {
    Symbol path=require_diagram_bit_at(r->s);
    Symbol atoms[]={term(path,unary(boolean.P0,X),Y),term(path,unary(boolean.P1,X),Y)};
    if(!strcmp(n,"diagram-edge-irreflexive")) {
      Theorem d=opened(require_diagram_edge_check(r->s),term(boolean.Pair,X,X),Y);
      Theorem e=boolean_equation(get_thm(d)->f,boolean.False,2,atoms);
      result=eq_introduce(proof_trans(d,e));
    } else {
      Symbol nx=unary(boolean.Not,X),ny=unary(boolean.Not,Y);
      Symbol cases[4]={both(nx,ny),both(X,ny),both(nx,Y),both(X,Y)};
      Symbol tail=term(boolean.Or,cases[2],cases[3]);
      tail=term(boolean.Or,cases[1],tail);tail=term(boolean.Or,cases[0],tail);
      Symbol params[]={X,Y};Theorem law=boolean_tautology(tail,2,params);
      result=proof_equation(proof_template_instantiate(law,atoms[0],atoms[1]));
    }
  }else if(!strcmp(n,"map-bridgeless-node-nonfixed"))result=four_color_suppress_two(r->s,n,r->target);
  else if(strstr(n,"encoding-soundness")||strstr(n,"encoding-neighbor-condition")||!strcmp(n,"encoding-edges-equal")||!strcmp(n,"encoding-incidence-exhaustion")||!strcmp(n,"encoding-cross-incidences")||strstr(n,"structure-edge-distinct")||strstr(n,"structure-neighbor-distinct")||!strcmp(n,"encoding-boundary-unique")||!strcmp(n,"structure-cyclic-no-two-cycle")||!strcmp(n,"encoding-internal-unique")||!strcmp(n,"encoding-edge-cardinality")||!strcmp(n,"encoding-neighbor-incidences")||strstr(n,"structure-neighbor-symmetry")||!strcmp(n,"structure-count-injective")||!strcmp(n,"encoding-neighbors-injective")||!strcmp(n,"encoding-cross-injective")||strstr(n,"structure-directed-labels")||!strcmp(n,"structure-graph-labels")||!strcmp(n,"structure-face-labels")||!strcmp(n,"structure-adjacency-cardinality")||!strcmp(n,"indexed-structure-graph-labels")||!strcmp(n,"structure-soundness")||!strcmp(n,"indexed-structure-soundness")||!strcmp(n,"encoding-ring-labels")||!strcmp(n,"encoding-names")||!strcmp(n,"encoding-degree-cardinality")||!strcmp(n,"encoding-cross-degree-cardinality")||!strcmp(n,"encoding-group-cardinality")||!strcmp(n,"encoding-vertices")||!strcmp(n,"encoding-edges-subset")||!strcmp(n,"encoding-group-injective")||strstr(n,"contract-label-bounds")||!strcmp(n,"encoding-contract")||!strcmp(n,"indexed-encoding-contract")||strstr(n,"contract-labels")||strstr(n,"ring-labels")||strstr(n,"map-triad")||strstr(n,"map-contract")||!strcmp(n,"structure-incidence-cardinality")||strstr(n,"endpoint-sparse")||strstr(n,"map-endpoints")||strstr(n,"map-embeddable")||strstr(n,"map-radius")||!strcmp(n,"map-face-band-complement")||strstr(n,"map-patch-geometry")||!strcmp(n,"structure-intersection-disjoint")||strstr(n,"map-simple-ring")||strstr(n,"map-arities")||!strcmp(n,"structure-intersection-cardinality")||strstr(n,"map-bridgeless")||strstr(n,"table-cycles")||strstr(n,"map-plain-connected")||!strcmp(n,"structure-occurrence-membership")||!strcmp(n,"structure-cycle-bijection")||!strcmp(n,"indexed-cycle-bijection")||!strcmp(n,"indexed-cycle-enumeration")||!strcmp(n,"indexed-orbit-head-position")||!strcmp(n,"indexed-cycle-invariant")||!strcmp(n,"structure-cycle-orbit-image")||strstr(n,"map-planar")||strstr(n,"orbit-count")||!strcmp(n,"structure-cycle-member-orbit")||!strcmp(n,"indexed-orbit-head"))result=four_color_map_foundation(r->s,n,r->target);
  else if(!strcmp(n,"component-ranked-cover"))result=four_color_component_ranked_cover(r->s,r->target);
  else if(!strcmp(n,"map-from-functions")||!strcmp(n,"structure-map-valid")||!strcmp(n,"indexed-structure-map-valid")||!strcmp(n,"structure-connected")||!strcmp(n,"indexed-structure-connected")||!strcmp(n,"structure-occurrence-cardinality")||!strcmp(n,"structure-cycle-index-orbit")||strstr(n,"head-cardinality"))result=four_color_map_foundation(r->s,n,r->target);
  else if(!strcmp(n,"map-relabel-colorable"))result=four_color_relabel_colorable(r->s,r->target);
  else if(!strncmp(n,"map-mirror-",11)||!strcmp(n,"map-inverse-values")||
      !strcmp(n,"map-face-orbit-step")||!strcmp(n,"map-node-face-edge")||
      !strcmp(n,"map-node-face-inverse-edge"))
    result=four_color_mirror_theorem(r->s,n,r->target);
  else if(!strcmp(n,"ring-reverse-adjacent-index")||!strcmp(n,"map-rlink-mirror-path")||!strcmp(n,"ring-mirror-snoc"))
    result=four_color_rlink_reversal(r->s,n,r->target);
  else if(!strcmp(n,"ring-reverse-index-involution")||!strcmp(n,"ring-reverse-cyclic-index")||
      !strcmp(n,"ring-cyclic-inverse")||!strcmp(n,"reflection-reverse-index"))
    result=four_color_ring_index(r->s,n,r->target);
  else if(!strncmp(n,"ring-mirror-",12))
    result=four_color_ring_mirror(r->s,n,r->target);
  else if(!strncmp(n,"ring-rotate-back-",17)||!strcmp(n,"color-incoming-trace-space")||
      !strcmp(n,"ring-rotate-cons")||!strcmp(n,"boundary-colors-rotate")||!strcmp(n,"boundary-colors-normalized")||
      !strcmp(n,"ring-rotate-concat")||!strcmp(n,"ring-rotate-period")||!strcmp(n,"trace-matching-rotate")||
      !strcmp(n,"trace-switch-rotate")||
      !strcmp(n,"trace-matching-duplicate")||
      !strncmp(n,"list-port-flip-",15)||!strcmp(n,"trace-port-flip")||!strcmp(n,"trace-matching-merge")||
      !strcmp(n,"list-tail-mask-value")||
      !strcmp(n,"trace-active-list")||!strcmp(n,"trace-flip-shape")||!strcmp(n,"trace-flip-value")||!strcmp(n,"trace-flip-rotate")||
      !strncmp(n,"list-active-",12)||
      !strcmp(n,"natural-cyclic-indices")||!strncmp(n,"cyclic-index-graph-",19))
    result=four_color_trace_family(r->s,n,r->target);
  else if(!strncmp(n,"ring-rotate-by-",15)||!strcmp(n,"ring-reroot-at")||!strcmp(n,"map-node-perimeter-orbit")||
      !strcmp(n,"orbit-list-cycle-range")||!strcmp(n,"map-rlink-ring-reroot-at"))
    result=four_color_ring_reroot(r->s,n,r->target);
  else if(!strncmp(n,"ring-rotate-",12)||!strcmp(n,"color-reverse-trace")||
    !strcmp(n,"color-reverse-word")||!strcmp(n,"color-trace-shift-at"))
    result=four_color_ring_rotation(r->s,n,r->target);
  else if(!strcmp(n,"map-relabel-plain")||!strcmp(n,"map-relabel-bridgeless")||
      !strcmp(n,"map-relabel-precubic")||!strcmp(n,"map-relabel-eligible")||
      !strcmp(n,"map-relabel-minimal")||!strcmp(n,"map-relabel-normal"))
    result=four_color_relabel_geometry(r->s,n,r->target);
  else if(!strncmp(n,"map-relabel-",12)||!strcmp(n,"orbit-relabel")||!strcmp(n,"orbit-family-relabel")||!strcmp(n,"orbit-relabel-cardinality"))
    result=four_color_map_relabel(r->s,n,r->target);
  else if(!strcmp(n,"map-coloring-clamped-value")||!strcmp(n,"map-coloring-clamped-finite"))
    result=four_color_map_clamped_coloring(r->s,r->target,!strcmp(n,"map-coloring-clamped-value"));
  else if(!strcmp(n,"map-coloring-node")||!strcmp(n,"map-coloring-node-nonfixed"))
    result=four_color_node_coloring(r->s,n,r->target);
  else if(!strcmp(n,"graph-chromatic-bound"))result=graph_chromatic_bound(r->s,r->target);
  else if(!strcmp(n,"occurrence-cone-dual-fields"))result=four_color_occurrence_cone_fields(r->s,r->target);
  else if(!strcmp(n,"occurrence-cone-dual-node"))result=four_color_occurrence_cone_node(r->s,r->target);
  else if(!strcmp(n,"occurrence-cone-dual-faces"))result=four_color_occurrence_cone_faces(r->s,r->target);
  else if(!strcmp(n,"occurrence-cone-dual-geometry"))result=four_color_occurrence_cone_geometry(r->s,r->target);
  else if(!strcmp(n,"occurrence-cone-dual-component"))result=four_color_occurrence_cone_component(r->s,r->target);
  else if(!strcmp(n,"occurrence-cone-dual-counts"))result=four_color_occurrence_cone_counts(r->s,r->target);
  else if(!strcmp(n,"occurrence-cone-dual-eligible"))result=four_color_occurrence_cone_eligible(r->s,r->target);
  else if(!strncmp(n,"map-paired-coloring-",20))result=four_color_paired_coloring(r->s,n,r->target);
  else if(!strncmp(n,"map-paired-trace-",17))result=four_color_paired_trace(r->s,n,r->target);
  else if(!strcmp(n,"map-xor-coloring-value")||!strcmp(n,"map-xor-coloring"))
    result=four_color_map_xor_coloring(r->s,r->target,!strcmp(n,"map-xor-coloring-value"));
  else if(!strncmp(n,"map-counterexample-",19)||!strcmp(n,"map-bad-size-member")||!strcmp(n,"minimal-counterexample-reduction")||
      !strcmp(n,"map-empty-colorable")||!strcmp(n,"map-empty-carrier-colorable"))
    result=four_color_counterexample_sizes(r->s,n,r->target);
  else if(!strncmp(n,"map-restriction-",16)||!strcmp(n,"map-colorable-components")||!strcmp(n,"map-minimal-connected"))
    result=four_color_map_restriction(r->s,n,r->target);
  else if(!strncmp(n,"map-suppress-two-",17)||!strcmp(n,"map-node-order-two-or-three")||!strcmp(n,"map-minimal-cubic"))
    result=four_color_suppress_two(r->s,n,r->target);
  else if(!strcmp(n,"map-disk-seed")||!strcmp(n,"map-disk-step")||!strcmp(n,"map-disk-node-closed")||!strcmp(n,"map-disk-node-least")||
      !strcmp(n,"map-disk-node-nesting")||!strcmp(n,"map-disk-node-kernel-side")||!strcmp(n,"map-disk-node-rim-invariance")||
      !strcmp(n,"map-disk-rim-invariance")||!strcmp(n,"map-disk-strict-face-small-count")||
      !strcmp(n,"map-disk-rlink-side")||!strcmp(n,"map-disk-rlink-arc-outside")||
      !strcmp(n,"map-disk-rlink-arc-inside")||
      !strcmp(n,"map-snip-chord-cut")||!strcmp(n,"map-snip-chord-cut-strict")||!strcmp(n,"map-snip-chord-cut-bands")||
      !strncmp(n,"orbit-simple-",13)||!strcmp(n,"orbit-first-return")||!strcmp(n,"orbit-image-transport")||!strcmp(n,"orbit-uniform-count")||
      !strcmp(n,"orbit-projected-family-count")||!strncmp(n,"orbit-closed-",13)||
      !strncmp(n,"map-disk-contour-",17)||!strncmp(n,"map-rlink-ring-",15)||!strncmp(n,"map-simple-node-ring-",21)||
      !strncmp(n,"map-disk-face-",14)||!strncmp(n,"map-contour-exterior-",21)||!strncmp(n,"map-disk-edge-",14)||
      !strcmp(n,"map-from-edge-node")||!strcmp(n,"permutation-restrict-closed")||!strcmp(n,"permutation-disjoint-union")||
      !strcmp(n,"ring-list-cyclic-successor")||!strncmp(n,"map-perimeter-complement-",25)||
      !strcmp(n,"map-closed-edge-node")||!strcmp(n,"map-connected-component")||!strcmp(n,"map-connected-from-singleton")||
      !strcmp(n,"map-plain-edge-count")||!strcmp(n,"map-perimeter-node-count")||!strcmp(n,"map-quasicubic-euler")||
      !strcmp(n,"map-edge-face-distinct")||!strcmp(n,"map-minimal-node-third-face")||!strcmp(n,"map-double-dart")||
      !strcmp(n,"map-coloring-face-orbit")||!strncmp(n,"map-snip-",9)||!strncmp(n,"map-sew-",8))
    result=four_color_snip_region(r->s,n,r->target);
  else if(!strncmp(n,"map-trace-family-",17)||!strncmp(n,"map-incoming-trace-family-",26)||
      !strcmp(n,"map-perimeter-trace-shapes")||!strcmp(n,"map-perimeter-reduce-trace")||!strcmp(n,"map-perimeter-fixed-switch")||
      !strcmp(n,"map-perimeter-external-switch")||!strcmp(n,"map-perimeter-switch-step")||
      !strcmp(n,"map-perimeter-normalization")||!strcmp(n,"map-perimeter-kempe-closed")||!strcmp(n,"map-perimeter-good-trace-hit")||
      !strcmp(n,"map-boundary-trace-valid")||!strcmp(n,"map-boundary-incoming-valid")||
      !strcmp(n,"map-boundary-edge-trace-valid")||!strcmp(n,"map-edge-trace-family-member")||
      !strcmp(n,"color-trace-value")||
      !strcmp(n,"color-word-distinct-trace")||!strcmp(n,"trace-space-finite")||
      !strcmp(n,"color-nonzero-xor-third")||!strcmp(n,"color-palette-affine-on")||
      !strcmp(n,"color-word-palette-trace-on")||!strcmp(n,"trace-palette-rows")||!strcmp(n,"map-palette-coloring-values"))
    result=four_color_trace_family(r->s,n,r->target);
  else if(!strncmp(n,"orbit-",6)||!strncmp(n,"permutation-closed-",19)||!strcmp(n,"permutation-inverse")||
    !strncmp(n,"map-",4)||!strncmp(n,"component-",10))result=four_color_orbit_theorem(r->s,n,r->target);
  else if(!strncmp(n,"minimal-map-",12)) {
    Symbol m=require_map_minimal_counterexample(r->s);
    Theorem parts=fol_rewrite(logic_assume(m),opened(m,X,Y));
    result=!strcmp(n,"minimal-map-eligible")?logic_and_left(parts):logic_and_left(logic_and_right(parts));
  }else if(!strcmp(n,"matching-carrier"))result=four_color_matching_carrier(r->s,r->target);
  else if(!strcmp(n,"matching-set-finite"))result=four_color_matching_set_finite(r->s);
  else if(!strcmp(n,"matching-set-membership"))result=four_color_matching_set_membership(r->s);
  else if(!strcmp(n,"matching-empty"))result=four_color_matching_empty(r->s);
  else if(!strcmp(n,"matching-set-empty"))result=four_color_matching_set_empty(r->s);
  else if(!strcmp(n,"color-matching-factor-empty"))result=eq_introduce(four_color_matching_factor_empty(r->s));
  else if(!strcmp(n,"function-conjugate-value"))result=fun_conjugate_value(unary(boolean.P0,X),unary(boolean.P1,X),Y);
  else if(!strcmp(n,"function-conjugate-domain"))result=fun_conjugate_domain(X,Y);
  else if(!strcmp(n,"function-conjugate-function"))result=fun_conjugate_function(X,Y);
  else if(!strcmp(n,"matching-selection-transport"))result=four_color_matching_selection_transport(r->s,r->target);
  else if(!strcmp(n,"matching-inverse-transport"))result=four_color_matching_inverse_transport(r->s,r->target);
  else if(!strcmp(n,"matching-shift-transport"))result=four_color_matching_shift_transport(r->s,r->target);
  else if(!strcmp(n,"matching-shift-forward"))result=four_color_matching_shift_forward(r->s,r->target);
  else if(!strcmp(n,"matching-transport"))result=four_color_matching_transport(r->s,r->target);
  else if(!strcmp(n,"matching-cyclic-conjugation"))result=four_color_matching_cyclic(r->s,r->target);
  else if(!strcmp(n,"matching-selection-union"))result=four_color_matching_union(r->s,r->target);
  else if(!strcmp(n,"matching-selection-edges"))result=four_color_matching_selection_edges(r->s,r->target);
  else if(!strcmp(n,"matching-edge-selection"))result=four_color_matching_edge(r->s,r->target);
  else if(!strcmp(n,"matching-first-split"))result=four_color_matching_first_split(r->s,r->target);
  else if(!strcmp(n,"matching-first-decomposition"))result=four_color_matching_first_decomposition(r->s,r->target);
  else if(!strcmp(n,"matching-first-round-trip"))result=four_color_matching_first_round_trip(r->s,r->target);
  else if(!strcmp(n,"matching-disjoint-union"))result=four_color_matching_disjoint_union(r->s,r->target);
  else if(!strcmp(n,"matching-separated-union"))result=four_color_matching_separated_union(r->s,r->target);
  else if(!strcmp(n,"matching-single-chord"))result=four_color_matching_single_chord(r->s,r->target);
  else if(!strcmp(n,"matching-enclosed-union"))result=four_color_matching_enclosed_union(r->s,r->target);
  else if(!strcmp(n,"matching-first-reconstruction"))result=four_color_matching_first_reconstruction(r->s,r->target);
  else if(!strcmp(n,"matching-prepend-pair"))result=four_color_matching_prepend_pair(r->s,r->target);
  else if(!strcmp(n,"matching-prepend-pair-selection"))result=four_color_matching_prepend_selection(r->s,r->target);
  else if(!strcmp(n,"matching-leading-mates"))result=four_color_matching_leading_mates(r->s,r->target);
  else if(!strcmp(n,"matching-smooth-interval"))result=four_color_matching_smooth_interval(r->s,r->target);
  else if(!strcmp(n,"matching-smooth-interval-selection"))result=four_color_matching_smooth_interval_selection(r->s,r->target);
  else if(!strcmp(n,"matching-smooth-leading"))result=four_color_matching_smooth_leading(r->s,r->target);
  else if(!strcmp(n,"matching-smooth-leading-selection"))result=four_color_matching_smooth_leading_selection(r->s,r->target);
  else if(!strcmp(n,"matching-first-recovery"))result=four_color_matching_first_recovery(r->s,r->target);
  else if(!strcmp(n,"matching-pair-reconstruction"))result=four_color_matching_pair_reconstruction(r->s,r->target);
  else if(!strcmp(n,"matching-even"))result=four_color_matching_even(r->s,r->target);
  else if(!strcmp(n,"matching-restriction"))result=four_color_matching_restriction(r->s,r->target);
  else if(!strcmp(n,"matching-chord-restriction"))result=four_color_matching_chord_restriction(r->s,r->target);
  else if(!strcmp(n,"matching-selection-complement"))result=four_color_matching_complement(r->s,r->target);
  else if(!strcmp(n,"matching-selection-closure"))result=four_color_matching_closure(r->s,r->target);
  else if(!strcmp(n,"matching-chord-selection"))result=four_color_matching_chord(r->s,r->target);
  else if(!strcmp(n,"kempe-cover-hit"))result=four_color_cover_hit(r->s,r->target);
  else if(!strcmp(n,"kempe-palette-hit"))result=four_color_palette_hit(r->s,r->target);
  else if(!strcmp(n,"diagram-palette-good"))result=four_color_palette_good(r->s,r->target);
  else if(!strcmp(n,"diagram-cover-good"))result=four_color_cover_good(r->s,r->target);
  else if(!strcmp(n,"diagram-vanishing-folds"))result=four_color_vanishing_folds(r->s);
  else if(!strcmp(n,"boolean-support-or-zero"))result=boolean_support_or_zero();
  else if(!strcmp(n,"diagram-interior-support"))result=four_color_interior_support(r->s);
  else if(!strcmp(n,"boolean-support-and"))result=boolean_support_and();
  else if(!strcmp(n,"boolean-support-not"))result=boolean_support_not();
  else if(!strcmp(n,"boolean-support-rounded"))result=boolean_support_rounded();
  else if(!strcmp(n,"finite-boolean-support"))result=boolean_finite_support(r->s);
  else if(!strcmp(n,"unordered-edge-color-transport"))result=fun_upair_distinct(Y,unary(boolean.P0,boolean.P0),unary(boolean.P1,boolean.P0),unary(boolean.P0,boolean.P1),unary(boolean.P1,boolean.P1));
  else if(!strcmp(n,"diagram-extension-exclusion"))result=four_color_extension_exclusion(r->s);
  else if(!strcmp(n,"diagram-supported-coloring"))result=four_color_supported_coloring(r->s);
  else if(!strcmp(n,"diagram-supported-trace"))result=four_color_supported_trace(r->s);
  else if(!strcmp(n,"diagram-support-boundary-edges"))result=four_color_support_boundary_edges(r->s);
  else if(!strcmp(n,"diagram-supported-boundary-value"))result=four_color_supported_boundary_value(r->s);
  else if(!strcmp(n,"color-word-trace-proper"))result=four_color_word_trace_proper(r->s);
  else if(!strcmp(n,"color-xor-diagonal"))result=proof_equation(eq_introduce(four_color_xor_diagonal(r->s,X)));
  else if(!strcmp(n,"color-bit-reconstruction"))result=proof_equation(eq_introduce(four_color_bit_reconstruction(r->s)));
  else if(!strcmp(n,"color-xor-bits"))result=four_color_xor_bits(r->s);
  else if(!strcmp(n,"color-xor-cancel"))result=proof_equation(eq_introduce(four_color_xor_cancel(r->s)));
  else if(!strcmp(n,"color-xor-commutative"))result=proof_equation(eq_introduce(four_color_xor_commutative(r->s)));
  else if(!strcmp(n,"color-xor-associative"))result=proof_equation(eq_introduce(four_color_xor_associative(r->s)));
  else if(!strcmp(n,"color-xor-zero"))result=proof_equation(eq_introduce(four_color_xor_zero(r->s)));
  else if(!strcmp(n,"diagram-deterministic-step"))result=proof_equation(eq_introduce(four_color_deterministic_step(r->s)));
  else if(!strcmp(n,"diagram-deterministic-run"))result=proof_equation(eq_introduce(four_color_deterministic_run(r->s)));
  else if(!strcmp(n,"diagram-deterministic-scan"))result=proof_equation(eq_introduce(four_color_deterministic_scan(r->s)));
  else if(!strcmp(n,"diagram-color-scan-empty"))result=proof_equation(eq_introduce(four_color_color_scan_empty(r->s)));
  else if(!strcmp(n,"diagram-color-scan-cons"))result=proof_equation(eq_introduce(four_color_color_scan_cons(r->s)));
  else if(!strcmp(n,"color-path-trace-shape"))result=four_color_path_trace_shape(r->s);
  else if(!strcmp(n,"color-path-trace-empty"))result=proof_equation(eq_introduce(four_color_path_trace_empty(r->s)));
  else if(!strcmp(n,"color-path-trace-cons"))result=proof_equation(eq_introduce(four_color_path_trace_cons(r->s)));
  else if(!strcmp(n,"color-path-trace-cyclic"))result=four_color_path_trace_cyclic(r->s);
  else if(!strcmp(n,"color-path-trace-xor")||!strcmp(n,"color-trace-xor-zero"))
    result=four_color_trace_xor_telescope(r->s,n,r->target);
  else if(!strncmp(n,"color-incoming-",15))result=four_color_incoming_trace(r->s,n,r->target);
  else if(!strcmp(n,"color-member"))result=four_color_member(r->s,X);
  else if(!strcmp(n,"color-word-empty"))result=four_color_word_empty(r->s);
  else if(!strcmp(n,"color-word-cons"))result=four_color_word_cons(r->s);
  else if(!strcmp(n,"diagram-weighted-word-empty"))result=four_color_weighted_word_empty(r->s);
  else if(!strcmp(n,"diagram-weighted-word-cons"))result=four_color_weighted_word_cons(r->s);
  else if(!strcmp(n,"diagram-scan-witness"))result=four_color_scan_witness(r->s);
  else if(!strcmp(n,"diagram-compatibility-weights-shape"))result=four_color_weights_shape(r->s,0);
  else if(!strcmp(n,"diagram-observation-weights-shape"))result=four_color_weights_shape(r->s,1);
  else if(!strcmp(n,"diagram-compatibility-weights-value"))result=four_color_weights_value(r->s,0);
  else if(!strcmp(n,"diagram-observation-weights-value"))result=four_color_weights_value(r->s,1);
  else if(!strcmp(n,"diagram-compatibility-scalar"))result=proof_equation(eq_introduce(four_color_compatibility_scalar(r->s)));
  else if(!strcmp(n,"diagram-compatibility-witness"))result=four_color_compatibility_witness(r->s);
  else if(!strcmp(n,"diagram-word-coloring-function"))result=four_color_word_coloring_function(r->s);
  else if(!strcmp(n,"diagram-word-coloring-boundary"))result=four_color_word_coloring_boundary(r->s);
  else if(!strcmp(n,"diagram-word-coloring-interior-value"))result=four_color_word_coloring_interior_value(r->s);
  else if(!strcmp(n,"diagram-word-coloring-interior"))result=four_color_word_coloring_interior(r->s);
  else if(!strcmp(n,"diagram-compatible-neighbor"))result=four_color_compatible_neighbor(r->s);
  else if(!strcmp(n,"diagram-word-coloring-cross"))result=four_color_word_coloring_cross(r->s);
  else if(!strcmp(n,"diagram-word-coloring-boundary-edges"))result=four_color_word_coloring_boundary_edges(r->s);
  else if(!strcmp(n,"diagram-word-coloring-trace"))result=four_color_word_coloring_trace(r->s);
  else if(!strcmp(n,"diagram-word-coloring-proper"))result=four_color_word_coloring(r->s);
  else if(!strcmp(n,"diagram-word-extension"))result=four_color_word_extension(r->s);
  else if(!strcmp(n,"diagram-seed-row-sound"))result=proof_equation(eq_introduce(four_color_seed_row_sound(r->s)));
  else if(!strcmp(n,"diagram-seed-sound"))result=proof_equation(eq_introduce(four_color_seed_sound(r->s)));
  else if(!strcmp(n,"diagram-model-semantic"))result=proof_equation(eq_introduce(four_color_model_semantic(r->s)));
  else if(!strcmp(n,"diagram-empty-observation"))result=proof_equation(eq_introduce(four_color_empty_observation(r->s)));
  else if(!strcmp(n,"diagram-weighted-word-refine"))result=four_color_weighted_word_refine(r->s);
  else if(!strcmp(n,"color-trace-list"))result=four_color_trace_list(r->s);
  else if(!strcmp(n,"trace-space-list"))result=four_color_trace_space_list(r->s);
  else if(!strcmp(n,"trace-space-shape"))result=four_color_trace_space_shape(r->s,r->target);
  else if(!strcmp(n,"trace-space-xor-zero"))result=four_color_trace_space_xor_zero(r->s,r->target);
  else if(!strcmp(n,"trace-active-views"))result=four_color_trace_active_views(r->s,r->target);
  else if(!strcmp(n,"diagram-observation-scalar"))result=proof_equation(eq_introduce(four_color_observation_scalar(r->s)));
  else if(!strcmp(n,"diagram-observation-witness"))result=four_color_observation_witness(r->s);
  else if(!strcmp(n,"diagram-observation-guard"))result=proof_equation(eq_introduce(four_color_observation_guard(r->s)));
  else if(!strcmp(n,"color-palette-inverse"))result=four_color_palette_tables(r->s,false);
  else if(!strcmp(n,"color-palette-affine"))result=four_color_palette_tables(r->s,true);
  else if(!strcmp(n,"color-palette-valid"))result=four_color_palette_valid_tables(r->s);
  else if(!strcmp(n,"color-palette-trace"))result=four_color_palette_trace_tables(r->s);
  else if(!strcmp(n,"diagram-observation-point"))result=four_color_observation_points(r->s);
  else if(!strcmp(n,"diagram-observation-trace"))result=four_color_observation_traces(r->s);
  else if(!strcmp(n,"diagram-observation-exclusion"))result=four_color_observation_exclusions(r->s);
  else if(!strcmp(n,"color-word-space"))result=four_color_word_space(r->s);
  else if(!strcmp(n,"color-trace-space"))result=four_color_trace_space_intro(r->s);
  else if(!strcmp(n,"diagram-scan-cyclic-witness"))result=four_color_scan_cyclic_witness(r->s);
  else if(!strcmp(n,"diagram-boundary-words"))result=four_color_boundary_words(r->s);
  else if(!strcmp(n,"diagram-support-cross"))result=four_color_support_cross(r->s);
  else if(!strcmp(n,"diagram-support-interior"))result=four_color_support_interior(r->s);
  else if(!strcmp(n,"diagram-support-function"))result=four_color_support_function(r->s);
  else if(!strcmp(n,"diagram-support-vertex"))result=four_color_support_vertex(r->s);
  else if(!strcmp(n,"diagram-vertices-finite"))result=four_color_vertices_finite(r->s);
  else if(!strcmp(n,"diagram-support-exists"))result=four_color_support_exists(r->s);
  else if(!strcmp(n,"diagram-support-boundary"))result=four_color_support_boundary(r->s);
  else if(!strcmp(n,"diagram-support-disjoint"))result=four_color_support_disjoint(r->s);
  else if(!strcmp(n,"diagram-support-edge"))result=four_color_support_edge(r->s);
  else if(!strcmp(n,"diagram-support-codecs"))result=four_color_support_codecs(r->s);
  else if(!strcmp(n,"diagram-decoded-codecs"))result=four_color_decoded_codecs(r->s);
  else if(!strcmp(n,"diagram-rounded-codecs"))result=four_color_rounded_codecs(r->s);
  else if(!strcmp(n,"diagram-extension-witness"))result=extension_witness(r->s);
  else if(!strcmp(n,"diagram-extension-at-good"))result=seed_good_at(r->s);
  else if(!strcmp(n,"diagram-extension-good"))result=seed_good(r->s);
  else if(!strcmp(n,"to-color-word-idempotent")||!strcmp(n,"to-trace-idempotent"))
    result=normalize_idempotent(!strcmp(n,"to-trace-idempotent")?require_to_trace(r->s):require_to_color_word(r->s));
  else if(!strcmp(n,"matching-involution")) {
    Symbol m=require_noncrossing_matching(r->s);
    Theorem parts=fol_rewrite(logic_assume(m),opened(m,X,Y));
    Theorem inv=logic_and_left(logic_and_right(parts));
    ThmBody target=view(get_thm(opened(r->target,X,Y))->f,boolean.Impl);
    Symbol z=fol_witness(target.y,false);
    Theorem at=fol_all_eliminate(inv,z);
    result=logic_curry(logic_and_right(logic_uncurry(at)));
    result=fol_all_intro(target.y,result);
  }else {
    Symbol normal=!strcmp(n,"to-finite-map-identity")?require_to_finite_map(r->s):
      !strcmp(n,"to-color-word-identity")?require_to_color_word(r->s):require_to_four_color(r->s);
    result=four_color_normalization_identity(normal,X);
  }
  Theorem d=opened(r->target,X,Y);result=proof_equation(result);
  result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(d)->f));
  return proof_trans(result,proof_symm(d));
}
bool four_color_finitary_proof_available(const DefinitionChallenge *c){
  return c && four_color_finitary_challenge(c->name)==c && strcmp(c->name,"four-color-combinatorial");
}
Theorem require_four_color_finitary_theorem(DefinitionState *s,const DefinitionChallenge *c) {
  theory_require(four_color_finitary_proof_available(c),"unknown four-color finitary proof");
  Request r={s,c,definition_require(s,&c->recipe)};char key[180];
  const char *version=strrchr(c->recipe.key,'.');
  theory_require(version!=NULL,"missing four-color challenge version");
  snprintf(key,sizeof(key),"theorem.fourcolor.finite.%s%s",c->name,version);
  return lemma_require(key,(ThmBody){boolean.True,r.target,X,Y},build,&r);
}
Theorem four_color_finitary_fact(DefinitionState *s,const char *name,Symbol x,Symbol y){
  const DefinitionChallenge *challenge=four_color_finitary_challenge(name);
  Theorem law=require_four_color_finitary_theorem(s,challenge);
  Theorem statement=opened(definition_require(s,&challenge->recipe),X,Y);
  law=proof_trans(proof_equation(law),statement);
  return proof_template_instantiate(law,x,y);
}
