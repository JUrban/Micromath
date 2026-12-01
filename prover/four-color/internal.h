#ifndef MICROMATH_FOUR_COLOR_PROOF_INTERNAL_H
#define MICROMATH_FOUR_COLOR_PROOF_INTERNAL_H
#include "theorems.h"
#include "sufficient-laws.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
static inline Theorem opened(Symbol f,Symbol x,Symbol y) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody d=*get_thm(theory_node(f).definition);
  Theorem a=proof_template_substitute(d.x,x,y);
  Theorem b=d.x==d.y?a:proof_template_substitute(d.y,x,y);
  Theorem application=proof_app(d.f,get_thm(a)->out,get_thm(b)->out);
  Theorem out=theory_scratch_reserve(1);
  theory_require(rule_substitute2(theory_node(f).definition,a,b,application,out),"four-color definition instance");
  return theory_scratch_return(mark,proof_equation_symm(out));
}
static inline ThmBody view(Symbol v,Symbol f) {
  if(v==f)return (ThmBody){v,f,X,theory_node(f).unary?X:Y};
  Theorem d=theory_node(v).definition;
  if(!d||get_thm(d)->f!=f)theory_diagnose_terms("four-color expression/head",v,f);
  theory_require(d&&get_thm(d)->f==f,"four-color expression head");return *get_thm(d);
}
static inline Symbol both(Symbol a,Symbol b){return term(boolean.And,a,b);}
/* Conditional identity for a normalizer defined by ite(P(x),x,default). */
Theorem four_color_normalization_identity(Symbol normal,Symbol value);
/* The named proof instantiated through its opened challenge statement. */
Theorem four_color_finitary_fact(DefinitionState *,const char *,Symbol,Symbol);
Theorem four_color_degree_range_theorem(DefinitionState *,const char *,Symbol);
Theorem four_color_assembly_law(DefinitionState *,const char *,Symbol);
Theorem four_color_presentation_logic(DefinitionState *,const char *,Symbol);
Theorem four_color_counterexample_sizes(DefinitionState *,const char *,Symbol);
Theorem four_color_map_restriction(DefinitionState *,const char *,Symbol);
Theorem four_color_suppress_two(DefinitionState *,const char *,Symbol);
Theorem four_color_trace_family(DefinitionState *,const char *,Symbol);
Theorem four_color_snip_region(DefinitionState *,const char *,Symbol);
Theorem four_color_embedding_perimeter(DefinitionState *,const char *,Symbol);
Theorem four_color_single_list_path(DefinitionState *,Symbol predicate,Symbol value,Symbol guard);
Theorem four_color_empty_list_image(DefinitionState *,Symbol guard);
Theorem four_color_replacement_theorem(DefinitionState *,const char *,Symbol);
Theorem four_color_spoke_theorem(DefinitionState *,const char *,Symbol);
Theorem four_color_rlink_retarget(DefinitionState *,Symbol);
Theorem four_color_rlink_linear(DefinitionState *,Symbol);
Theorem four_color_rlink_simplify(DefinitionState *,Symbol,bool close);
Theorem four_color_rlink_ring_list_cycle(DefinitionState *,Symbol,bool);
Theorem four_color_rlink_cycle_from_tail(DefinitionState *,Symbol);
Theorem four_color_rlink_list_step(DefinitionState *,Symbol,bool append);
Theorem four_color_rlink_path_construct(DefinitionState *,const char *,Symbol);
Theorem four_color_rlink_face_attachment(DefinitionState *,const char *,Symbol);
Theorem four_color_face_palette(DefinitionState *,Symbol);
Theorem four_color_palette_order(DefinitionState *,const char *,Symbol);
Theorem four_color_palette_interval(DefinitionState *,const char *);
Theorem four_color_program_identity(DefinitionState *,unsigned kind);
Theorem four_color_program_state_cons(DefinitionState *);
Theorem four_color_program_cons(DefinitionState *);
Theorem four_color_program_empty(DefinitionState *);
Theorem four_color_program_normalized(DefinitionState *);
Theorem four_color_mask_constructor(DefinitionState *,const char *);
Theorem four_color_mask_action_bases(DefinitionState *,bool shape);
Theorem four_color_mask_action_cons(DefinitionState *);
Theorem four_color_mask_action_normalized(DefinitionState *,unsigned direction,unsigned palette);

/* Natural(x) => structureAdd(x,y) = intAdd(x,toNat(y)). */
Theorem four_color_add_natural(DefinitionState *,Symbol x,Symbol y);

/* Natural(remainder) && Natural(prefix) => sub(prefix+remainder,prefix)=remainder. */
Theorem four_color_subtract_sum(DefinitionState *,Symbol prefix,Symbol remainder);

/* Natural(m), Natural(k), k in m => Natural(sub(m,natSucc(k))) and
 * sub(m,k)=natSucc(sub(m,natSucc(k))). */
Theorem four_color_subtract_before(DefinitionState *,Symbol endpoint,Symbol index);
/* For natural index, prefix and width, if index is outside prefix, its
 * structural difference is natural and membership translates to the suffix. */
Theorem four_color_suffix_index(DefinitionState *,Symbol index,Symbol prefix,Symbol width);

/* Shared scalar rule: in(0,natSucc(x)) = True. */
Theorem four_color_zero_successor_member(DefinitionState *,Symbol x);
/* Kernel computations for bounded von Neumann numerals. */
Theorem four_color_ordinal_member_case(DefinitionState *,Symbol element,unsigned size);
Theorem four_color_ordinal_literal_natural(DefinitionState *,unsigned);
Theorem four_color_ordinal_literal_next(DefinitionState *,unsigned);
Theorem four_color_ordinal_literal_member(DefinitionState *,unsigned index,unsigned size);
Theorem four_color_ordinal_literal_equal(DefinitionState *,unsigned,unsigned);
typedef Theorem (*FourColorOrdinalCase)(unsigned,Theorem,void *);
Theorem four_color_ordinal_cases(DefinitionState *,Symbol element,unsigned size,Theorem member,Symbol goal,
                                FourColorOrdinalCase,void *);

/* Guarded natural index + checked length bound gives ordinary graphApply. */
Theorem four_color_bounded_value(DefinitionState *,Symbol word,Symbol index,
                               Theorem natural_index,Theorem length_bound);
/* A native conjunction fold over a natural end equals its bounded quantifier. */
Theorem four_color_bounded_row_law(DefinitionState *,Symbol fold,Symbol row,Symbol end,
                                 Symbol data,Theorem natural_end);
Theorem four_color_reflection_theorem(DefinitionState *,const char *);
Theorem four_color_embedding_mirror(DefinitionState *,const char *);
Theorem four_color_embedding_transport(DefinitionState *,const char *,Symbol);
Theorem four_color_occurrence_faces(DefinitionState *,const char *,Symbol);
Theorem four_color_embedding_extension(DefinitionState *,const char *,Symbol);
Theorem four_color_embedding_patch(DefinitionState *,const char *,Symbol);
Theorem four_color_embedding_cotrace(DefinitionState *,const char *,Symbol);
Theorem four_color_embedding_diagram(DefinitionState *,const char *,Symbol);
Theorem four_color_configuration_exclusion_witness(DefinitionState *);
Theorem four_color_encoding_occurrence_transport(DefinitionState *);
Theorem four_color_contract_edge(DefinitionState *,const char *,Symbol);
Theorem four_color_walkup_face_surgery(DefinitionState *,Symbol);
Theorem four_color_patch_theorem(DefinitionState *,const char *,Symbol);
Theorem four_color_patch_coloring(DefinitionState *,const char *,Symbol);
Theorem four_color_patch_restriction(DefinitionState *,const char *,Symbol);
/* Fixed global tree induction. kind=0: malformed; 1: leaf(a); 2: fork(a,b).
 * The callback proves P(node) under guard. Child facts are supplied only for
 * kind=2 in induct; cases supplies no induction hypotheses. */
typedef Theorem (*FourColorBulkStep)(DefinitionState *,Symbol guard,unsigned kind,
 Symbol node,Symbol a,Symbol b,Theorem left,Theorem right,void *data);
Theorem four_color_bulk_cases(DefinitionState *,Symbol predicate,Symbol node,FourColorBulkStep,void *);
Theorem four_color_bulk_induct(DefinitionState *,Symbol predicate,FourColorBulkStep,void *);
Theorem four_color_bulk_fact(DefinitionState *,const char *,Symbol,Symbol);
Theorem four_color_bulk_list_valid(DefinitionState *);
Theorem four_color_bulk_range_length(DefinitionState *);
Theorem four_color_bulk_readback_block(DefinitionState *);
Theorem four_color_bulk_readback(DefinitionState *);
Theorem four_color_bulk_rule_locality(DefinitionState *);
Theorem four_color_bulk_valuation(DefinitionState *);
Theorem four_color_bulk_solution(DefinitionState *);
Theorem four_color_bulk_agreement(DefinitionState *);
Theorem four_color_bulk_default(DefinitionState *);
Theorem four_color_bulk_rule_fork(DefinitionState *);
Theorem four_color_bulk_fold_fork(DefinitionState *);
Theorem four_color_bulk_rule_leaf(DefinitionState *);
Theorem four_color_bulk_fold_leaf(DefinitionState *);
Theorem four_color_cover_hit(DefinitionState *,Symbol target);
Theorem four_color_palette_hit(DefinitionState *,Symbol target);
Theorem four_color_palette_good(DefinitionState *,Symbol target);
Theorem four_color_cover_good(DefinitionState *,Symbol target);
Theorem four_color_code_good_step(DefinitionState *,Symbol target,bool palette);
Theorem four_color_trace_active_views(DefinitionState *,Symbol target);
Theorem four_color_mask_trace(DefinitionState *,unsigned direction,unsigned palette);
Theorem four_color_mask_trace_tables(DefinitionState *);
Theorem four_color_matching_closure(DefinitionState *,Symbol target);
Theorem four_color_matching_oriented(DefinitionState *,Symbol target,bool equality);
/* Shared checked view; all fields retain the explicit guard of matching.
 * carrier n is toNat(original count), including in member/involution laws. */
typedef struct {
  DefinitionState *s;Symbol guard,n,m,at;
  Theorem matching,injective,function,domain,range,involution,noncross;
} FourColorMatchingView;
FourColorMatchingView four_color_matching_view(DefinitionState *,Theorem matching);
Theorem four_color_matching_mate_member(const FourColorMatchingView *,Theorem member);
Theorem four_color_matching_chord(DefinitionState *,Symbol target);
Theorem four_color_matching_complement(DefinitionState *,Symbol target);
Theorem four_color_matching_carrier(DefinitionState *,Symbol target);
Theorem four_color_matching_set_finite(DefinitionState *);
Theorem four_color_matching_set_membership(DefinitionState *);
Theorem four_color_matching_empty(DefinitionState *);
Theorem four_color_matching_set_empty(DefinitionState *);
Theorem four_color_matching_restriction(DefinitionState *,Symbol target);
Theorem four_color_matching_chord_restriction(DefinitionState *,Symbol target);
Theorem four_color_matching_even(DefinitionState *,Symbol target);
Theorem four_color_matching_union(DefinitionState *,Symbol);
Theorem four_color_matching_edge(DefinitionState *,Symbol);
Theorem four_color_matching_first_split(DefinitionState *,Symbol);
Theorem four_color_matching_first_decomposition(DefinitionState *,Symbol);
Theorem four_color_matching_first_round_trip(DefinitionState *,Symbol);
Theorem four_color_matching_disjoint_union(DefinitionState *,Symbol);
Theorem four_color_matching_separated_union(DefinitionState *,Symbol);
Theorem four_color_matching_single_chord(DefinitionState *,Symbol);
Theorem four_color_matching_enclosed_union(DefinitionState *,Symbol);
Theorem four_color_matching_first_reconstruction(DefinitionState *,Symbol);
Theorem four_color_matching_first_recovery(DefinitionState *,Symbol);
Theorem four_color_matching_pair_reconstruction(DefinitionState *,Symbol);
Theorem four_color_matching_transport(DefinitionState *,Symbol);
Theorem four_color_matching_cyclic(DefinitionState *,Symbol);
Theorem four_color_matching_shift_transport(DefinitionState *,Symbol);
Theorem four_color_matching_shift_forward(DefinitionState *,Symbol);
Theorem four_color_matching_inverse_transport(DefinitionState *,Symbol);
Theorem four_color_matching_selection_transport(DefinitionState *,Symbol);
Theorem four_color_matching_selection_edges(DefinitionState *,Symbol);
Theorem four_color_matching_prepend_pair(DefinitionState *,Symbol);
Theorem four_color_matching_prepend_selection(DefinitionState *,Symbol);
Theorem four_color_matching_leading_mates(DefinitionState *,Symbol);
Theorem four_color_matching_smooth_interval(DefinitionState *,Symbol);
Theorem four_color_matching_smooth_interval_selection(DefinitionState *,Symbol);
Theorem four_color_matching_smooth_leading(DefinitionState *,Symbol);
Theorem four_color_matching_smooth_leading_selection(DefinitionState *,Symbol);
Theorem four_color_recursion_at_zero(DefinitionState *,Symbol);
Theorem four_color_recursion_at_empty(DefinitionState *,Symbol);
Theorem four_color_recursion_one(DefinitionState *,Symbol seed,Symbol body);
Theorem four_color_embedding_theorem(DefinitionState *,const char *);
Theorem four_color_contract_theorem(DefinitionState *,const char *,Symbol);
Theorem four_color_orbit_theorem(DefinitionState *,const char *,Symbol);
Theorem four_color_map_foundation(DefinitionState *,const char *,Symbol);
Theorem four_color_map_relabel(DefinitionState *,const char *,Symbol);
Theorem four_color_map_clamped_coloring(DefinitionState *,Symbol,bool point);
Theorem four_color_map_xor_coloring(DefinitionState *,Symbol,bool point);
Theorem four_color_patch_trace(DefinitionState *,const char *,Symbol);
Theorem four_color_permutation_skip(DefinitionState *,const char *,Symbol);
Theorem four_color_walkup_edge(DefinitionState *,const char *,Symbol);
Theorem four_color_walkup_cycle(DefinitionState *,const char *,Symbol);
Theorem four_color_walkup_count(DefinitionState *,const char *,Symbol);
Theorem four_color_walkup_euler(DefinitionState *,const char *,Symbol);
Theorem four_color_walkup_planarity(DefinitionState *,const char *,Symbol);
Theorem four_color_cyclic_planarity(DefinitionState *,const char *,Symbol);
Theorem four_color_paired_walkup(DefinitionState *,const char *,Symbol);
Theorem four_color_ring_reroot(DefinitionState *,const char *,Symbol);
Theorem four_color_short_orbit(DefinitionState *,Symbol,bool triple);
Theorem four_color_orbit_period_two(DefinitionState *,Symbol);
Theorem four_color_node_perimeter_cycle(DefinitionState *);
Theorem four_color_paired_perimeter(DefinitionState *,const char *,Symbol);
Theorem four_color_node_coloring(DefinitionState *,const char *,Symbol);
Theorem four_color_incoming_trace(DefinitionState *,const char *,Symbol);
Theorem four_color_trace_xor_telescope(DefinitionState *,const char *,Symbol);
Theorem four_color_paired_coloring(DefinitionState *,const char *,Symbol);
Theorem four_color_paired_trace(DefinitionState *,const char *,Symbol);
Theorem four_color_walkup_path(DefinitionState *,const char *,Symbol);
Theorem four_color_three_dart_map(DefinitionState *,Symbol);
Theorem four_color_moebius_path(DefinitionState *,const char *,Symbol);
Theorem four_color_clink_extend(DefinitionState *,Symbol);
Theorem four_color_clink_extension_singleton(DefinitionState *,Symbol);
Theorem four_color_face_pair_seed(DefinitionState *,Symbol);
Theorem four_color_face_pair_segment(DefinitionState *,Symbol);
Theorem four_color_perimeter_select(DefinitionState *,Symbol);
Theorem four_color_perimeter_reduction(DefinitionState *,Symbol);
Theorem four_color_swap_orbits(DefinitionState *,const char *,Symbol);
Theorem four_color_walkup_components(DefinitionState *,const char *,Symbol);
Theorem four_color_component_accounting(DefinitionState *,const char *,Symbol);
Theorem four_color_orbit_family_read(DefinitionState *,Symbol d,Symbol p,Symbol orbit,Theorem member,Symbol *root);
Theorem four_color_orbit_family_insert(DefinitionState *,Symbol d,Symbol p,Symbol orbit,Symbol root,Theorem member,Theorem equal);
Theorem four_color_component_family_read(DefinitionState *,Symbol map,Symbol component,Theorem member,Symbol *root);
Theorem four_color_component_family_insert(DefinitionState *,Symbol map,Symbol component,Symbol root,Theorem member,Theorem equal);
Theorem four_color_relabel_colorable(DefinitionState *,Symbol);
Theorem four_color_relabel_geometry(DefinitionState *,const char *,Symbol);
Theorem four_color_mirror_theorem(DefinitionState *,const char *,Symbol);
Theorem four_color_ring_index(DefinitionState *,const char *,Symbol);
Theorem four_color_ring_mirror(DefinitionState *,const char *,Symbol);
Theorem four_color_rlink_reversal(DefinitionState *,const char *,Symbol);
Theorem four_color_ring_rotation(DefinitionState *,const char *,Symbol);
/* Project through the proved equality toFiniteMap(map) = map. */
Theorem four_color_raw_map_field(DefinitionState *,Symbol selector,Symbol map,Symbol raw,Theorem);
Theorem four_color_naturalized_count(DefinitionState *,Symbol,Symbol,Theorem);
Theorem four_color_orbit_count_view(DefinitionState *,Symbol,Theorem,Theorem,Symbol,Symbol);
Theorem four_color_euler_from_counts(DefinitionState *,Symbol,Symbol,Theorem,Theorem,const Theorem[3]);
Theorem four_color_minimal_from_equalities(DefinitionState *,Symbol,Symbol,Theorem,Theorem,Theorem);
Theorem four_color_component_ranked_cover(DefinitionState *,Symbol);
Theorem four_color_constraint_theorem(DefinitionState *,const char *,Symbol);
Theorem four_color_bits_theorem(DefinitionState *,const char *);
/* Fixed counter interfaces: X=(a,b),Y=query for small-concat;
 * X=left,Y=(right0,right1) for disjoint-right. */
Theorem four_color_concat_small_disjoint(DefinitionState *);
Theorem four_color_intersection_disjoint_right(DefinitionState *);

/* Nonempty adjacent fold: normalized prefix count and exact fold value.
 * Returned theorems have the caller's scratch lifetime and retain the guard. */
typedef struct {Symbol raw,count;Theorem natural,successor_length,value;} FourColorSummaryPrefix;
FourColorSummaryPrefix four_color_summary_prefix_view(DefinitionState *,Symbol word,Symbol model,Theorem nonempty);
FourColorSummaryPrefix four_color_range_prefix_view(DefinitionState *,Symbol word,Theorem nonempty);
#endif
