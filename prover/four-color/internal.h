#ifndef MICROMATH_FOUR_COLOR_PROOF_INTERNAL_H
#define MICROMATH_FOUR_COLOR_PROOF_INTERNAL_H
#include "theorems.h"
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

/* Natural(x) => structureAdd(x,y) = intAdd(x,toNat(y)). */
Theorem four_color_add_natural(DefinitionState *,Symbol x,Symbol y);

/* Natural(remainder) && Natural(prefix) => sub(prefix+remainder,prefix)=remainder. */
Theorem four_color_subtract_sum(DefinitionState *,Symbol prefix,Symbol remainder);

/* Natural(m), Natural(k), k in m => Natural(sub(m,natSucc(k))) and
 * sub(m,k)=natSucc(sub(m,natSucc(k))). */
Theorem four_color_subtract_before(DefinitionState *,Symbol endpoint,Symbol index);

/* Shared scalar rule: in(0,natSucc(x)) = True. */
Theorem four_color_zero_successor_member(DefinitionState *,Symbol x);

/* Guarded natural index + checked length bound gives ordinary graphApply. */
Theorem four_color_bounded_value(DefinitionState *,Symbol word,Symbol index,
                               Theorem natural_index,Theorem length_bound);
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
Theorem four_color_cover_good(DefinitionState *,Symbol target);
Theorem four_color_matching_closure(DefinitionState *,Symbol target);
Theorem four_color_matching_chord(DefinitionState *,Symbol target);
Theorem four_color_matching_complement(DefinitionState *,Symbol target);
Theorem four_color_matching_carrier(DefinitionState *,Symbol target);
Theorem four_color_matching_restriction(DefinitionState *,Symbol target);
Theorem four_color_matching_chord_restriction(DefinitionState *,Symbol target);
Theorem four_color_matching_even(DefinitionState *,Symbol target);
Theorem four_color_matching_union(DefinitionState *,Symbol);
Theorem four_color_matching_edge(DefinitionState *,Symbol);
Theorem four_color_matching_first_split(DefinitionState *,Symbol);
Theorem four_color_recursion_at_empty(DefinitionState *,Symbol);
Theorem four_color_embedding_theorem(DefinitionState *,const char *);
Theorem four_color_contract_theorem(DefinitionState *,const char *,Symbol);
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
