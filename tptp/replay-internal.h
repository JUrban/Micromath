#ifndef MICROMATH_TPTP_REPLAY_INTERNAL_H
#define MICROMATH_TPTP_REPLAY_INTERNAL_H
#include "avatar-plan.h"
#include "extra-model.h"
#include "ir.h"
#include "proof-forms.h"
#include "model-substitution.h"
#include "preprocess.h"
#include "prover/core/cache.h"
#include "prover/core/definition-state.h"
#include "prover/core/library.h"
#include "prover/core/load-axioms.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/core/profile.h"
#include "prover/core/setup.h"
#include "prover/core/state.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/binder.h"
#include "prover/logic/fol.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/meet-equality.h"
#include "prover/logic/meet-quant.h"
#include "prover/logic/signed.h"
#include "split-guards.h"
#include "term-layout.h"
#include "formula-order.h"
#include <inttypes.h>
#include <errno.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>


typedef struct {
  const char *name;
  size_t arity;
  bool predicate, skolem, abbreviation;
  Symbol component_value;
  Theorem component_bridge, component_reverse;
  Theorem component_transport[2]; /* Baseline assumptions -> current model. */
  IrNode *component; /* AVATAR: universally closed clause, shared SAT atom. */
  Symbol *layout; /* UINT64_MAX for an unused formal parameter. */
  size_t slots;
  Symbol op;
  Theorem input, output;
} Decl;
typedef struct ClauseTree ClauseTree;
typedef struct UnitPrefix {
  Symbol prefix;
  unsigned uses;
  Theorem rule;
  struct UnitPrefix *tail;
} UnitPrefix;
typedef struct {
  IrNode *name, *binders, *literals, *formula;
  Theorem fact, full_fact;
  Theorem unit_rule[2]; /* Binary clause specialized to an excluded operand. */
  ProofFixedY *unit_instance[2]; /* Fixed model and ground-prefix invariance. */
  ProofFixedY *clause_instance[2]; /* Compact and first-class clause views. */
  UnitPrefix *unit_prefix[2]; /* Active partial transition lemmas. */
  ClauseTree *tree; /* Persistent ground-clause view; unchanged branches share. */
  SplitGuard *guard; /* Non-null for a mixed FO/split clause. */
  size_t *activation; /* Literal -> sorted guard member, SIZE_MAX for FO. */
  size_t plain_count;
  Symbol full_value;
  bool propositional;
} Step;
typedef struct Binding {
  IrNode *name, *annotation;
  Symbol value;
  Theorem proof;
  bool object;
  unsigned depth;
  struct Binding *next, *shadow;
} Binding;
typedef struct {
  size_t *ids, count;
} Dependencies;
typedef struct AliasInstance {
  Decl *decl;
  Symbol model, result, argument;
  Symbol *values;
  struct AliasInstance *next;
} AliasInstance;
typedef struct {
  Symbol symbol;
  size_t ordinary, abbreviation, component; /* Declaration index + 1. */
  bool used;
} DeclSymbol;
typedef struct { IrNode *name; Binding *value; } BindingEntry;
typedef struct {
  IrNode **binders, *body;
  size_t count;
  bool exists;
} QuantBlock;
typedef struct {
  Symbol key;
  uint64_t value;
} WalkEntry;
typedef struct {
  WalkEntry *entries;
  size_t capacity, count;
} WalkMemo;
typedef struct MaskFrame MaskFrame;
typedef struct { MaskFrame *after; Theorem proof; } MaskJump;
struct MaskFrame {
  Symbol value, parent;
  Theorem definition;
  MaskFrame *outer,*previous;
  size_t level,jump_count;
  MaskJump *jumps;
  WalkMemo inclusions;
};
struct ClauseTree {
  Symbol atom;
  bool negative;
  unsigned signs;
  Theorem shape;
  size_t count, references;
  SignedPacking packing;
  struct ClauseTree *left, *right;
};



typedef struct MotiveMemo {
  IrNode *term,*variable;
  ThmBody equality;
  Symbol data,condition;
  unsigned depth,mode;
  size_t count;
  uint64_t hash;
  Symbol *values;
  Theorem proof;
  struct MotiveMemo *next;
} MotiveMemo;


/* Owned by one translation. No clause, binding, or model state survives it. */
typedef struct Replay {
  TheoremMetadata metadata;
  Decl *decls;
  size_t decl_count;
  size_t *split_index;
  Step *steps;
  size_t step_count;
  Dependencies *dependencies;
  size_t *step_index, *last_use, *dependency_uses, current_record;
  Binding *bindings;
  Symbol C, toU, model_data;
  ModelSubstitution *model_substitution;
  ModelSubstitutionStats model_stats;
  SplitGuards *split_guards;
  SplitGuard *base_guard, *active_split_guard;
  uint64_t split_definition_steps, split_first_order_steps, split_propositional_steps;
  size_t split_count, mixed_count, split_propositional_count;
  unsigned context_depth;
  TermLayouts *layouts;
  const Ir *input_ir;
  bool *validated_objects;
  bool *introduced_symbols;
  size_t layout_slots;
  uint64_t alias_calls, alias_hits, alias_folded, alias_identity;
  size_t abbreviation_count;
  AliasInstance **alias_table;
  size_t alias_capacity, alias_count;
  DefinitionState *definitions;
  FolFold *folds;
  size_t fold_count;
  IrNode *conjecture_record;
  const char *current_step;
  bool show_costs, use_extra_model, use_split_model;
  bool restrict_avatar, native_equalities;
  bool automatic_avatar;
  unsigned proof_depth_limit, match_budget;
  uint64_t reused_continuation_assumptions;
  uint64_t direct_unit_propagations;
  uint64_t prepared_unit_applications, unit_cut_applications;
  uint64_t unit_prefix_builds, unit_prefix_uses;
  uint64_t structural_case_nodes;
  uint64_t component_assumption_uses;
  uint64_t guarded_unit_propagations;
  size_t boolean_budget;
  size_t sharing_budget;
  AvatarPlan avatar_schedule;
  ExtraModel *extra_model;
  bool model_boundary_prepared;
  uint64_t native_rewrites, branch_entries, branch_entry_steps, branch_exit_steps;
  ExtraModelStats branch_model_stats;
  Theorem branch_support, projection_idempotent;
  unsigned recipe_depth;
  uint64_t recipe_start, recipe_steps, recipe_last, recipe_library_steps;
  bool recipe_symbol_stack[512];
  DeclSymbol *decl_symbols;
  size_t decl_symbol_capacity, decl_symbol_count;
  BindingEntry *binding_table;
  size_t binding_capacity, binding_count;
  Theorem *normal_cache;
  size_t normal_capacity;
  Symbol *normal_touched;
  size_t normal_count, normal_touched_capacity;
  WalkMemo split_atoms;
  MaskFrame *masks;
  WalkMemo mask_frames;
  uint64_t mask_jump_proofs, mask_inclusion_proofs, mask_inclusion_hits;
  uint64_t clause_path_records, clause_path_nodes;
  uint64_t regrouped_clauses, regrouped_shared_branches;
  MotiveMemo **motive_table;
  size_t motive_capacity, motive_count;
  uint64_t motive_hits, motive_builds;
  struct { Symbol residual,*values;size_t count,used;Theorem body; } skolem_tuple;
  uint64_t skolem_tuple_starts, skolem_tuple_reuses;
  uint64_t structural_formula_steps, structural_formula_records, structural_formula_attempt_steps;
} Replay;

bool replay_abbreviation_operator(Replay *replay, Symbol op);
Theorem replay_all_apply(Replay *replay, Theorem t, IrNode *annotation, IrNode *terms);
void *replay_allocate(Replay *replay, size_t n, size_t size);
Symbol replay_baseline_data(void);
Binding *replay_bind_variables(Replay *replay, IrNode *list);
Binding *replay_binding(Replay *replay, IrNode *n, bool object);
BindingEntry *replay_binding_entry(Replay *replay, IrNode *name,bool insert);
void replay_binding_push(Replay *replay, Binding *b);
void replay_binding_restore(Replay *replay, Binding *saved);
Theorem replay_canonical_model_at(Replay *replay, Symbol value,ThmBody h,bool unary_op,Symbol desired);
Symbol replay_canonical_type(Replay *replay, Symbol type);
Theorem replay_change(Replay *replay, Theorem t, Symbol f);
Symbol replay_clause(Replay *replay, IrNode *literals);
void replay_clause_literals(Replay *replay, ClauseTree *t, Symbol *out, size_t *index,
                            size_t capacity);
ClauseTree *replay_clause_tree(Replay *replay, Symbol value, size_t count);
void replay_clear_motives(Replay *replay);
void replay_clear_normalization(Replay *replay);
void replay_clear_skolem_tuple(Replay *replay);
Symbol replay_compile(Replay *replay, IrNode *n, unsigned mode);
bool replay_connective(Symbol op);
Theorem replay_consume_assumption(Replay *replay, Theorem law,Theorem fact);
DeclSymbol *replay_decl_symbol(Replay *replay, Symbol s);
Decl *replay_declaration(Replay *replay, const char *n, size_t arity, bool predicate);
bool replay_defined_head(Replay *replay, Symbol s, ThmBody *h);
Symbol replay_disjunction(const Symbol *s, size_t n);
Theorem replay_encode_meet(Replay *replay, Theorem t);
Theorem replay_equal(Replay *replay, Symbol a, Symbol b);
Theorem replay_eval(Replay *replay, IrNode *n, Symbol guard, unsigned depth);
Theorem replay_eval_expected(Replay *replay, IrNode *n, Symbol guard, unsigned depth,
                             Symbol expected);
Theorem replay_expand_operator(Replay *replay, Symbol op, Symbol a, Symbol b);
Theorem replay_expose_formula(Replay *replay, Theorem t);
Symbol replay_fact_claim(Theorem t);
Step *replay_find_step(Replay *replay, IrNode *n);
Theorem replay_finish(Replay *replay, Step *s);
Symbol replay_formula(Replay *replay, IrNode *n);
Theorem replay_formula_boolean_atom_equal(Replay *replay, Symbol a,Symbol b,void *data);
Symbol replay_formula_connective(IrNode *n);
Theorem replay_formula_definition_equal(Replay *replay, Symbol a,Symbol b,void *data);
Theorem replay_formula_definition_equal_heads(Replay *replay, Symbol a,Symbol b,void *data);
Theorem replay_formula_equal(Replay *replay, Symbol a, Symbol b);
Theorem replay_formula_equal_callback(Replay *replay, Symbol a,Symbol b,void *unused);
Theorem replay_formula_head(Replay *replay, Symbol s);
Theorem replay_formula_input(Replay *replay, IrNode *source, Symbol wanted, IrNode *variables);
Theorem replay_formula_region(Replay *replay, Symbol s,Symbol op,WalkMemo *memo);
Symbol replay_formula_type(Replay *replay, IrNode *n);
void replay_free_tree(ClauseTree *t);
Theorem replay_from_truth(Replay *replay, Symbol guard, Theorem t);
Symbol replay_id(Replay *replay, const char *key);
Theorem replay_incremental_clause(Replay *replay, IrNode *p,IrNode *literals,Step *pending);
void replay_index_decl(Replay *replay, Decl *d);
Theorem replay_input_fact(Replay *replay, IrNode *source, Symbol wanted, IrNode *variables);
ClauseTree *replay_keep_tree(Replay *replay, ClauseTree *t);
char *replay_key(Replay *replay, const char *prefix, const char *name);
Theorem replay_lemma(Replay *replay, const char *key);
void replay_literal_parts(Replay *replay, Symbol s, Symbol *atom, bool *negative);
void replay_mask_pop(Replay *replay, MaskFrame *frame);
void replay_mask_push(Replay *replay, MaskFrame *frame);
Symbol replay_model(Replay *replay);
Theorem replay_model_fact(Replay *replay, Theorem t);
Symbol replay_model_value(Replay *replay, Symbol s);
Symbol replay_neg(Symbol a);
bool replay_negative_fact(Theorem t);
Theorem replay_negative_universal(Symbol all);
Theorem replay_normalize(Replay *replay, Symbol s);
Symbol replay_object(Replay *replay, IrNode *n, bool project);
Theorem replay_object_compare(Replay *replay, Symbol a, Symbol b, bool optional);
Theorem replay_object_equal(Replay *replay, Symbol a,Symbol b);
Theorem replay_operator_congruence(Replay *replay, Symbol op, Symbol a, Symbol b,
                                   Symbol fixed);
Theorem replay_operator_congruence_derive(Replay *replay, Symbol op, Symbol a, Symbol b,
                                          Symbol fixed);
Decl *replay_operator_decl(Replay *replay, Symbol op);
Theorem replay_operator_meet_derive(Replay *replay, Symbol op, Symbol a, Symbol b,
                                    Symbol fixed);
Theorem replay_positive_meet(Theorem t);
void replay_prepare_dependencies(Replay *replay, Ir *ir);
Theorem replay_prove_signed_clause(Replay *replay, IrNode *p,IrNode *literals,Symbol value,Step *step);
void replay_prove_step(Replay *replay, IrNode *n);
QuantBlock replay_quant_block(Replay *replay, IrNode *n);
bool replay_quantified_part(Replay *replay, Symbol s);
void replay_recipe_cost(Replay *replay, const ProofRecipe *r, bool entering);
Theorem replay_refute(Replay *replay, Theorem a, Theorem b);
Theorem replay_refute_clause(Replay *replay, ClauseTree *t, Theorem *facts, size_t *index,
                             size_t capacity);
void replay_release_step(Step *s);
void replay_release_unit_prefix(UnitPrefix *p);
void replay_require(Replay *replay, bool b, const char *msg);
Symbol replay_residual_formula(Replay *replay, QuantBlock *q, const Symbol *prefix,
                               size_t used);
Theorem replay_residual_witness(Replay *replay, Theorem at_tuple, QuantBlock *q,
                                Symbol tuple_witness, Symbol residual);
Theorem replay_rewritten(Replay *replay, IrNode *n, Symbol guard, unsigned depth);
void replay_selectors(Symbol root, Symbol *out, size_t n);
void replay_signature(Replay *replay, IrNode *n);
void replay_split_clause(Replay *replay, ClauseTree *t, Theorem parent, Theorem *out,
                         size_t *index, size_t capacity);
Decl *replay_split_reference(Replay *replay, IrNode *n);
Symbol replay_tree_value(ClauseTree *t);
Symbol replay_tuple(const Symbol *s, size_t n);
WalkEntry *replay_walk_entry(Replay *replay, WalkMemo *m, Symbol s);
Theorem replay_weaken(Replay *replay, Theorem t, Symbol guard);
Theorem replay_zero_of(Replay *replay, Theorem t);
Theorem replay_callback_canonical_model_at(Symbol value,ThmBody h,bool unary_op,Symbol desired);
bool replay_callback_defined_head(Symbol s, ThmBody *h);
Theorem replay_callback_expand_operator(Symbol op, Symbol a, Symbol b);
Theorem replay_callback_formula_boolean_atom_equal(Symbol a,Symbol b,void *data);
Theorem replay_callback_formula_definition_equal(Symbol a,Symbol b,void *data);
Theorem replay_callback_formula_definition_equal_heads(Symbol a,Symbol b,void *data);
Theorem replay_callback_formula_equal_callback(Symbol a,Symbol b,void *unused);
Theorem replay_callback_operator_congruence(Symbol op, Symbol a, Symbol b,
                                   Symbol fixed);
Theorem replay_callback_operator_congruence_derive(Symbol op, Symbol a, Symbol b,
                                          Symbol fixed);
Theorem replay_callback_operator_meet_derive(Symbol op, Symbol a, Symbol b,
                                    Symbol fixed);
void replay_callback_recipe_cost(const ProofRecipe *r, bool entering);
void replay_callbacks_require(Replay *);
void replay_callbacks_begin(Replay *);
void replay_callbacks_end(Replay *);
#endif
