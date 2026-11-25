#ifndef MICROMATH_SAT_FILTER_INTERNAL_H
#define MICROMATH_SAT_FILTER_INTERNAL_H
#include "filter-backend.h"
#include "prover/core/export.h"
#include "prover/core/recipes.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/meet.h"

struct FilterClause;

/* Private filter representation shared by algebra, input conversion, small
 * packages and execution. All facts are kernel-derived; no admissions. */
typedef struct Filter Filter;

typedef struct FilterProgram FilterProgram;

typedef struct FilterCarry {
  Symbol u, v;
  Theorem transport, right, neutral;
} FilterCarry;

typedef struct Orientation {
  int64_t lit;
  Filter *tree;
  FilterProgram *program;
  Theorem law;
  struct Orientation *next;
} Orientation;

struct Filter {
  /* Retained proof slots and owned child references; use hold/drop. Parent
   * and selection links belong to a clause layout, not the algebra cache. */
  size_t literal_index, leaves;
  bool literal, selected, constants;
  Filter *parent;
  Symbol s, p;
  Theorem form, unary, definition, split[2], cnf_exchange[2], opposite_zero, partition,
      form_equation[2], arguments[2], idempotent, or_neutral;
  Filter *left, *right, *plain;
  Theorem cnf_fixed, embedded;
  size_t refs;
  FilterCarry *carry; /* Per-literal schemas, never per literal pair. */
  Symbol carry_pack;
  Theorem carry_p, carry_q, carry_x, carry_value, right_zero, dual, wrapped_form, wrapped_dual;
  Theorem lazy_u, lazy_v, lazy_law, signed_form, signed_idempotent;
};

typedef struct LeafIndex {
  Symbol symbol;
  Filter *parent;
  size_t next;
} LeafIndex;

struct FilterClause {
  Filter *tree;
  FilterProgram *program;
  Theorem zero;
  Orientation *orientations;
  size_t *buckets, index_size, index_used;
  LeafIndex *index;
  bool target_layout, sealed;
  struct SmallClause *small;
};

/* Fixed schemas are acquired with distinct formal atoms, then retained for
 * the session. Concrete operations never rediscover their Boolean shapes. */
enum FilterLaw {
  FL_INVOLUTION,
  FL_DEMORGAN,
  FL_SOURCE_ZERO,
  FL_FALSE_LEFT,
  FL_AND_TRUE,
  FL_PARTITION,
  FL_OR_FALSE,
  FL_TRUE_LEFT,
  FL_OPPOSITES,
  FL_RIGHT_LEAF,
  FL_CUT_BASE,
  FL_LAW_COUNT = FL_CUT_BASE + 16
};

typedef struct {
  uint64_t orientation_steps;
  uint64_t compositions;
  Filter *cnf;
  Filter **literals;
  struct FilterClause **globals;
  Theorem contradiction;
  uint64_t *global_ids;
  uint64_t global_cutoff;
  uint64_t split_calls;
  uint64_t split_boolean;
  uint64_t split_finish;
  Theorem projection;
  Theorem base;
  Symbol mask;
  size_t undo_size;
  size_t context_depth;
} FilterSession;
/* Shared backend context only. Algebra templates, small-literal packages,
 * input bridges and execution interning tables remain module-private. */
extern FilterSession filter_state;

static inline Theorem filter_substitute1(Theorem t, Theorem a, Theorem b, Theorem c) {
  Theorem r = theory_scratch_reserve(1);
  theory_require(rule_substitute1(t, a, b, c, r), "filter SUB1");
  return r;
}

static inline Theorem filter_substitute2(Theorem t, Theorem a, Theorem b, Theorem c) {
  Theorem r = theory_scratch_reserve(1);
  theory_require(rule_substitute2(t, a, b, c, r), "filter SUB2");
  return r;
}

static inline Symbol filter_and(Symbol a, Symbol b) {
  return term(boolean.And, a, b);
}

static inline Symbol filter_not(Symbol a) {
  return unary(boolean.Not, a);
}

static inline Filter *filter_hold(Filter *f) {
  if (f)
    ++f->refs;
  return f;
}

static inline int64_t filter_neg(int64_t l) {
  return l == 0 ? INT64_MIN : l == INT64_MIN ? 0 : -l;
}

/* filter-algebra.c */
/* Constructors returning Filter* own a reference. A candidate owns its
 * complete clause representation; orientation() borrows a clause-owned
 * direction. Callers retain scratch results before storing them. */
void filter_drop(Filter *f);
Theorem filter_form_equation(Filter *f, bool inverse);
Theorem filter_unary_at(Filter *f, Symbol t);
Theorem filter_argument(Filter *f, bool second);
Theorem filter_unary_at_filter(Filter *f, Filter *argument);
Theorem filter_boolean_law(enum FilterLaw kind, Symbol a, Symbol b, Symbol c);
Filter *filter_compose(Filter *l, Filter *r);
/* Definition-only composition: no composite predicate/form/unary certificates.
 * For evaluation cofactors and native right spines with literal left children.
 * Consumers must use composition definitions and leaf algebra, not f->form. */
Filter *filter_compose_unfolded(Filter *l, Filter *r);
Filter *filter_lift(Symbol s);
Filter *filter_literal(int64_t lit);
Theorem filter_fold(Filter *f, Symbol m, Theorem absorption);
Theorem filter_cached_idempotent(Filter *f);
Theorem filter_split(Filter *f, int side);
Theorem filter_idempotent(Filter *f);
void filter_clause_free(struct FilterClause *c);
Theorem filter_cnf_fixed(Filter *f);
Theorem filter_exchange_law(Filter *outer,Filter *inner);
Theorem filter_dual_law(Filter *pos, Filter *neg);
Orientation *filter_wrapped_orientation(struct FilterClause *c,int64_t lit,Theorem zero);
Theorem filter_dual_finish(Filter *pos, Filter *neg, Filter *mask, Theorem zero);
Filter *filter_literal_prefix(int64_t literal);
struct FilterClause *filter_candidate(Clause *c);
void filter_index(struct FilterClause *c);
Theorem filter_pair_refute(size_t index, Symbol mask, Theorem positive, Theorem negative);
Theorem filter_prepare_output_zero(Filter *pos, Symbol mask, Theorem zero, Theorem base);
Orientation *filter_orientation(struct FilterClause *c, int64_t lit);
Theorem filter_signed_identity(Filter *f);

/* filter-input.c */
/* Global facts returned here are borrowed, retained for the session. They
 * are materialized only when the requested representation is actually used. */
Theorem filter_global_law(size_t k);
Theorem filter_global_signed(size_t k);
bool filter_global_rup(Reader *r, Clause *c, Numbers hints);
Theorem filter_input_use(Clause *c, int64_t output);
void filter_input_end(void);

/* filter-replay.c */
/* set_local records nested-context undo; restore does not release scratch
 * facts. Program objects are opaque and own their child/leaf references. */
void filter_set_local(size_t k, Theorem fact);
void filter_context_restore(size_t mark);
void filter_assumptions(Filter *f, Theorem fact);
bool filter_global_known(size_t k);
Theorem filter_evaluate(Filter *f);
Theorem filter_close_zero(Filter *f, Theorem zero);
void filter_program_drop(FilterProgram *p);
void filter_lazy_discard(Clause *c);
void filter_lazy_global(Clause *c, int64_t output);

/* filter-small.c */
struct SmallClause *filter_small_build(struct FilterClause *clause, const int64_t *v, size_t n,
                                       enum SmallMode mode);
Theorem filter_small_output(struct FilterClause *c, int64_t lit, Filter **mask);
void filter_small_free(struct SmallClause *s);
void filter_small_end(void);
void filter_small_plan_forget(Clause *c);
enum SmallMode filter_small_choose(Clause *c, const int64_t *v, size_t n, size_t active);

/* Module lifecycle and opaque small-clause access. */
void filter_algebra_begin(void);
void filter_algebra_end(void);
void filter_input_begin(void);
Theorem filter_small_assumptions(const struct SmallClause *s);
size_t filter_small_width(const struct SmallClause *s);

#endif
