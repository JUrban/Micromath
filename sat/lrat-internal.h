#ifndef MICROMATH_SAT_LRAT_INTERNAL_H
#define MICROMATH_SAT_LRAT_INTERNAL_H
#include "lrat.h"
#include "lrat-options.h"
#include "text.h"
#include "equality.h"
#include "prover/logic/signed.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"

typedef struct {
  Symbol symbol;
  Theorem definition;
  size_t left, right, index;
  bool negative;
  unsigned signs;
  SignedPacking cache;
} Node;

/* Optional proof data. Header-only records participate in complete LRAT
 * validation/planning without allocating this payload; see Memory-layout.md. */
typedef struct {
  struct FilterClause *filtered;
  Symbol symbol;
  Theorem absorption, truth, conversion;
  Node *nodes;
  size_t used, root;
  Numbers deferred; /* Validated recipe, retained only until its sole use. */
  size_t pins;
  Theorem input_law;
  int64_t input_output;
} ClauseProof;

typedef struct Clause {
  uint64_t id;
  Numbers literals;
  off_t hint_position;
  size_t hint_line;
  uint64_t *goal_bits;
  size_t goal_words;
  uint64_t last_proof_use, first_proof_use, proof_uses;
  ClauseProof *proof;
  struct Clause *next;
  bool needed;
  bool small_counted;
  bool conflict_needed;
  bool active;
  bool native_input;
} Clause;

typedef struct {
  uint64_t id;
  bool deletion;
  Numbers literals, hints;
  off_t hint_position;
  size_t hint_line;
} LratStep;

typedef struct {
  LratOptions options;
  /* Stable clause records, logical activity, and proof-free plan results.
   * Only lrat.c mutates the clause index itself. */
  size_t table_used;
  size_t proof_payloads, peak_proof_payloads;
  Clause *all_clauses;
  bool declared_inputs;
  bool plan_attempted;
  bool dependencies_planned;
  bool goals_planned;
  uint64_t initial_count;
  FILE *planned_file;
  uint64_t replay_row;
  /* Borrowed source variables; rooted for the complete session. */
  size_t nvars;
  const Symbol *variables;
  /* Shared assignment workspace. Signed facts use the key of the falsified
   * literal; filter fixed points use the key of the established literal.
   * Input conversion is responsible for crossing that polarity convention.
   * Local facts are scratch handles, valid only in their epoch/context. */
  Theorem *global;
  Theorem *local;
  size_t *epoch;
  size_t round_id;
  Symbol cnf;
  Symbol environment;
  Theorem environment_app;
  Theorem cnf_false;
  uint64_t join_count;
  uint64_t join_steps;
  uint64_t unit_count;
  uint64_t conflict_count;
  uint64_t skipped_count;
  uint64_t global_hint_count;
  uint64_t additions;
  uint64_t deletions;
  uint64_t rup_steps;
  uint64_t unused_additions;
} LratSession;
/* The public prover has one active session, like the underlying kernel.
 * Module-private caches stay in their owner; this holds shared replay state. */
extern LratSession lrat_state;

static inline uint64_t lrat_hash(uint64_t v) {
  v ^= v >> 30;
  v *= UINT64_C(0xbf58476d1ce4e5b9);
  v ^= v >> 27;
  return v;
}

static inline bool lrat_constant_literal(int64_t lit) {
  return lit == 0 || lit == INT64_MIN;
}

static inline size_t lrat_literal_key(int64_t lit) {
  theory_require(!lrat_constant_literal(lit), "expected a SAT variable literal");
  uint64_t v = (uint64_t)(lit < 0 ? -lit : lit);
  theory_require(v && v <= lrat_state.nvars, "literal outside snapshot variables");
  return 2 * ((size_t)v - 1) + (lit < 0);
}

static inline Symbol lrat_atom(int64_t lit) {
  if (lrat_constant_literal(lit))
    return lit ? boolean.True : boolean.False;
  return lrat_state.variables[lrat_literal_key(lit) / 2];
}

/* lrat.c */
/* Insert transfers ownership of a stable heap record. Find/active borrow it.
 * Release drops unpinned certificates, preserving the logical record/ID. */
void lrat_clause_insert(Clause *c);
Clause *lrat_clause_find(uint64_t id);
void lrat_clause_release(Clause *c);
void lrat_clause_prepare(Clause *c);
Clause *lrat_active_clause(Reader *r, int64_t id, bool deletion);

/* lrat-plan.c */
/* The caller frees both Numbers arrays and the Reader's line buffer. Syntax
 * validation applies even to rows outside the needed dependency closure. */
bool lrat_read_step(Reader *r, LratStep *step, bool positions);

/* lrat-signed.c: signed views are also used by direct global filter UP. */
void lrat_signed_begin(void);
void lrat_signed_end(void);
void lrat_signed_build(Clause *c, Numbers list, Symbol loaded);
Clause *lrat_signed_new(uint64_t id, Numbers list, Symbol loaded);
Theorem lrat_signed_contradiction(Theorem truth, Theorem falsity, bool negative);
Theorem lrat_signed_propagate(Clause *c, int64_t unit);
void lrat_signed_learn(Clause *c);
void lrat_signed_rup(Reader *r, Clause *c, Numbers hints);

#endif
