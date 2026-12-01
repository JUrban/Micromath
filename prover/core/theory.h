#ifndef MICROMATH_PROVER_CORE_THEORY_H
#define MICROMATH_PROVER_CORE_THEORY_H

#include "symbols.h"

/* A scratch mark is a lifetime marker, not a theorem index. */
typedef size_t ScratchMark;

/* Shared storage, independent of the Boolean axioms and proving tools.
 * Law fields describe established facts; registration adds no theorems.
 * Returned records are copies and survive node-table reallocation. */
typedef struct {
  const char *name;
  Theorem definition, constant, unary;
} TheoryNode;

/* Call kernel init() once before using this API.
 * Failures terminate even in NDEBUG builds. Do not retain get_thm() pointers
 * across kernel calls. Names supplied to theory_opaque must outlive the theory. */
void theory_require(bool ok, const char *operation);
/* Bounded read-only diagnostics: no definitions, proofs, or normalization.
 * Names are escaped; raw IDs remain authoritative. Structural difference is
 * not a claim that the terms are mathematically unequal. */
void theory_diagnose_terms(const char *operation, Symbol expected, Symbol actual);
void theory_diagnose_theorem(const char *operation, Theorem actual);
/* Optional fail-fast development guard. Zero disables that limit. Kernel-call
 * limits require active proof recording (the --wrap adapter supplies ticks).
 * Unfold limits count actual recursive definition substitutions and explicit
 * single-step expansions, including unnamed nodes. They work without recording.
 * Nested scopes count inclusive work; close in LIFO order. No rollback or
 * unproved fallback: exhaustion terminates generation. Labels must outlive scope. */
typedef struct TheoryBudget {
  const char *label;
  Symbol first, second, recent[8];
  uint64_t steps, unfolds, step_limit, unfold_limit;
  struct TheoryBudget *previous;
} TheoryBudget;
void theory_budget_begin(TheoryBudget *, const char *label, Symbol first, Symbol second,
                         uint64_t steps, uint64_t unfolds);
void theory_budget_end(TheoryBudget *);
/* Instrumentation hooks, not proof operations. */
void theory_budget_step(void);
void theory_budget_unfold(Symbol operation);
/* Protect a consecutive block. Unlike scratch, reserved slots survive resets.
 * Free-list selection/coalescing is constant-time; marking a block is linear
 * in its size, with amortized table growth. No address ordering is promised. */
Theorem theory_reserve(size_t count);
size_t theory_reserved_count(void);
/* Read-only allocator capacity for boundary-aware diagnostics and tests. */
size_t theory_slot_capacity(void);
bool theory_is_reserved(Theorem theorem);
/* Scratch uses any unreserved slots that are not currently live temporaries.
 * Resetting a mark releases temporaries created since that mark, without
 * clearing their kernel contents. Reserved slots are never released. */
ScratchMark theory_scratch_mark(void);
Theorem theory_scratch_reserve(size_t count);
void theory_scratch_reset(ScratchMark mark);
size_t theory_scratch_peak(void);
/* Optional allocator measurements. MICROMATH_SLOT_STATS=1 emits a JSON row
 * to stderr at each caller-supplied phase boundary. No kernel calls are made. */
void theory_report_slots(const char *phase,uint64_t index);
/* End a function's scratch frame, preserving only its returned theorem in
 * scratch (or returning an earlier theorem unchanged). No theorem is copied. */
Theorem theory_scratch_return(ScratchMark mark, Theorem result);
/* Preserve several results without copying; duplicates and older results are allowed. */
void theory_scratch_return_many(ScratchMark mark, size_t count, const Theorem *results);
/* Reserve an existing result in place so it survives scratch resets.
 * Already reserved results are returned unchanged; no theorem is copied. */
Theorem theory_keep(Theorem result);
/* Explicit shared ownership for disposable certificates. All owners must
 * participate; do not transfer library laws to this interface. Imported
 * theorems and definition slots remain protected. No kernel calls. */
Theorem theory_retain(Theorem result);
void theory_release(Theorem result);
/* Cache-owned reservation, allocated only when filled. keep/retain transfers
 * it to the caller; cache release then leaves that retained result alone. */
Theorem theory_cache_reserve(void);
/* Adopt scratch in place as a cache-owned slot; false for an already reserved
 * theorem. keep/retain can preserve the result when the cache ends. */
bool theory_cache_adopt(Theorem result);
void theory_cache_release(Theorem result);
/* Definition collection is opt-in, at proof boundaries. Ordinary live
 * theorems root their terms. Also register symbol arrays retained by C code;
 * the array must remain allocated until its root handle is removed. Collection
 * releases empty pages and packs sparsely occupied old pages without
 * renumbering symbols. Querying a collected node returns empty metadata. */
typedef struct TheoryRoots TheoryRoots;
TheoryRoots *theory_roots(const Symbol *symbols,size_t count);
void theory_roots_end(TheoryRoots *roots);
void theory_collect_definitions(bool force);
/* Opt-in stronger boundary: arity laws owned only by node metadata do not
 * keep an otherwise unreachable definition alive. Borrowed arity handles and
 * symbols kept in C must be retained/rooted before calling this operation.
 * Opaque and imported declarations remain protected. */
void theory_collect_temporary_definitions(bool force);
size_t theory_symbol_count(void);
Symbol theory_opaque(const char *name);
TheoryNode theory_node(Symbol symbol);
/* Return out = f(x,y), reusing an existing definition when possible.
 * Definitions are retained until an explicit collection finds them unrooted;
 * projection/reflexivity results are scratch. */
Theorem theory_define(Symbol f, Symbol x, Symbol y);
/* Exact body lookup; no allocation or kernel operations. Zero means absent. */
Theorem theory_lookup_definition(Symbol f, Symbol x, Symbol y);
void theory_constant(Symbol symbol, Theorem two_consecutive_laws);
void theory_unary(Symbol symbol, Theorem diagonal_law);
/* Changes when registered normalization laws change; guards prover caches. */
uint64_t theory_metadata_epoch(void);

/* Import declarations made directly through the kernel before the theory
 * allocator starts. The prefix is reserved once; nodes are imported in
 * order, checking each definition against its actual kernel theorem.
 * Equal definition bodies may have different imported symbols: each keeps
 * its definition, while theory_define uses the first representative. */
void theory_import_begin(Theorem theorem_limit);
/* Translate external handles: slot 0 is valid, UINT64_MAX means absent.
 * An occupied zero slot is copied to a retained nonzero slot by kernel rules. */
Theorem theory_import_theorem(Theorem theorem);
/* Reestablish the imported alias when starting a new proof recording. */
void theory_import_replay(void);
/* Ignore an appended import alias when sizing the original input prefix. */
Theorem theory_import_input_limit(Theorem used);
/* After importing a snapshot, reclaim unnamed all-zero slots. Retain any
 * named dummy facts first. Reused holes acquire ordinary, releasable ownership. */
void theory_import_reclaim_empty(void);
/* State saves are only valid outside recording, scratch and recipe scopes.
 * Clearing discarded slots uses a projection rule; retained facts are untouched. */
void theory_recording(bool active); /* recording adapter notification */
void theory_snapshot_boundary(void);
uint64_t theory_clear_unused(void);
void theory_snapshot_anchor(Theorem after); /* retain a trailing named dummy through kernel trimming */
void theory_import_node(Symbol symbol, const char *name, Theorem definition);
/* Producer-only continuation, after restoring the matching kernel snapshot.
 * Keeps slot IDs/ownership and normalization; not independent proof evidence.
 * Existing symbol roots and prefix-name storage remain owned by the caller. */
bool theory_checkpoint_write(FILE *);
bool theory_checkpoint_read(FILE *);

#endif
