#ifndef MICROMATH_BOOLEAN_PROVER_H
#define MICROMATH_BOOLEAN_PROVER_H
#include "bool.h"
/* Proves Boolean-algebra identities for arbitrary symbols. This module only
 * needs the Boolean fragment: neither rounding nor conditional axioms are used.
 * Supplied atoms are opaque, including atoms containing other supplied atoms.
 * Not/And/Or/Impl/Iff/Xor are traversed. All other terms must be listed as atoms.
 * NOT_TAUTOLOGY describes the abstract schema; it does not disprove a concrete
 * formula whose atoms have additional relationships. Failure leaves *out zero.
 * Budget counts shape, normalization, splitting and residual proof visits.
 * Recursion beyond 512 also reports exhaustion. Cache hits skip search.
 * Anonymous schemas use the active proof cache; an opt-in saving lemma store
 * also publishes them for later theory development. */
typedef enum { BOOLEAN_PROVED, BOOLEAN_NOT_TAUTOLOGY, BOOLEAN_BUDGET_EXCEEDED,
               BOOLEAN_UNSUPPORTED } BooleanStatus;
#define BOOLEAN_DEFAULT_BUDGET 16384
/* Cumulative process counters; compare snapshots around a proof phase. */
typedef struct { uint64_t builds,cache_hits,work,splits,closed_branches,memo_hits; } BooleanProverStats;
BooleanProverStats boolean_prover_stats(void);
BooleanStatus boolean_prove(Symbol,size_t atom_count,const Symbol *atoms,size_t budget,Theorem *out);
BooleanStatus boolean_equal(Symbol left,Symbol right,size_t atom_count,const Symbol *atoms,size_t budget,Theorem *out);
/* Convenience entry points use the default budget and distinct diagnostics. */
Theorem boolean_tautology(Symbol,size_t atom_count,const Symbol *atoms);
Theorem boolean_equation(Symbol left,Symbol right,size_t atom_count,const Symbol *atoms);
/* Retrieve once, instantiate repeatedly without shape traversal or search.
 * Signature = supplied atom order; duplicate/unused parameters are allowed.
 * Handles own a template independently of cache eviction and scratch resets.
 * Instances have scratch lifetime and survive releasing their handle. */
typedef struct BooleanLemma BooleanLemma;
BooleanStatus boolean_lemma_acquire(Symbol,size_t atom_count,const Symbol *atoms,size_t budget,BooleanLemma **out);
BooleanStatus boolean_equation_acquire(Symbol left,Symbol right,size_t atom_count,const Symbol *atoms,size_t budget,BooleanLemma **out);
Theorem boolean_lemma_apply(const BooleanLemma *,size_t atom_count,const Symbol *arguments);
void boolean_lemma_release(BooleanLemma *);
#endif
