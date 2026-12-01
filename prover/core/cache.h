#ifndef MICROMATH_PROVER_CORE_CACHE_H
#define MICROMATH_PROVER_CORE_CACHE_H
#include "prover/core/theory.h"

/* Prover-only memoization. Entries acquire slots lazily, only when filled;
 * eviction reuses them and end releases them. End also releases the scratch
 * scope, including its returned scratch proofs; use results before ending.
 * Disabled until begin. Hits copy the stored theorem into caller scratch,
 * or reuse an immutable copy owned by an active sharing scope, so later
 * eviction cannot invalidate a returned result. */
enum { PROOF_CACHE_SUBSTITUTE, PROOF_CACHE_CONTEXT, PROOF_CACHE_EVALUATE, PROOF_CACHE_EQUAL, PROOF_CACHE_EXTRACT_MEET, PROOF_CACHE_ITE_GUARD, PROOF_CACHE_PROPOSITION, PROOF_CACHE_BOOLEAN_SCHEMA };
typedef struct { unsigned operation; Symbol a,b,c; } ProofCacheKey;
typedef struct { uint64_t requests,hits,stores; size_t occupied,capacity; } ProofCacheStats;
void proof_cache_begin(size_t capacity);
bool proof_cache_active(void);
void proof_cache_end(void);
/* Release memoized facts between phases; keep the five working slots and
 * projection identities until end. Statistics remain cumulative. */
void proof_cache_clear(void);
/* Invalidate one kind of result while preserving unrelated proofs. */
void proof_cache_invalidate(unsigned operation);
ProofCacheStats proof_cache_stats(void);
/* Optionally cache up to count additional reflexivity theorems. Call once
 * after begin(); default is only X and Y. Entries remain immutable across
 * clear(), with no eviction/copying, and are released at end(). */
void proof_cache_identities(size_t count);
/* Returns zero when disabled or the bounded table is full for a new symbol. */
Theorem proof_cache_identity(Symbol symbol);
Theorem proof_cache_get(ProofCacheKey key);
void proof_cache_put(ProofCacheKey key, Theorem result, uint64_t started);

/* Copy-free sharing within one derivation. Results are read-only and survive nested scratch
 * resets until end; keep/retain any that must outlive the scope. Only scratch
 * results are adopted: existing library laws and mutable reserved workspaces
 * are never owned by this cache. No eviction, no retained derivation history.
 * May coexist with the copying cache above; sharing scopes may not nest. */
void proof_share_begin(void);
/* As above, but retain at most limit results and limit instantiation keys.
 * A full scope keeps serving
 * existing entries and leaves new results in scratch; no borrowed slot is
 * evicted or overwritten. Zero disables admission within the scope. */
void proof_share_begin_bounded(size_t limit);
void proof_share_end(void);
bool proof_share_active(void);
/* Read-only index accounting for the current scope; zero after end. Peak
 * includes old+new arrays during rehash, not theorem/instance/allocator memory.
 * Cells contain only handles; exact bodies are read from immutable owned
 * kernel theorems without retaining pointers across allocating calls. */
typedef struct { size_t entries,capacity,table_bytes,peak_table_bytes; } ProofShareStats;
ProofShareStats proof_share_stats(void);
Theorem proof_share_get(ThmBody equation);
void proof_share_save(Theorem result);
/* Skip an entire repeated instantiation. Key the source by its statement,
 * never by a mutable theorem slot. Vocabulary/flags distinguish normal-form
 * conventions; metadata changes also invalidate lookup. Entries borrow only
 * immutable results owned by the current sharing scope. */
typedef struct {
  ThmBody source;
  Symbol x,y,parameter;
  uint64_t vocabulary;
  unsigned flags;
} ProofInstanceKey;
enum {
  PROOF_INSTANCE_TEMPLATE=1u,
  PROOF_INSTANCE_EQUATION=2u,
  PROOF_INSTANCE_FIXED_OPERATOR=4u,
  PROOF_INSTANCE_IMPORTED_VOCABULARY=8u
};
Theorem proof_share_instance_get(ProofInstanceKey key);
void proof_share_instance_save(ProofInstanceKey key,Theorem result);

#endif
