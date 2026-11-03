#ifndef PROOF_CACHE_H
#define PROOF_CACHE_H
#include "theory.h"

/* Prover-only memoization. Entries acquire slots lazily, only when filled;
 * eviction reuses them and end releases them. End also releases the scratch
 * scope, including its returned scratch proofs; use results before ending.
 * Disabled until begin. Hits copy the stored theorem into caller scratch,
 * so later eviction cannot invalidate a returned result. */
enum { PROOF_CACHE_SUBSTITUTE, PROOF_CACHE_CONTEXT, PROOF_CACHE_EVALUATE, PROOF_CACHE_EQUAL, PROOF_CACHE_EXTRACT_MEET, PROOF_CACHE_ITE_GUARD };
typedef struct { unsigned operation; Symbol a,b,c; } ProofCacheKey;
typedef struct { uint64_t requests,hits,stores; size_t occupied,capacity; } ProofCacheStats;
void proof_cache_begin(size_t capacity);
void proof_cache_end(void);
/* Release memoized facts between phases; keep the five working slots and
 * projection identities until end. Statistics remain cumulative. */
void proof_cache_clear(void);
ProofCacheStats proof_cache_stats(void);
/* Stable reflexivity theorems for X,Y within the active cache scope. */
Theorem proof_cache_identity(Symbol symbol);
Theorem proof_cache_get(ProofCacheKey key);
void proof_cache_put(ProofCacheKey key, Theorem result, uint64_t started);

/* Copy-free sharing within one derivation. Results are read-only and survive nested scratch
 * resets until end; keep/retain any that must outlive the scope. Only scratch
 * results are adopted: existing library laws and mutable reserved workspaces
 * are never owned by this cache. No eviction, no retained derivation history.
 * May coexist with the copying cache above; sharing scopes may not nest. */
void proof_share_begin(void);
void proof_share_end(void);
bool proof_share_active(void);
Theorem proof_share_get(ThmBody equation);
void proof_share_save(Theorem result);

#endif
