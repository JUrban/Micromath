#ifndef PROOF_CACHE_H
#define PROOF_CACHE_H
#include "theory.h"

/* Prover-only memoization. The bounded store lives in ordinary allocated
 * scratch, never permanently reserved theorem slots. End releases the whole
 * scope, including its returned scratch proofs; use results before ending.
 * Disabled until begin. Hits copy the stored theorem into caller scratch,
 * so later eviction cannot invalidate a returned result. */
enum { PROOF_CACHE_SUBSTITUTE, PROOF_CACHE_CONTEXT, PROOF_CACHE_EVALUATE, PROOF_CACHE_EQUAL, PROOF_CACHE_EXTRACT_MEET, PROOF_CACHE_ITE_GUARD };
typedef struct { unsigned operation; Symbol a,b,c; } ProofCacheKey;
typedef struct { uint64_t requests,hits,stores; } ProofCacheStats;
void proof_cache_begin(size_t capacity);
void proof_cache_end(void);
ProofCacheStats proof_cache_stats(void);
/* Stable reflexivity theorems for X,Y within the active cache scope. */
Theorem proof_cache_identity(Symbol symbol);
Theorem proof_cache_get(ProofCacheKey key);
void proof_cache_put(ProofCacheKey key, Theorem result, uint64_t started);

#endif
