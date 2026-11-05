#ifndef MICROMATH_PROVER_CORE_CONSTANTS_H
#define MICROMATH_PROVER_CORE_CONSTANTS_H
#include "prover/core/theory.h"

/* Lazy derived constancy for canonical compound terms. No metadata or
 * normal forms change. The bounded cache owns two scratch slots per entry;
 * returned instances live in caller scratch and survive cache eviction.
 * End releases the entire scope, including its outstanding scratch results. */
typedef struct { uint64_t requests, hits, builds; } ProofConstantStats;
void proof_constants_begin(size_t capacity);
void proof_constants_end(void);
ProofConstantStats proof_constants_stats(void);
/* Return s=s(x,y), or zero when disabled/not structurally recognized. */
Theorem proof_constant_substitute(Symbol s, Symbol x, Symbol y);
#endif
