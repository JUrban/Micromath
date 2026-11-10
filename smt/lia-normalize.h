#ifndef MICROMATH_LIA_NORMALIZE_H
#define MICROMATH_LIA_NORMALIZE_H
#include "linear-normalize.h"
#include "prover/arithmetic/linear.h"
typedef struct LiaComparison LiaComparison;
typedef struct LiaEquality LiaEquality;
#define LIA_EQUALITY_CACHE_CAPACITY 64
typedef struct {
  DefinitionState *s;NumeralProver *numbers;LinearNormalizer *linear;
  LiaComparison *comparisons;size_t comparison_count,comparison_capacity;
  LiaEquality *equalities;size_t equality_count;
  uint64_t equality_hits,equality_builds,equality_evictions;
  size_t chain_inputs,chain_outputs,chain_paths,chain_links,chain_bulk;
  uint64_t chain_conversion_steps,chain_join_steps;
} LiaNormalizer;
LiaNormalizer *lia_normalizer_begin(DefinitionState *);
void lia_normalizer_end(LiaNormalizer *);
/* Unconditional exact equality, with ordinary scratch lifetime even if its
 * cached proof is subsequently evicted. Expensive results use a bounded LRU. */
Theorem lia_equal(LiaNormalizer *,Symbol a,Symbol b);
/* Cached exact le(a,b)=le(c,d), independently of conflict assumptions.
 * Borrowed comparison proofs are not evicted; valid until normalizer end. */
Theorem lia_compare_equal(LiaNormalizer *,Symbol a,Symbol b,Symbol c,Symbol d);
/* Cached le(a+1,b)=less(a,b), oriented for a single guarded SUB1 rewrite.
 * Comparison results live until normalizer end. */
Theorem lia_discrete_equal(LiaNormalizer *,Symbol a,Symbol b);
#endif
