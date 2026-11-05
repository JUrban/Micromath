#ifndef MICROMATH_PROVER_CORE_STATE_H
#define MICROMATH_PROVER_CORE_STATE_H
#include "prover/core/load-axioms.h"

typedef struct {
  uint64_t cleared;
  Theorem slots;
  size_t retained;
} ProverStateStats;

/* Load into an unused prover, preserving symbol IDs and named theorem slots.
 * Reads exactly one .umd (including EOF); caller owns the stream and metadata.
 * Uses the same foundation validation as other prover frontends. No proof steps. */
bool prover_state_load(FILE *, TheoremMetadata *, AxiomFragment);
/* Finish recording, close proof caches and reset scratch frames first.
 * Saves every reserved fact/definition and the supplied metadata, plus actual
 * unary/constant normalization laws. Unowned slots become X=X(X,X); kernel
 * dump trims trailing zeros. Does not renumber anything or destroy live handles.
 * A failed write may leave the in-memory state pruned, but still usable.
 * Enable lemma_store_begin(metadata,true) before proving to name shared lemmas. */
bool prover_state_save(FILE *, TheoremMetadata *, ProverStateStats *);
/* Internal load phase; validates and restores optional normalization records. */
void prover_state_restore_metadata(const TheoremMetadata *);
#endif
