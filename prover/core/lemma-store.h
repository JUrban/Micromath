#ifndef MICROMATH_PROVER_CORE_LEMMA_STORE_H
#define MICROMATH_PROVER_CORE_LEMMA_STORE_H
#include "theorem-dump.h"

/* The metadata must outlive the store. Imported theorems are already reserved
 * by theory_import_begin. Saving pins only explicitly published lemmas; normal
 * proof export uses lookup-only mode and keeps its ordinary cache lifetimes. */
void lemma_store_begin(TheoremMetadata *, bool save);
void lemma_store_end(void);
/* Producer restart only: retain named results across checkpoint boundaries. */
bool lemma_store_checkpoint_write(FILE *);
bool lemma_store_checkpoint_read(FILE *);
bool lemma_store_active(void);
/* Missing -> 0. A supplied expected statement is checked exactly. A named
 * lemma is still an actual kernel theorem, never an admission by its name. */
Theorem lemma_store_lookup(const char *key, const ThmBody *expected);
/* Read-only lookup in both this run's completed named lemmas and the dump.
 * An absent or currently-being-built lemma returns zero; nothing is built or
 * published. Use this to choose a proof whose prerequisites are available. */
Theorem lemma_find(const char *key, const ThmBody *expected);
/* Named library getter: check memory and the dump before executing build.
 * An active store and exact expected statement are required. Dependencies may
 * use other getters; cycles are rejected. Results live until store_end, or
 * longer when published. Callers retain results needed beyond that scope.
 * Use this for library facts, not temporary per-clause proof instances. */
Theorem lemma_require(const char *key, ThmBody expected,
                      Theorem (*build)(void *), void *data);
void lemma_store_publish(const char *key, Theorem);
#endif
