#ifndef MICROMATH_PROVER_CORE_RECORD_H
#define MICROMATH_PROVER_CORE_RECORD_H
#include "proof-stream.h"

/* Prover-side GNU ld --wrap adapter. Not linked into the checker.
 * Default export shares facts, slices dependencies and reuses output slots.
 * This stage optimizes the certificate; generation-side shortcuts and the
 * optional scoped proof cache independently reduce executed kernel calls. */
bool record_proof_begin(FILE *out);
/* Streaming export. Normally exports every successful call. Optional
 * MICROMATH_PROOF_WINDOW_STEPS=N prunes overwritten dead derivations in
 * bounded windows, preserving symbol/slot IDs (no complete proof DAG). */
bool record_proof_begin_raw(FILE *out);
/* Also preserve symbol IDs mentioned by the input's external metadata. */
void record_proof_preserve_symbol(Symbol symbol);
bool record_proof_end(void);
uint64_t record_proof_steps(void);
uint64_t record_proof_input_steps(void);
bool record_proof_checkpoint_write(FILE *);
bool record_proof_checkpoint_read(FILE *,FILE *output);
#endif
