#ifndef MICROMATH_PROVER_CORE_RECORD_H
#define MICROMATH_PROVER_CORE_RECORD_H
#include "proof-stream.h"

/* Prover-side GNU ld --wrap adapter. Not linked into the checker.
 * Default export shares facts, slices dependencies and reuses output slots.
 * This stage optimizes the certificate; generation-side shortcuts and the
 * optional scoped proof cache independently reduce executed kernel calls. */
bool record_proof_begin(FILE *out);
/* Diagnostic baseline: export every successful call without optimization. */
bool record_proof_begin_raw(FILE *out);
/* Also preserve symbol IDs mentioned by the input's external metadata. */
void record_proof_preserve_symbol(Symbol symbol);
bool record_proof_end(void);
uint64_t record_proof_steps(void);
uint64_t record_proof_input_steps(void);
#endif
