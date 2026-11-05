#ifndef MICROMATH_PROVER_CORE_EXPORT_H
#define MICROMATH_PROVER_CORE_EXPORT_H
#include "proof-stream.h"

/* Untrusted certificate optimizer, used only by the recording adapter.
 * Sources must be captured before the kernel overwrites a destination. */
void proof_export_begin(void);
void proof_export_preserve(Symbol symbol);
size_t proof_export_source(Theorem source);
void proof_export_record(unsigned opcode, const uint64_t *args, const size_t *sources);
bool proof_export_write(FILE *out);
void proof_export_free(void);
uint64_t proof_export_steps(void);
#endif
