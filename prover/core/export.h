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
/* Optional construction provenance for MICROMATH_EXPORT_PROFILE. Tags are
 * caller-defined (0..15); restore the returned tag when leaving a scope. */
unsigned proof_export_profile_scope(unsigned tag);
uint64_t proof_export_steps(void);
/* Bounded streaming slice. Preserve symbol/slot IDs and every current slot
 * value at a boundary; discard only overwritten, unreferenced derivations.
 * The final window needs only the final theorem. No new proof opcodes.
 * MICROMATH_PROOF_WINDOW_FACTS=N enables an optional N-entry exact-fact
 * dictionary and reference-counted output-slot aliases. Its memory also
 * includes O(source/output slot high-water marks) mapping arrays. The default
 * (unset or zero) preserves the original symbol/slot IDs as described above;
 * sharing still preserves symbol IDs, but remaps theorem slots. */
bool proof_window_begin(FILE *out, size_t capacity);
bool proof_window_record(unsigned opcode, const uint64_t *args, size_t count);
bool proof_window_end(void);
uint64_t proof_window_steps(void);
/* Producer checkpoint of a flushed window, including exact-fact slot maps.
 * Resume appends bytes without a second proof header. */
bool proof_window_checkpoint_write(FILE *);
bool proof_window_checkpoint_read(FILE *,FILE *output);
#endif
