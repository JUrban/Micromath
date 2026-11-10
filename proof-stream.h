#ifndef PROOF_STREAM_H
#define PROOF_STREAM_H

#include "symbols.h"

/* v1: header MiPROOF\1, then opcode bytes and unsigned LEB128 operands.
 * END is mandatory and must be followed by EOF. There is no axiom-admission,
 * state-loading, metadata-changing, or final-theorem-selection command.
 * OPAQUE: expected symbol
 * DEFINE: expected symbol, f, x, y, destination
 * PROJ1/PROJ2: x, y, destination
 * REFL: a, destination
 * SUB1/SUB2: main, subst_u, subst_v, subst_x, destination
 * All theorem destinations use the kernel's ordinary overwrite semantics. */
enum { PROOF_END, PROOF_OPAQUE, PROOF_DEFINE, PROOF_PROJ1, PROOF_PROJ2,
       PROOF_REFL, PROOF_SUB1, PROOF_SUB2 };

bool proof_stream_header(FILE *stream, bool writing);
bool proof_stream_write(FILE *stream, unsigned opcode, const uint64_t *args, size_t count);
bool proof_stream_read_number(FILE *stream, uint64_t *number);
/* Replays to completion. On success last is the last established theorem's
 * body, independent of its storage slot. Empty proofs fail. */
bool proof_stream_replay(FILE *stream, ThmBody *last);

#endif
