#ifndef SAT_PROVING_CLAUSES_H
#define SAT_PROVING_CLAUSES_H
#include "clauses.h"

/* Requires the snapshot to be imported into theory, with proved Boolean
 * metadata. Returns reserved theorems cnf = And(cnf,cl_i), in clause order.
 * These are kernel equalities, not implications or Boolean equality values.
 * Both children of each conjunction share their packed argument/projection
 * proofs and parent substitution; only the final kernel calls differ.
 * Caller supplies count output slots in C; no literal bodies are unfolded. */
void sat_prove_clauses(const SatClauses *s, Theorem *results);
/* Skip unselected subtrees entirely; NULL selects every clause. */
void sat_prove_needed_clauses(const SatClauses *s, Theorem *results, const bool *needed);
#endif
