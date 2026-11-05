#ifndef SAT_PROVER_H
#define SAT_PROVER_H
#include "clauses.h"
/* Untrusted prover import: resolve and validate the named Boolean/pairing axioms
 * and import all symbols. Later axioms/opaque symbols need no SAT handles.
 * Derive Boolean metadata only AFTER proof recording begins. */
void sat_prover_load(const char *path, SatClauses *s);
#endif
