#ifndef SAT_CLAUSES_H
#define SAT_CLAUSES_H
#include "theorem-dump.h"

typedef struct {
  TheoremMetadata metadata;
  Symbol last_symbol, cnf, conjunction;
  Symbol *clauses; /* cl1, cl2, ... */
  size_t count;
  Theorem *definitions; /* UINT64_MAX means absent; external slot 0 is valid. */
} SatClauses;

/* Load a snapshot and validate the named, balanced conjunction structure.
 * Clause bodies remain opaque here: absorption does not inspect literals. */
bool sat_clauses_load(const char *path, SatClauses *s);
void sat_clauses_free(SatClauses *s);
#endif
