#ifndef SAT_ENCODING_H
#define SAT_ENCODING_H
#include "clauses.h"

typedef struct { int64_t *literals; size_t count; } SatClauseLiterals;
typedef struct {
  size_t nvars, count;
  Symbol *variables;
  SatClauseLiterals *clauses;
} SatEncoding;

/* Recover DIMACS numbering and literal order from the snapshot. No kernel
 * mutations. Requires sat.variables metadata and the builder's balanced trees.
 * Failure frees all partially decoded data and supplies a static diagnostic. */
bool sat_encoding_read(const SatClauses *s, SatEncoding *e, const char **error);
void sat_encoding_free(SatEncoding *e);
#endif
