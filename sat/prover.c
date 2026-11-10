#include <stdlib.h>
#include "prover.h"
#include "prover/core/load-axioms.h"
#include "prover/core/theory.h"

void sat_prover_load(const char *path, SatClauses *s) {
  if (!sat_clauses_load(path,s)) exit(EXIT_FAILURE);
  prover_load_axioms(&s->metadata,AXIOMS_BOOL);
  for (Symbol v=0;v<=s->last_symbol;++v)
    if (s->definitions[v]!=UINT64_MAX)
      s->definitions[v]=theory_import_theorem(s->definitions[v]);
}
