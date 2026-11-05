#include <stdlib.h>
#include "prover.h"
#include "prover/core/load-axioms.h"

void sat_prover_load(const char *path, SatClauses *s) {
  if (!sat_clauses_load(path,s)) exit(EXIT_FAILURE);
  prover_load_axioms(&s->metadata,AXIOMS_BOOL);
}
