#ifndef SAT_LRAT_H
#define SAT_LRAT_H
#include "prover/core/theory.h"
/* One replay session. Caller owns variables; add transfers ownership of its
 * premise to the session (shared premises are reference counted). Deletion
 * releases clause certificates. The caller must not use them after deletion.
 * Initial literals additionally allow 0=false and INT64_MIN=true, preserving
 * the source tree while DIMACS omits false and represents tautologies by v|!v.
 * LRAT additions accept ordinary nonzero variable literals only.
 * Prepare proving-signed.h's Boolean library inside proof recording before
 * adding clauses. It is released by sat_lrat_end. */
void sat_lrat_begin(Symbol cnf,size_t count,const Symbol *variables);
void sat_lrat_add(uint64_t id,const int64_t *literals,size_t count,Symbol clause,
                  Theorem premise,bool globally_true);
/* Returns False=cnf(X,Y). Seekable input gets a dependency pass that skips
 * unused additions (syntax/references are still checked). Learned global
 * units are conservative roots. No recording/scope ownership is taken here. */
Theorem sat_lrat_replay(FILE *input,const char *path);
/* additions counts generated RUP clause derivations; unused_additions counts
 * skipped input additions. unit_hints and conflicts count actual propagation/
 * contradiction hints (excluding satisfied hints). */
typedef struct {
  uint64_t additions,deletions,unit_hints,conflicts,redundant_hints,global_clause_hints;
  uint64_t unused_additions;
  uint64_t kernel_steps,or_nodes,or_steps;
} SatLratStats;
/* Replay is silent on success. The frontend chooses how to present these
 * counters; kernel_steps covers replay, other counters cover the session. */
SatLratStats sat_lrat_stats(void);
void sat_lrat_end(void);
#endif
