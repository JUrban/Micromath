#ifndef SAT_LRAT_H
#define SAT_LRAT_H
#include "prover/core/theory.h"
/* Implementation map, proof representations and ownership: sat/INTERNALS. */
/* One replay session. Caller owns variables; add borrows its premise and
 * retains the certificates it needs. Deletion releases those certificates.
 * Initial literals additionally allow 0=false and INT64_MIN=true, preserving
 * the source tree while DIMACS omits false and represents tautologies by v|!v.
 * LRAT additions accept ordinary nonzero variable literals only.
 * Prepare prover/logic/signed.h's Boolean library inside proof recording before
 * adding clauses. It is released by sat_lrat_end. */
/* CNF-carrying filters are the default. MICROMATH_SAT_FILTERS=0 selects the
 * original signed backend. Boolean environment switches consistently accept
 * 0=off and 1=on; configuration is captured once by sat_lrat_begin.
 *
 * MICROMATH_FILTER_EMBED_CNF=0 selects plain filters.
 * MICROMATH_FILTER_SMALL=auto|generic|light|heavy controls small-clause
 * preparation (default auto); MICROMATH_FILTER_NO_SMALL=1 aliases generic.
 * MICROMATH_FILTER_PROFILE=1 reports its preparation/application costs at end.
 * Seekable proofs get output-aware learned trees and joint binary/ternary
 * preparation. MICROMATH_FILTER_LEGACY=1 disables those optimizations for A/B
 * measurements. MICROMATH_FILTER_BINARY=1 is the older direction heuristic
 * for cases without an output plan.
 * Global UP keeps signed facts. Input clauses are converted to filters only
 * on effective use, after removing globally false literals; a unit or empty
 * remainder uses direct signed propagation. Literal/global filter views are
 * created only when requested by a filter-context proof. */
/* Planned learned clauses prepare their required directions, retain only
 * execution certificates, and release those after the last effective use.
 * Input data and global-unit certificates retain their existing ownership.
 * MICROMATH_FILTER_KEEP_PREPARATION=1 disables this lifetime optimization
 * for comparisons; nonseekable proofs use the existing conservative path. */
bool sat_lrat_filters_enabled(void);
void sat_lrat_begin(Symbol cnf,size_t count,const Symbol *variables);
/* Optional two-phase input: declare all clauses without constructing proofs,
 * plan on the LRAT file, then add proofs only for needed initial clauses.
 * IDs remain consecutive, including skipped inputs. Planning rewinds a
 * seekable file; a nonseekable file conservatively needs all inputs.
 * Filter mode also performs a proof-free replay to record requested output
 * positions in dynamically sized bitvectors, with no clause-width cutoff.
 * Planning is independent of compact versus raw kernel-proof export.
 * Keep the same file open and unchanged until replay. Initial/learned units
 * used as global facts are conservative roots, as are initial empty clauses. */
void sat_lrat_declare(uint64_t id,const int64_t *literals,size_t count);
bool sat_lrat_plan(FILE *input,const char *path);
bool sat_lrat_needed(uint64_t id);
/* Imported clauses keep their original OR tree; the literals must match its
 * leaves in order. A defined SAT atom remains a leaf even if its body is OR. */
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
