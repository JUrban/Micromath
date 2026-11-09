#ifndef TPTP_PREPROCESS_H
#define TPTP_PREPROCESS_H
#include "theorem-dump.h"

typedef struct {
  bool individual_costs;
  bool extra_assumptions; /* Model data is ((objects, extra), functions). */
  /* Optional source-symbol dependency closure for a particular refutation.
   * NULL prepares the complete reusable state. The challenge is unchanged. */
  const unsigned char *needed;
  size_t needed_count;
  /* Replay consumers requesting only a CNF clause, not its closed formula.
   * Indexed by original source symbol, with the same size as needed. */
  const unsigned char *clause_only;
  /* Guard-independent interpretation with explicitly projected function
   * outputs; omit auxiliary unconditional facts not consumed by IR replay. */
  bool replay_only;
  /* Optional proof sharing per source statement. Zero admits no results;
   * exhaustion only resumes ordinary derivation, never rejects input. */
  size_t sharing_budget;
} TptpPreprocessOptions;

typedef struct {
  uint64_t model,formulas,cnf,library,symbols;
  size_t statements,clauses,units;
} TptpPreprocessStats;
static inline bool tptp_preprocess_needed(const TptpPreprocessOptions *s,Symbol op) {
  return !s->needed || (op<s->needed_count && s->needed[op]);
}
/* Extract guarded premises, pack model data, define the projected symbols,
 * then prove the input formulas with unrestricted quantifiers over them.
 * No axioms are added. Requires the quantifier foundation and proved metadata.
 * Options and selection arrays are borrowed for the duration of the call;
 * zero-initialized options prepare the complete reusable state. Pass a
 * zero-initialized statistics object, which receives only result counters.
 * The five step counters partition the work (nested lemma builds are not
 * charged again to the model/formula where they were first requested). */
void tptp_preprocess(TheoremMetadata *,const TptpPreprocessOptions *,TptpPreprocessStats *);
#endif
