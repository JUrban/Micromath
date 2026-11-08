#ifndef TPTP_PREPROCESS_H
#define TPTP_PREPROCESS_H
#include "theorem-dump.h"

typedef struct {
  uint64_t model,formulas,cnf,library,symbols;
  size_t statements,clauses,units;
  bool individual_costs;
  bool extra_assumptions; /* Model data is ((objects, extra), functions). */
} TptpPreprocessStats;
/* Extract guarded premises, pack model data, define the projected symbols,
 * then prove the input formulas with unrestricted quantifiers over them.
 * No axioms are added. Requires the quantifier foundation and proved metadata.
 * The five step counters partition the work (nested lemma builds are not
 * charged again to the model/formula where they were first requested). */
void tptp_preprocess(TheoremMetadata *,TptpPreprocessStats *);
#endif
