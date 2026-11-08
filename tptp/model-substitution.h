#ifndef TPTP_MODEL_SUBSTITUTION_H
#define TPTP_MODEL_SUBSTITUTION_H
#include "prover/logic/bool.h"
/* One immutable model substitution, shared by compilation and imported facts.
 * Returned application proofs remain live until end. No assumptions are added.
 */
typedef struct ModelSubstitution ModelSubstitution;
ModelSubstitution *model_substitution_begin(Symbol data);
Theorem model_substitution_term(ModelSubstitution *, Symbol term);
Theorem model_substitution_term_at(ModelSubstitution *, Symbol term,
                                   Symbol arguments);
Theorem model_substitution_equation(ModelSubstitution *, Theorem equation);
Theorem model_substitution_fact(ModelSubstitution *, Theorem fact);
/* Supply an outer definition (e.g. a named conjunction mask) to unfold once,
 * before using that symbol as an opaque constructor in this model. */
void model_substitution_define(ModelSubstitution *, Theorem definition);
typedef struct {
  uint64_t terms, facts, hits, steps;
} ModelSubstitutionStats;
ModelSubstitutionStats model_substitution_stats(const ModelSubstitution *);
void model_substitution_end(ModelSubstitution *);
/* Prepared overwrite of the extra slot in ((objects,extra),functions). */
void model_update_init(void);
ModelSubstitution *model_baseline_substitution(void);
void model_update_end(void);
Symbol model_update_operator(void);
Symbol model_update(Symbol extra, Symbol data);
Theorem model_update_application(Symbol f, Symbol x,
                                 Symbol y); /* zero if inapplicable */

#endif
