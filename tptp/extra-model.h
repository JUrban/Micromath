#ifndef TPTP_EXTRA_MODEL_H
#define TPTP_EXTRA_MODEL_H
#include "prover/logic/meet.h"
/* The live model is fixed for its lifetime. Native unit rewriting uses the
 * common fallback of already projected objects; it also works without an
 * extra-assumption slot. Boundary transport may specialize local equations,
 * but never changes that live model or its data. */
typedef struct ExtraModel ExtraModel;
typedef Theorem (*ExtraExpand)(Symbol, Symbol, Symbol);
typedef Theorem (*ExtraMatch)(Symbol, Symbol);
typedef Theorem (*ExtraCongruence)(Symbol, Symbol, Symbol, Symbol);
ExtraModel *extra_model_begin(Symbol condition, Symbol data, ExtraExpand,
                              ExtraMatch, ExtraCongruence);
/* Preparation at an AVATAR boundary only: known gate and formula transport. */
void extra_model_gate(ExtraModel *, Theorem support);
/* Expensive context support is deferred until a binder/model rebase needs it.
 */
void extra_model_context_gates(ExtraModel *, void (*prepare)(void));
/* Optional checked alignment of model arguments after binder evaluation.
 * Returns an equality of calls, or zero; it never specializes extraAssump. */
typedef Theorem (*ExtraCanonical)(Symbol, ThmBody, bool, Symbol);
void extra_model_canonical(ExtraModel *, ExtraCanonical);
/* Register projected operators for lazy, once-per-symbol model agreement.
 * Only call at a split boundary; baseline is fixed for this model. */
void extra_model_operator(ExtraModel *, Symbol operation, Symbol baseline,
                          bool unary);
Theorem extra_model_compare(ExtraModel *, Symbol, Symbol);
/* At a split boundary with Y=((objects,e),functions), factor a closed model
 * formula through one explicit extra-parameter binder.
 * Returns C -> eq(baseline,current); no specialization of the live model. */
Theorem extra_model_parameter(ExtraModel *, Symbol current, Symbol baseline);
Theorem extra_model_round(ExtraModel *, Symbol);
Theorem extra_model_normal(ExtraModel *, Symbol);
void extra_model_end(ExtraModel *);
/* A=and(A,eq(x,y)) with A the model condition -> exact x=y, only if both
 * objects have a proved common fallback outside A. Otherwise zero. */
Theorem extra_model_exact(ExtraModel *, Theorem);
typedef struct {
  uint64_t units, hits, preparation, applications;
  uint64_t agreements, agreement_hits;
  uint64_t parameters, parameter_nodes, parameter_hits;
  uint64_t parameter_setup, parameter_transport;
} ExtraModelStats;
ExtraModelStats extra_model_stats(const ExtraModel *);
#endif
