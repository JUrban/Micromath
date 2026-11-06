#ifndef MICROMATH_LRA_CONFLICTS_H
#define MICROMATH_LRA_CONFLICTS_H
#include "lra-certificate.h"
#include "lra-normalize.h"
/* True = disjunction of complemented premises. No source-CNF guard: theory
 * clauses hold globally. Only kernel rules and proved rational laws are used. */
Theorem lra_prove_conflict(DefinitionState *,LraNormalizer *,const LraConflict *,Symbol *clause);
#endif
