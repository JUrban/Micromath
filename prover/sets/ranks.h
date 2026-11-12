#ifndef MICROMATH_PROVER_RANKS_H
#define MICROMATH_PROVER_RANKS_H
#include "definitions/ranks.h"
bool rank_proof_available(const DefinitionChallenge *);
Theorem require_rank_theorem(DefinitionState *,const DefinitionChallenge *);
#endif
