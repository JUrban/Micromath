#ifndef MICROMATH_LIA_CONFLICTS_H
#define MICROMATH_LIA_CONFLICTS_H
#include "lia-certificate.h"
#include "lia-normalize.h"
void lia_prepare(DefinitionState *);
void lia_prepare_bridges(DefinitionState *,LiaNormalizer *);
Theorem lia_prove_conflict(DefinitionState *,LiaNormalizer *,const LiaConflict *,Symbol *clause);
#endif
