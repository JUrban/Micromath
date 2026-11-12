#ifndef MICROMATH_UNIVERSE_INDEX_PROVER_H
#define MICROMATH_UNIVERSE_INDEX_PROVER_H
#include "definitions/universes.h"
bool universe_proof_available(const DefinitionChallenge *);
Theorem require_universe_theorem(DefinitionState *,const DefinitionChallenge *);
/* Exposed named formulas and closure lemmas, with guarded membership inputs. */
Theorem universe_truth(DefinitionState *,const char *,Symbol,Symbol);
Theorem universe_apply(DefinitionState *,const char *,Symbol,Symbol,Theorem);
Theorem universe_transitive_member(DefinitionState *,Symbol index,Symbol a,Symbol b,Theorem outer,Theorem inner);
Theorem universe_kuratowski_member(DefinitionState *,Symbol index,Symbol a,Symbol b,Theorem first,Theorem second);
Theorem universe_product_member(DefinitionState *,Symbol index,Symbol a,Symbol b,Theorem first,Theorem second);
#endif
