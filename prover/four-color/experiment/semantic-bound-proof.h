#ifndef MICROMATH_SEMANTIC_BOUND_PROOF_H
#define MICROMATH_SEMANTIC_BOUND_PROOF_H
#include "structure-proof.h"
GroundCheckFamily semantic_bound_family(bool guarded=false);
void semantic_bound_configure(GroundCheckFamily&,bool guarded=true);
void semantic_bound_prove_guarded(StructureProof*,Symbol);
void semantic_source_bound_configure(GroundCheckFamily&);
void semantic_source_bound_prove(StructureProof*,Symbol);
#endif
