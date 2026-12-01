#ifndef MICROMATH_FOUR_COLOR_FLIP_PROVER_H
#define MICROMATH_FOUR_COLOR_FLIP_PROVER_H
#include "definitions/four-color/flips.h"
#include "scans.h"
typedef struct FourColorFlipProofs FourColorFlipProofs;
/* Ordinary kernel equations: kind 0 emit(identity,X)=X; kind 1
 * advance(identity,X)=identity; kind 2 run(X,identity)=toList(X). */
Theorem four_color_program_identity(DefinitionState *,unsigned kind);
Theorem four_color_program_cons(DefinitionState *);
Theorem four_color_program_empty(DefinitionState *);
Theorem four_color_program_normalized(DefinitionState *);
/* All program interfaces are obtained from ordinary cached kernel proofs. */
/* Optional early preparation, to measure finite-table work separately.
 * begin also calls this; already proved constant laws cost no kernel calls. */
void four_color_flip_prepare_programs(FourColorFlips *);
FourColorFlipProofs *four_color_flip_proofs_begin(DefinitionState *,FourColorFlips *,FourColorScans *,FourColorScanProofs *);
Theorem four_color_flip_empty(FourColorFlipProofs *,unsigned);
Theorem four_color_flip_cons(FourColorFlipProofs *,unsigned,unsigned);
void four_color_flip_proofs_end(FourColorFlipProofs *);
#endif
