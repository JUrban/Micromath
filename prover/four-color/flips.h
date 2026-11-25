#ifndef MICROMATH_FOUR_COLOR_FLIP_PROVER_H
#define MICROMATH_FOUR_COLOR_FLIP_PROVER_H
#include "definitions/four-color/flips.h"
#include "scans.h"
typedef struct FourColorFlipProofs FourColorFlipProofs;
/* Interfaces 1 and 2 must prove the exact equations returned by the definition
 * factory; interface 0 must be zero (the empty law is proved here). This module
 * never admits facts. The experiment currently supplies admitted generic
 * recursion laws; ordinary-theory use must prove them. */
/* Optional early preparation, to measure finite-table work separately.
 * begin also calls this; already proved constant laws cost no kernel calls. */
void four_color_flip_prepare_programs(FourColorFlips *);
FourColorFlipProofs *four_color_flip_proofs_begin(DefinitionState *,FourColorFlips *,FourColorScans *,FourColorScanProofs *,const Theorem interfaces[3]);
Theorem four_color_flip_empty(FourColorFlipProofs *,unsigned);
Theorem four_color_flip_cons(FourColorFlipProofs *,unsigned,unsigned);
void four_color_flip_proofs_end(FourColorFlipProofs *);
#endif
