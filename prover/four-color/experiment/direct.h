#ifndef FOUR_COLOR_DIRECT_H
#define FOUR_COLOR_DIRECT_H
#include "prover/logic/bool.h"
typedef Theorem (*ExperimentalAssumption)(Symbol,Symbol,Symbol,Symbol,const char *);
void direct_prepare(ExperimentalAssumption);
/* Proves True = (valid => union_of_patterns). Uses absorption facts,
 * deterministic constraint propagation and case splitting; no SAT/LRAT code. */
Theorem direct_coverage(Symbol valid,Symbol patterns,size_t n,const Symbol *atoms);
#endif
