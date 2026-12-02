#ifndef MICROMATH_FOUR_COLOR_THEOREMS_H
#define MICROMATH_FOUR_COLOR_THEOREMS_H
#include "definitions/four-color/finitary.h"
bool four_color_finitary_proof_available(const DefinitionChallenge *);
Theorem require_four_color_finitary_theorem(DefinitionState *,const DefinitionChallenge *);
/* Apply a named finitary theorem and expose its challenge formula. */
Theorem four_color_finitary_fact(DefinitionState *,const char *,Symbol,Symbol);
#endif
