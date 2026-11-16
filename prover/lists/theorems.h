#ifndef MICROMATH_LIST_THEOREMS_H
#define MICROMATH_LIST_THEOREMS_H
#include "definitions/lists.h"
bool list_proof_available(const DefinitionChallenge *);
Theorem require_list_theorem(DefinitionState *, const DefinitionChallenge *);
/* Specialize a named law at X=a,Y=b. truth returns True=its formula;
 * equation eliminates eq for an unconditional equality law. */
Theorem list_truth(DefinitionState *, const char *, Symbol, Symbol);
Theorem list_equation(DefinitionState *, const char *, Symbol, Symbol);
#endif
