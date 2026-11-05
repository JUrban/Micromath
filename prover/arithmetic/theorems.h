#ifndef MICROMATH_ARITHMETIC_THEOREMS_H
#define MICROMATH_ARITHMETIC_THEOREMS_H
#include "definitions/arithmetic.h"
bool arithmetic_proof_available(const DefinitionChallenge *);
Theorem require_arithmetic_theorem(DefinitionState *,const DefinitionChallenge *);
/* Transport a guarded equality through an arithmetic operation's first
 * argument, retaining the named operation rather than its unfolded body. */
Theorem arithmetic_congruence_first(DefinitionState *,Symbol operation,Theorem equality,Symbol fixed);
/* Evaluate a binder body while retaining the arithmetic operators needed
 * by that body as named applications. */
Theorem arithmetic_evaluate(DefinitionState *,Symbol witness,Symbol body,Symbol operation);
Theorem arithmetic_exists_intro(DefinitionState *,Symbol quantified,Symbol witness,Theorem at_witness,Symbol operation);
/* General integer-product identities also used by rational cross products. */
Theorem arithmetic_product_exchange(DefinitionState *,Symbol a,Symbol b,Symbol c);
Theorem arithmetic_product_normalized(DefinitionState *,Symbol a,Symbol b);
#endif
