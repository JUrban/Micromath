#ifndef MICROMATH_PROVER_CANTOR_BERNSTEIN_THEOREM_H
#define MICROMATH_PROVER_CANTOR_BERNSTEIN_THEOREM_H
#include "definitions/definition.h"
/* Fetch the named statement and its proof, deriving only what is missing.
 * inverse selects an alternative derivation, not a different theorem.
 * The lemma store owns the returned theorem until lemma_store_end. */
Theorem require_cantor_bernstein_theorem(DefinitionState *, bool inverse);
#endif
