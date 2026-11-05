#ifndef MICROMATH_PROVER_CORE_LOAD_AXIOMS_H
#define MICROMATH_PROVER_CORE_LOAD_AXIOMS_H
#include "axioms.h"
#include "theorem-dump.h"

/* Import the loaded kernel into an unused prover registry, resolve stable
 * identifiers, and check the axiom descriptions without kernel mutations.
 * A stronger snapshot may supply the requested cumulative fragment. */
void prover_load_axioms(TheoremMetadata *, AxiomFragment);
/* Optionally bind the universe extension, checking the selected base formula
 * against an explicit finite decimal numeral, w, or V. No kernel operations. */
void prover_load_universes(const char *spec);
bool prover_foundation_symbol(Symbol);
Symbol prover_foundation_last(void);
#endif
