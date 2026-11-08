#ifndef MICROMATH_PROVER_CORE_SETUP_H
#define MICROMATH_PROVER_CORE_SETUP_H

#include "axioms.h"

/* Initialize the prover with the finitary or Boolean foundation: declare
 * the axioms, import symbols, and prove the corresponding derived metadata.
 * Call once after kernel init(), before any other theory allocation. */
void axioms_init(void);
void axioms_init_bool(void);

/* Prover-only phase, after all loaded nodes and theorem slots are imported.
 * Derives metadata from kernel rules; admits no axioms. */
void axioms_prove_metadata(void);
void axioms_prove_bool_metadata(void);
void axioms_prove_equality_metadata(void);
/* Equality/context/quantifier metadata, without set-theoretic symbols. */
void axioms_prove_quantifier_metadata(void);
/* Shared derived-constant helper for prover/core/setup-bool.c and setup.c. */
Theorem axioms_saved_constant(Symbol symbol);
void axioms_publish_constant(Symbol symbol, Theorem laws);
void axioms_copy_theorem(Theorem source, Theorem destination);
Theorem axioms_derive_constant(Symbol symbol, Theorem first, Theorem second);

#endif
