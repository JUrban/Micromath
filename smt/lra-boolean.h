#ifndef MICROMATH_LRA_BOOLEAN_H
#define MICROMATH_LRA_BOOLEAN_H
#include "lra-encoding.h"
void lra_boolean_proofs_begin(DefinitionState *);
void lra_boolean_proofs_end(void);
/* Roundedness is proved once per expression, including named input aliases. */
Theorem lra_proposition(Symbol);
void lra_boolean_alias(Symbol,Theorem exact);
/* Global Tseitin clause, or source=>assertion clause in SAT meet form. */
Theorem lra_prove_boolean_clause(size_t);
#endif
