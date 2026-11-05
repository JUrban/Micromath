#ifndef MICROMATH_PROVER_CORE_DEFINITION_STATE_H
#define MICROMATH_PROVER_CORE_DEFINITION_STATE_H
#include "definitions/definition.h"
/* Attach definitions to an already imported prover. Uses its shared term
 * index and slot allocator. Named results are rooted until definitions_end;
 * serialize metadata before ending this scope if retaining those definitions. */
DefinitionState *prover_definitions_begin(TheoremMetadata *);
#endif
