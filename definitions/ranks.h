#ifndef MICROMATH_RANK_DEFINITIONS_H
#define MICROMATH_RANK_DEFINITIONS_H
#include "definition.h"
/* Both recursions are total. The hierarchy has its usual meaning on ordinals.
 * Steps take the graph of values at members of the current argument. */
Symbol require_rank_step(DefinitionState *);
Symbol require_rank(DefinitionState *);
Symbol require_hierarchy_step(DefinitionState *);
Symbol require_hierarchy(DefinitionState *);
/* Ordinals contained in a set; an ordinal when that set is transitive. */
Symbol require_ordinal_part(DefinitionState *);
Symbol require_universe_height(DefinitionState *);
const DefinitionChallenge *rank_challenges(size_t *);
const DefinitionChallenge *rank_challenge(const char *);
#endif
