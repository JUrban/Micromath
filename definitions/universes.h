#ifndef MICROMATH_UNIVERSE_DEFINITIONS_H
#define MICROMATH_UNIVERSE_DEFINITIONS_H
#include "definition.h"
typedef enum { UNIVERSE_FINITE, UNIVERSE_OMEGA, UNIVERSE_ALL } UniverseDomainKind;
typedef struct {
  UniverseDomainKind kind;
  Symbol base;
  /* Finite base constructors, most significant bit first. Zero has no bits.
   * Decimal is decoded from those bits, not from evaluation of any sets. */
  unsigned char *bits;
  size_t bit_count;
  char *decimal;
} UniverseDomain;
UniverseDomain definition_universe_domain(DefinitionState *);
void definition_universe_domain_free(UniverseDomain *);
/* Checked concrete access: rejects foundations with no guaranteed universe. */
/* Check availability without constructing any terms. */
void definition_require_universe(DefinitionState *);
Symbol definition_universe_zero(DefinitionState *);
/* Checked access: requires at least two guaranteed universes. */
Symbol definition_universe_one(DefinitionState *);
Symbol require_universe_count(DefinitionState *); /* finite only, arity zero */
Symbol require_selected_universe_set(DefinitionState *); /* finite only */
Symbol require_selected_universe(DefinitionState *);
Symbol require_universe_next(DefinitionState *);
Symbol require_universe_index(DefinitionState *); /* univ(alpha) */
Symbol require_universe_index_graph(DefinitionState *);
Symbol require_universe_index_defined(DefinitionState *);
const DefinitionChallenge *universe_challenges(size_t *);
const DefinitionChallenge *universe_challenge(const char *);
#endif
