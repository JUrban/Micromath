#ifndef MICROMATH_LIST_DEFINITIONS_H
#define MICROMATH_LIST_DEFINITIONS_H
#include "definition.h"
/* A list is a function graph whose domain is a natural number. No element
 * type or universe assumption. False is the empty list. */
Symbol require_is_list(DefinitionState *);
Symbol require_to_list(DefinitionState *);
Symbol require_list_length(DefinitionState *);
Symbol require_list_singleton(DefinitionState *);
Symbol require_list_concat(DefinitionState *);
/* cons(value,list), snoc(list,value). */
Symbol require_list_cons(DefinitionState *);
Symbol require_list_snoc(DefinitionState *);
/* Tail of toList(X), empty when X is not a list or is empty. */
Symbol require_list_tail(DefinitionState *);
/* listSet(L,(i,value)) updates toNat(i) in toList(L), preserving length.
 * An index outside the length leaves the normalized list unchanged. */
Symbol require_list_set(DefinitionState *);
/* Map a one-context-argument body over toList(X); argument 2 binds. */
Symbol require_list_map(DefinitionState *);
const DefinitionChallenge *list_challenges(size_t *);
const DefinitionChallenge *list_challenge(const char *);
#endif
