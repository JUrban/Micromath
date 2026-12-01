#ifndef MICROMATH_LIST_DEFINITIONS_H
#define MICROMATH_LIST_DEFINITIONS_H
#include "definition.h"
/* A list is a function graph whose domain is a natural number. No element
 * type or universe assumption. False is the empty list. */
Symbol require_is_list(DefinitionState *);
Symbol require_to_list(DefinitionState *);
Symbol require_list_length(DefinitionState *);
/* Cyclic left rotation of toList(X), including the empty list. */
Symbol require_list_rotate_once(DefinitionState *);
/* Apply the one-step rotation to X exactly toNat(Y) times. Zero steps return X. */
Symbol require_list_rotate_by(DefinitionState *);
/* First entry of toList(X), or Y when it is empty. */
Symbol require_list_head_or(DefinitionState *);
/* Last entry of toList(X), or Y when it is empty. */
Symbol require_list_last_or(DefinitionState *);
/* Adjacent entries of toList(X) satisfy Y. Y binds the pair (earlier,later). */
Symbol require_list_path(DefinitionState *);
/* Adjacent cyclic entries satisfy Y, with the last entry linked to the first. */
Symbol require_list_cycle(DefinitionState *);
/* Some occurrence of the first value is at or before the second.
 * X is the list, Y=(first value,second value). An equal index is allowed. */
Symbol require_list_ordered_occurrence(DefinitionState *);
/* The graph of the first toNat(Y) lookups in toList(X). A prefix bound
 * ensures that all these indices belong to the source. */
Symbol require_list_prefix(DefinitionState *);
/* X agrees with Y at every index of X and its length is no greater. */
Symbol require_list_prefix_of(DefinitionState *);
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
/* Raw Boolean conjunction of let(i,Y), i < toNat(X). Argument 2 binds.
 * Rounding is deliberately left to the semantic interpretation theorem. */
Symbol require_natural_and_fold(DefinitionState *);
/* Raw conjunction of Y evaluated on every entry of toList(X); Y binds. */
Symbol require_list_and_fold(DefinitionState *);
/* Dual raw disjunction folds; the second argument binds. */
Symbol require_natural_or_fold(DefinitionState *);
Symbol require_list_or_fold(DefinitionState *);
/* Raw disjunction through choiceEnumeration below natCard(X); Y binds.
 * Finite-set interpretation requires finite(X). */
Symbol require_finite_or_fold(DefinitionState *);
const DefinitionChallenge *list_challenges(size_t *);
const DefinitionChallenge *list_challenge(const char *);
#endif
