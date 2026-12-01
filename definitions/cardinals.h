#ifndef MICROMATH_CARDINAL_DEFINITIONS_H
#define MICROMATH_CARDINAL_DEFINITIONS_H
#include "definition.h"

Symbol require_equipotent(DefinitionState *);
/* X=A, Y=previous-value graph. Remove its range from A; choose an unused
 * element, or return A itself when exhausted (regularity gives A not in A). */
Symbol require_choice_remainder(DefinitionState *);
Symbol require_choice_step(DefinitionState *);
/* X=A, Y=stage. Membership recursion is total; ordinal stages enumerate A.
 * The graph contains (b, choiceEnumeration(A,b)) for b in the given stage. */
Symbol require_choice_enumeration(DefinitionState *);
Symbol require_choice_enumeration_graph(DefinitionState *);
/* First exhausted ordinal. It need not be the least equipotent ordinal. */
Symbol require_choice_length(DefinitionState *);
Symbol require_cardinal(DefinitionState *);
Symbol require_cardinality(DefinitionState *);
Symbol require_uniform_disjoint_family(DefinitionState *);

/* Existence of an injective set graph with domain X and range contained in Y. */
Symbol require_injects_into(DefinitionState *);
/* finite(X) = natural(card(X)); natCard(X) = toNat(card(X)). */
Symbol require_finite(DefinitionState *);
Symbol require_nat_cardinality(DefinitionState *);
/* Sum the integer interpretations of a one-binder body on a finite set. */
Symbol require_integer_finite_set_sum(DefinitionState *);
/* Parity of normalized cardinality; false on infinite sets. */
Symbol require_set_parity(DefinitionState *);
/* Indices below toNat(X) where rounded graph values Y(k), Y(k+1) differ. */
Symbol require_sequence_changes(DefinitionState *);
Symbol require_cycle_changes(DefinitionState *);

const DefinitionChallenge *cardinal_challenges(size_t *);
const DefinitionChallenge *cardinal_challenge(const char *);
#endif
