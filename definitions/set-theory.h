#ifndef SET_THEORY_DEFINITIONS_H
#define SET_THEORY_DEFINITIONS_H
#include "definition.h"

Symbol require_ordinal(DefinitionState *);
Symbol require_successor(DefinitionState *);
Symbol require_transitive_cover(DefinitionState *);
Symbol require_transitive_closure(DefinitionState *);
Symbol require_successor_ordinal(DefinitionState *);
Symbol require_natural(DefinitionState *);
Symbol require_to_nat(DefinitionState *);
Symbol require_natural_successor(DefinitionState *);
Symbol require_membership_minimum(DefinitionState *);
Symbol require_membership_progressive(DefinitionState *);
Symbol require_graph_apply(DefinitionState *);
Symbol require_graph_injective_on(DefinitionState *); /* evaluator injective on Y; no graph typing */
Symbol require_graph_restrict(DefinitionState *);
/* X=f, Y=g: graph on image(f), with value f(g(inverse(f)(b))). */
Symbol require_graph_conjugate(DefinitionState *);
Symbol require_recursion_solution(DefinitionState *);
Symbol require_descendant_recursion_solution(DefinitionState *);
Symbol require_membership_recursion(DefinitionState *);
Symbol require_natural_recursion(DefinitionState *);

typedef DefinitionChallenge SetTheoryChallenge;
const SetTheoryChallenge *set_theory_challenges(size_t *count);
const SetTheoryChallenge *set_theory_challenge(const char *name);
Symbol require_set_theory_challenge(DefinitionState *, const SetTheoryChallenge *);
#endif
