#ifndef MICROMATH_PROVER_SETS_THEOREMS_H
#define MICROMATH_PROVER_SETS_THEOREMS_H
#include "definitions/set-theory.h"
/* Expand a library definition using the standard set/logic vocabulary. */
Theorem set_theory_definition(Symbol operation,Symbol x,Symbol y);
/* Exact predicate equality: eq(ordSucc(a),ordSucc(b)) = eq(a,b). */
Theorem set_theory_successor_equality(DefinitionState *,Symbol a,Symbol b);
/* guard -> subset(bigunion(a),a), guard -> b in a, guard -> c in b
 * yields guard -> c in a, reusing the set library's shared recipe. */
Theorem set_theory_transitive_member(Symbol a,Symbol b,Symbol c,Theorem transitive,
                                     Theorem outer,Theorem inner);
bool set_theory_proof_available(const SetTheoryChallenge *);
Theorem require_set_theory_theorem(DefinitionState *, const SetTheoryChallenge *);
/* Restrict membership induction to any predicate D closed under membership:
 * closed(D) && (all a. D(a) -> ((all b in a. P(b)) -> P(a)))
 *   -> all a. D(a) -> P(a).
 * closed(D) means all a. D(a) -> all b in a. D(b).
 * D and P are arbitrary predicate bodies; their evaluations are rounded.
 * Shared proof recipe, also fetched/saved through the active lemma store. */
Theorem set_theory_restricted_induction(DefinitionState *, Symbol domain, Symbol predicate);
/* Derived context law for the defined membership-minimum binder. */
Theorem set_theory_minimum_context(DefinitionState *,Symbol predicate,Symbol environment);
/* If every x in A has y in A with rank(y) in rank(x), then A is empty.
 * Rank is arbitrary graph application: no finiteness/function premise.
 * The antecedent quantifies x, then its strictly descending witness y. */
Theorem set_theory_rank_descent(DefinitionState *,Symbol carrier,Symbol rank_graph);
#endif
