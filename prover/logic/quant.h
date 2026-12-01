#ifndef MICROMATH_PROVER_LOGIC_QUANT_H
#define MICROMATH_PROVER_LOGIC_QUANT_H

#include "prover/logic/ctx.h"
#include "prover/logic/ite.h"

Symbol quant_exists(Symbol predicate);
Symbol quant_choice(Symbol predicate);
Symbol quant_all(Symbol predicate);
/* Both arguments are predicates in the same bound-variable context. */
Symbol quant_exists_and(Symbol first, Symbol second);
Symbol quant_all_implies(Symbol premise, Symbol conclusion);

/* Results have scratch lifetime and require no assumptions on the
 * predicate's syntax. Extensionality is derived, not an axiom. */
Theorem quant_exists_intro(Symbol witness, Symbol predicate);
/* True = Impl(round(let(witness,predicate)),exists(predicate)) */
Theorem quant_choice_equal_body(Symbol first, Symbol second);
/* all(eq(P,Q)) -> eq(choice(P),choice(Q)); derived from context propagation. */
Theorem quant_choice_extensional(Symbol first, Symbol second);
/* True = Impl(all(iff(first,second)),eq(choice(first),choice(second))) */
/* Pointwise equality lifts through a quantifier, with no pair-eta axiom. */
Theorem quant_all_equal_body(Symbol first, Symbol second);
Theorem quant_exists_equal_body(Symbol first, Symbol second);
/* round(let(w,eq(a,b))) = eq(let(w,a),let(w,b)), arbitrary object bodies. */
Theorem quant_evaluate_object_equality(Symbol witness,Symbol first,Symbol second);
/* round(let(w,eq(round(P),round(Q)))) =
 * eq(round(let(w,P)),round(let(w,Q))). No Boolean-valuedness assumption. */
Theorem quant_evaluate_equality(Symbol witness, Symbol first, Symbol second);

/* choice(P) * E = choice(rebase(P,E)); no inverse for E is needed. */
Theorem quant_choice_context(Symbol predicate, Symbol env);
/* choice(P) = choice(round(P)), using the expanded ite form of round. */
Theorem quant_choice_round(Symbol predicate);
/* Quantifiers ignore rounding of their bodies. */
Theorem quant_exists_round(Symbol predicate);
Theorem quant_all_round(Symbol predicate);
/* Unrestricted context propagation derived from Choice propagation. */
Theorem quant_exists_context(Symbol predicate, Symbol env);
Theorem quant_all_context(Symbol predicate, Symbol env);

/* Definitions and their consequences, proved without additional axioms. */
Theorem quant_exists_and_definition(Symbol first, Symbol second);
/* existsAnd(first,second) = exists(and(first,second)) */
Theorem quant_all_implies_definition(Symbol premise, Symbol conclusion);
/* allImpl(premise,conclusion) = all(implies(premise,conclusion)) */
Theorem quant_bounded_duality(Symbol selector,Symbol predicate);
/* allImpl(S,P) = not(existsAnd(S,not(P))), with arbitrary raw bodies. */
Theorem quant_bounded_all_duality(Symbol selector,Symbol predicate);
/* not(allImpl(selector,not(predicate))) = existsAnd(selector,predicate).
 * Neither body needs to be rounded. */
Theorem quant_exists_witness(Symbol predicate);
/* exists(predicate) = round(let(choice(predicate),predicate)) */
Theorem quant_all_and(Symbol first, Symbol second);
/* all(and(first,second)) = and(all(first),all(second)), arbitrary bodies. */
Theorem quant_all_definition(Symbol predicate);
/* all(predicate) = not(exists(not(predicate))) */
Theorem quant_exists_proposition(Symbol predicate);
/* exists(predicate) = round(exists(predicate)) */
Theorem quant_all_counterexample(Symbol predicate);
/* all(F) = round(let(choice(not(F)),F)) */
Theorem quant_all_eliminate(Symbol value, Symbol predicate);
/* True = Impl(all(F),round(let(value,F))) */
Theorem quant_all_implies_eliminate(Symbol value,Symbol selector,Symbol predicate);
/* True = Impl(allImpl(S,P),Impl(round(let(value,S)),round(let(value,P)))).
 * No evaluation of S or P: a shared domain proof can discharge the selector. */
Theorem quant_all_proposition(Symbol predicate);
/* all(F) = round(all(F)) */
Theorem quant_exists_singleton(Symbol value, Symbol predicate);
/* existsAnd(eq(bvar0,ctxLift(value)),predicate) = round(let(value,predicate)) */
Theorem quant_exists_monotone(Symbol first, Symbol second, Theorem at_witness);
/* Let w=choice(first). Given True=Impl(guard,
 *   Impl(round(let(w,first)),round(let(w,second)))),
 * return True=Impl(guard,Impl(exists(first),exists(second))).
 * The supplied proof is checked at that exact witness, not asserted. */

Symbol quant_rebase(Symbol predicate, Symbol env);
/* F * pair(bvar0,lift(env)): change the free environment under a binder. */
Theorem quant_rebase_at(Symbol witness, Symbol predicate, Symbol env);
/* let(w,rebase(F,E)) = F * pair(w,E) */
Theorem quant_rebase_lift(Symbol value, Symbol env);
/* rebase(lift(a),E) = lift(a * E) */
Theorem quant_let_compose(Symbol witness, Symbol predicate, Symbol env);
/* let(w,F) * E = let(w * E,rebase(F,E)) */
Theorem quant_round_compose(Symbol value, Symbol env);
/* round(a) * E = round(a * E) */
Theorem quant_exists_compose(Symbol predicate, Symbol env, Symbol inverse, Theorem left_inverse);
Theorem quant_all_compose(Symbol predicate, Symbol env, Symbol inverse, Theorem left_inverse);
/* Given a checked equality inverse * env = ctxId, prove
 *   exists(F) * env = exists(quant_rebase(F,env))
 *   all(F) * env = all(quant_rebase(F,env)).
 * For substitution env=pair(value,ctxId), inverse=p1(ctxId).
 * One-, two-, and three-binding environments share derived transport schemas;
 * other environments use the general derivation. The supplied inverse
 * equality is checked on every call, including schema hits.
 * These older inverse-based helpers remain available; the unrestricted
 * quant_*_context helpers also cover environments without an inverse. */

#endif
