#ifndef PROVING_FOL_H
#define PROVING_FOL_H

#include "proving-logic.h"

/* Binder-aware proof steps. Quantified subexpressions retain an explicit
 * rebased body until the next witness is supplied. This does not assume
 * pair is onto, or unrestricted context propagation for quantifiers. */
Theorem fol_evaluate(Symbol witness, Symbol body);
/* round(let(witness,body)) = evaluated proposition */
/* Evaluation carries rounding through Boolean connectives using derived
 * context laws. Object operands of membership/equality stay unrounded. */
/* Equality/membership operands may contain set images (including graph
 * domains and ranges). Their binder substitution uses proved set-context
 * laws, rather than assuming pointwise propagation for set constructors. */
Symbol fol_body(Symbol quantified, bool existential);
Symbol fol_witness(Symbol quantified, bool existential);
Theorem fol_all_eliminate(Theorem guarded, Symbol witness);
Theorem fol_all_intro(Symbol quantified, Theorem at_counterexample);
Theorem fol_exists_eliminate(Theorem guarded);
Theorem fol_exists_intro(Symbol quantified, Symbol witness, Theorem at_witness);
/* Intro rules require a guarded proof at the exact checked evaluation.
 * Elimination preserves the guard; existence uses the actual choice. */
/* guard -> (all(P) && all(Q)) becomes guard -> (P(value) && Q(value)),
 * with the same rounding/evaluation conventions as fol_all_eliminate.
 * Both bodies are evaluated together, sharing their bound environment. */
Theorem fol_all_eliminate_both(Theorem conjunction, Symbol value);
Theorem fol_all_conjunction(Symbol first, Symbol second);
/* all(and(body(first),body(second))) = and(first,second); both universal. */
Theorem fol_equal(Symbol first, Symbol second);
/* First normalize rebased bodies over finite binding environments and use
 * exact quantifier congruence when the results match. Otherwise compare
 * binder expressions by evaluating them at checked witnesses.
 * Proves equality when corresponding propositional leaves normalize to
 * the same atoms. Different atoms or connectives are rejected. */

#endif
