#ifndef MICROMATH_PROVER_LOGIC_ITE_H
#define MICROMATH_PROVER_LOGIC_ITE_H

#include "prover/logic/bool.h"

/* Same scratch-result lifetime as proving-bool. No proof here adds axioms. */
Symbol ite(Symbol condition, Symbol then_value, Symbol else_value);
Symbol ite_round(Symbol condition); /* ite(condition, True, False) */
Theorem ite_round_definition(Symbol condition); /* roundBool(condition) = ite_round(condition) */

/* Lift ordinary equalities through the binary Ite and Pair constructors. */
Theorem ite_rewrite(Theorem condition, Theorem then_value, Theorem else_value);

/* Uniform propagation interface for primitives AND defined functions:
 * f(I(c,a,b), I(c,d,e)) = I(c,f(a,d),f(b,e)).
 * Unary functions ignore the second selected argument as usual. Pointwise
 * operations derive propagation from the single let/ite axiom and context
 * substitution; no separate ite congruence axioms are used. Fresh opaque
 * operations still need a pointwise law. Supported definitions inherit
 * propagation, including definitions using formal constants such as ctxId.
 * An active recipe scope shares derived laws per operator, with conditions
 * and branches remaining explicit parameters. Unary/diagonal and binary
 * applications have separate schemas; a full/disabled scope derives directly.
 * This is the single place to change propagation machinery in the future. */
Theorem ite_congruence(Symbol f, Symbol c, Symbol a, Symbol b, Symbol d, Symbol e);
Theorem ite_congruence_unary(Symbol f, Symbol c, Symbol a, Symbol b);

/* Every result is the displayed left = right(X,Y). */
Theorem ite_true(Symbol a, Symbol b);                    /* I(T,a,b) = a */
Theorem ite_false(Symbol a, Symbol b);                   /* I(F,a,b) = b */
Theorem ite_diagonal(Symbol c, Symbol a);                /* I(c,a,a) = a */
Theorem ite_swap(Symbol c, Symbol a, Symbol b);          /* I(!c,a,b) = I(c,b,a) */
Theorem ite_and_condition(Symbol c, Symbol d, Symbol a, Symbol b);
/* I(c and d,a,b) = I(c,I(d,a,b),b) */
Theorem ite_or_condition(Symbol c, Symbol d, Symbol a, Symbol b);
/* I(c or d,a,b) = I(c,a,I(d,a,b)) */
Theorem ite_interchange(Symbol c, Symbol d, Symbol a, Symbol b, Symbol u, Symbol v);
/* I(c,I(d,a,b),I(d,u,v)) = I(d,I(c,a,u),I(c,b,v)) */
Theorem ite_round_condition(Symbol c, Symbol a, Symbol b);
/* I(round(c),a,b) = I(c,a,b) */
Theorem ite_round_idempotent(Symbol c);                  /* round(round(c)) = round(c) */
Theorem ite_round_not(Symbol c);                         /* round(!c) = !round(c) */
Theorem ite_round_and(Symbol c, Symbol d);               /* round(c and d) = round(c) and round(d) */
Theorem ite_round_boolean(Symbol f, Symbol a, Symbol b);
/* round(f(a,b)) = f(round(a),round(b)), for Boolean connectives (and
 * definitions built from them). Does not assume a or b is rounded. */
/* An active recipe scope shares this homomorphism per connective, including
 * calls through ite_round_not/and. Results retain the expanded ite form. */
Theorem ite_boolean_or(Symbol c, Symbol a);              /* I(c,True,a) = or(round(c),a) */
Theorem ite_boolean_implies(Symbol c, Symbol a);         /* I(c,a,True) = implies(round(c),a) */
Theorem ite_boolean_and(Symbol c, Symbol a);             /* I(c,a,False) = and(round(c),a) */
Theorem ite_boolean_selection(Symbol c, Symbol a, Symbol b);
/* I(c,a,b) = or(and(round(c),a),and(not(round(c)),b)). */
Theorem ite_mask(Symbol c, Symbol a, Symbol b);          /* and(round(c),I(c,a,b)) = and(round(c),a) */

/* Prove True=formula(X,Y) by Boolean case splitting. Each supplied theorem
 * must be atom=round(atom). Connectives are Not/And/Or/Impl/Iff/Xor; other
 * expressions are atoms and must be covered. No assumptions are introduced,
 * and even closed truth-table leaves are replayed through kernel rules.
 * Exponential in the number of atoms; intended for small logical steps. */
Theorem ite_tautology(Symbol formula, size_t atom_count, const Theorem *propositions);

#endif
