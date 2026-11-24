#ifndef MICROMATH_PROVER_LOGIC_EQ_H
#define MICROMATH_PROVER_LOGIC_EQ_H

#include "prover/logic/ite.h"

/* All results use the usual scratch lifetime. eq and kernel equality are
 * different: the former is a Boolean value, the latter a ThmBody equation. */
Symbol eq_value(Symbol a, Symbol b);
/* eq(round(a),round(b)) = round(iff(a,b)). */
Theorem eq_round_iff(Symbol a, Symbol b);
/* eq(round(c),True) = round(c), with no roundedness premise for c. */
Theorem eq_round_true(Symbol c);
Theorem eq_reflexive(Symbol a);             /* True = Eq(a,a) */
Theorem eq_proposition(Symbol a, Symbol b);  /* eq(a,b) = round(eq(a,b)) */
Theorem eq_select(Symbol a, Symbol b);       /* I(eq(a,b),a,b) = b */
Theorem eq_introduce(Theorem exact);         /* a=b(X,Y) -> True=Eq(a,b) */
Theorem eq_eliminate(Theorem truth);         /* True=Eq(a,b) -> a=b(X,Y) */
Theorem eq_symmetry_rule(Theorem truth);     /* True=Eq(a,b) -> True=Eq(b,a) */
Theorem eq_transitivity_rule(Theorem ab, Theorem bc);

/* Universally proved Boolean laws, with no hypotheses. */
Theorem eq_symmetry(Symbol a, Symbol b);     /* True = Impl(eq(a,b),eq(b,a)) */
Theorem eq_symmetric_values(Symbol a, Symbol b); /* eq(a,b) = eq(b,a) */
Theorem eq_implies(Symbol a, Symbol b);
/* True=Impl(eq(a,b),Impl(a,b)); arbitrary Boolean values, no rounding premise. */
Theorem eq_transitivity(Symbol a, Symbol b, Symbol c);
/* True = Impl(and(eq(a,b),eq(b,c)),eq(a,c)) */
Theorem eq_ite_branches(Symbol c, Symbol a, Symbol b);
/* True = Or(eq(I(c,a,b),a),eq(I(c,a,b),b)) */
Theorem eq_let_substitution(Symbol a, Symbol b, Symbol body);
/* True = Impl(eq(a,b),eq(let(a,body),let(b,body))).
 * The body can be opaque: only let's ite law is needed to propagate the
 * equality guard, with no pointwise or ite propagation assumption on body. */
/* True = roundBool(c) -> eq(let(roundBool(c),body),let(True,body)).
 * The body remains opaque, even when it contains quantifiers or choices.
 * Rounding is essential: c itself need not be True when roundBool(c) is True. */
Theorem eq_let_round_true(Symbol c, Symbol body);
Theorem eq_pointwise_congruence(Symbol f, Symbol a, Symbol b, Symbol fixed);
/* True=Impl(eq(a,b),eq(f(a,fixed),f(b,fixed))), for f supporting ite propagation. */
Theorem eq_right_congruence(Symbol f, Symbol a, Symbol b, Symbol fixed);
/* True=Impl(eq(a,b),eq(f(fixed,a),f(fixed,b))), with the same ite requirement. */
/* True=Impl(and(eq(a,b),eq(c,d)),eq(f(a,c),f(b,d))).
 * Requires the same uniform ite propagation as unary argument rewriting. */
Theorem eq_binary_congruence(Symbol f, Symbol a, Symbol b, Symbol c, Symbol d);
Theorem eq_pair_injective(Symbol a, Symbol b, Symbol c, Symbol d);
/* True=Impl(eq(pair(a,b),pair(c,d)),and(eq(a,c),eq(b,d))). */

/* Rewrite the first argument of any function; exact equality works even
 * for opaque functions without an ite propagation law. */
Theorem eq_rewrite_left(Theorem equality, Symbol f, Symbol fixed);
/* Given True=Eq(a,b), replace immediate arguments a by b in a theorem
 * True=f(x,y). Nested contexts can be represented as defined functions. */
Theorem eq_rewrite_statement(Theorem equality, Theorem statement);

/* Given True=Impl(c,eq(a,b)), derive I(c,a,b)=b without assuming c=True. */
Theorem eq_conditional_select(Theorem implication);
Theorem eq_conditional_select_meet(Theorem premise); /* C=And(C,eq(a,b)) */
/* Given I(c,a,b)=b, derive True=Impl(round(c),eq(a,b)). The rounded guard
 * is necessary: the converse with raw c requires c=round(c). */
Theorem eq_conditional_intro(Symbol c, Symbol a, Symbol b, Theorem selection);
/* I(c,a,b)=b -> round(c)=And(round(c),eq(a,b)). */
Theorem eq_conditional_intro_meet(Symbol c,Symbol a,Symbol b,Theorem selection);
/* Under the same implication, derive I(c,f(a,d),f(b,d))=f(b,d).
 * This uses the uniform ite propagation interface for f. */
Theorem eq_conditional_rewrite(Theorem implication, Symbol f, Symbol fixed);
/* Given the implication plus True=c(X,Y), return True=Eq(a,b). */
Theorem eq_assuming_condition(Theorem implication, Theorem condition);
/* Rewrite a statement with the implication and an explicit proof of c. */
Theorem eq_conditional_statement(Theorem implication, Theorem condition, Theorem statement);
/* Given True=Impl(c,eq(a,b)), derive and(c,f(a,d))=and(c,f(b,d)).
 * This preserves the raw Boolean guard, even when c is not rounded. */
Theorem eq_conditional_mask(Theorem implication, Symbol f, Symbol fixed);
/* Given that implication and True=Impl(c,f(a,d)), derive
 * True=Impl(c,f(b,d)). No separate assumption c=True is needed. */
Theorem eq_conditional_implication(Theorem implication, Symbol f, Symbol fixed, Theorem statement);

#endif
