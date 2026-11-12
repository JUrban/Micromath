#ifndef MICROMATH_PROVER_LOGIC_BOOL_H
#define MICROMATH_PROVER_LOGIC_BOOL_H

#include "axioms.h"
#include "prover/core/theory.h"

/* Returning proof functions leave only their result in scratch; all their
 * intermediate slots are reused. The result remains valid until its caller
 * resets the enclosing scratch mark. Axioms and interned definitions may be
 * returned directly from retained storage. Use theory_keep() only for results
 * that must survive a reset. Example:
 *   ScratchMark mark = theory_scratch_mark();
 *   Theorem saved = theory_keep(bool_or_associative(a, b, c));
 *   theory_scratch_reset(mark);
 * Terms only intern their definitions; normalization itself generates no
 * temporary proofs. Request proof_app when an application proof is needed. */

/* Taken from the old test.c. Scratch needs 2 slots (3 for eq_symm).
 * Scratch must not overlap input theorems; dest may overlap scratch.
 * Reserve these slots with theory_scratch_reserve() before calling. */
void subst_const(Theorem laws, Symbol u, Symbol v, Theorem dest, Theorem scratch);
void eq_unfold(Theorem eq, Theorem unfold, Theorem dest, Theorem scratch);
void unique_out(Theorem first, Theorem second, Theorem dest, Theorem scratch);
void eq_symm(Theorem eq, Theorem dest, Theorem scratch);

/* Applications are interned; projections, f(X,Y), constants, and registered
 * unary/pair laws avoid unnecessary nodes. app returns out = f(x,y).
 * Definitions are retained for substitution and Boolean evaluation. */
Theorem proof_app(Symbol f, Symbol x, Symbol y);
/* Application builder with caller-controlled sharing of recursive applications.
 * The callback's results and this builder's scratch must stay live until the
 * caller finishes its batch. proof_app supplies the ordinary compact lifetime. */
typedef Theorem (*ProofApplication)(void *data, Symbol f, Symbol x, Symbol y);
Theorem proof_app_with(Symbol f, Symbol x, Symbol y, ProofApplication apply, void *data);

Symbol term(Symbol f, Symbol x, Symbol y);
Symbol unary(Symbol f, Symbol x); /* always f(x,x) */
Theorem proof_substitute(Symbol symbol, Symbol x, Symbol y);
/* A batch borrows up to 128 term and 128 application results through the
 * argument/output substitutions. It releases them on return; overflow uses
 * the same checked derivation without adding more memo entries. */
Theorem proof_instantiate(Theorem law, Symbol x, Symbol y);
Theorem proof_equation(Theorem application); /* out = term(f,x,y)(X,Y) */
Theorem proof_equation_symm(Theorem application); /* term(f,x,y) = out(X,Y) */
Theorem proof_as_application(Theorem equality, Symbol f, Symbol x, Symbol y);
/* Given out = term(f,x,y)(X,Y), return out = f(x,y). */
Theorem proof_refl(Symbol symbol);
Theorem proof_symm(Theorem equality);
Theorem proof_trans(Theorem first, Theorem second);
Theorem proof_congruence(Symbol f, Theorem x_equality, Theorem y_equality);
/* The diagonal application f(a,a)=f(b,b), also used for unary functions.
 * Evaluating the proof argument once avoids repeated derivation at callers. */
static inline Theorem proof_diagonal_congruence(Symbol f, Theorem equality) {
  return proof_congruence(f,equality,equality);
}
/* Given out=f(a,b), a=c(X,Y), b=d(X,Y), return out=f(c,d) directly.
 * Both input equalities must be exact, not guarded Boolean eq statements. */
Theorem proof_rewrite_arguments(Theorem application, Theorem x_equality, Theorem y_equality);
Theorem proof_expand(Symbol f, Symbol x, Symbol y);
/* Expand only f's outer definition, keeping its argument functions named. */
Theorem proof_expand_once(Symbol f, Symbol x, Symbol y);
Theorem proof_instantiate3(Theorem law, Symbol x, Symbol y, Symbol z);

/* Equational proofs for arbitrary symbols, with no additional axioms.
 * Each returns left = right(X,Y), with the sides shown below. */
Theorem bool_not_or(Symbol a, Symbol b);  /* not(a or b) = not(a) and not(b) */
Theorem bool_not_and(Symbol a, Symbol b); /* not(a and b) = not(a) or not(b) */
Theorem bool_or_commutative(Symbol a, Symbol b); /* a or b = b or a */
Theorem bool_or_associative(Symbol a, Symbol b, Symbol c);
/* (a or b) or c = a or (b or c) */
Theorem bool_or_distributive(Symbol a, Symbol b, Symbol c);
/* a or (b and c) = (a or b) and (a or c) */

/* Produce expression = True/False(X,Y), using only the kernel rules and the
 * declared axioms. Expressions must be closed Boolean terms. */
Theorem bool_evaluate(Symbol expression);
/* Reuse the derived truth tables across many closed evaluations. Their
 * theorem handles live in the caller's current scratch scope. */
typedef struct { Theorem not_table[2], and_table[2][2]; } BoolEvaluation;
void bool_evaluation_prepare(BoolEvaluation *context);
Theorem bool_evaluate_with(Symbol expression, const BoolEvaluation *context);
Theorem bool_or_false(Symbol expression);
Theorem bool_or_complement(Symbol a);   /* a or not(a) = True */
Theorem bool_and_idempotent(Symbol a);  /* and(a,a) = a */
Theorem bool_or_idempotent(Symbol a);   /* or(a,a) = a */
Theorem bool_and_false(Symbol a);       /* and(a,False) = False */
Theorem bool_or_true(Symbol a);         /* or(a,True) = True */
Theorem bool_implies_refl(Symbol a);    /* implies(a,a) = True */
Theorem bool_implies_true(Symbol a);    /* implies(True,a) = a */
Theorem bool_implies_absorption(Symbol a, Symbol b); /* and(a,implies(a,b)) = and(a,b) */
Theorem bool_implies_restrict(Symbol a, Symbol b); /* implies(a,and(a,b)) = implies(a,b) */
Theorem bool_implies_distributive(Symbol a, Symbol b, Symbol c);
/* implies(a,and(b,c)) = and(implies(a,b),implies(a,c)) */
/* Given True = implies(a,b), return and(a,b) = a. */
Theorem bool_implies_meet(Theorem implication);
/* Given and(a,b)=a, return True=implies(a,b). */
Theorem bool_implies_intro(Symbol a, Symbol b, Theorem meet);
/* Given True = implies(a,b) and True = a(X,Y), return True = b(X,Y). */
Theorem bool_apply_implication(Theorem implication, Theorem premise);
Theorem bool_implications_conjoin(Theorem first, Theorem second);
/* True=Impl(a,b), True=Impl(a,c) -> True=Impl(a,and(b,c)). */
Theorem bool_implies_antisymm(Theorem forward, Theorem backward);
/* True=Impl(a,b), True=Impl(b,a) -> a=b(X,Y). */
/* True=Impl(and(Impl(a,b),Impl(b,c)),Impl(a,c)), without rounding premises. */
Theorem bool_implies_chain(Symbol a, Symbol b, Symbol c);
Theorem bool_implication_transitive(Theorem first, Theorem second);
/* True=Impl(a,b), True=Impl(b,c) -> True=Impl(a,c). */
Theorem bool_and_projection(Symbol a, Symbol b, bool second);
/* True=Impl(and(a,b),second ? b : a). */
Theorem bool_implies_curry(Symbol a, Symbol b, Symbol c);
/* implies(and(a,b),c) = implies(a,implies(b,c)) */
Theorem bool_implies_not_and(Symbol a, Symbol b);
/* implies(a,b) = not(and(a,not(b))); arbitrary Boolean values. */
Theorem bool_implies_contrapositive(Symbol a, Symbol b);
/* implies(a,b) = implies(not(b),not(a)) */
Theorem bool_or_eliminate(Symbol a, Symbol b, Symbol c);
/* True = implies(and(or(a,b),and(implies(a,c),implies(b,c))),c).
 * Valid for arbitrary Boolean-algebra values; no roundedness premises. */
Theorem bool_or_intro(Symbol a, Symbol b, bool second);
/* True = implies(second ? b : a, or(a,b)), without roundedness premises. */
Theorem bool_contradiction(Symbol a, Symbol conclusion);
/* True = implies(and(a,not(a)),conclusion), without roundedness premises. */
void print_symbol(Symbol symbol);
void print_thm(Theorem theorem);

/* From g=And(a,b), ca=Not(a,a), cb=Not(b,b), prove
 * Or(ca,cb)=Not(g,g), retaining the supplied input nodes. */
Theorem bool_complement_conjunction(Theorem conjunction,Theorem left,Theorem right);

#endif
