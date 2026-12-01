#ifndef MICROMATH_PROVER_LOGIC_GUARDED_H
#define MICROMATH_PROVER_LOGIC_GUARDED_H

#include "prover/sets/basic.h"

/* A guarded proof is the ordinary kernel theorem True=Impl(guard,claim).
 * These helpers never assert hypotheses: logic_assume(P) proves P->P, and
 * all subsequent rules keep their guard explicitly in the theorem. They
 * work for arbitrary Boolean guards, not only rounded ones. */
Theorem logic_assume(Symbol formula);
Theorem logic_from_truth(Symbol guard, Theorem truth); /* T=q -> guard->q */
Theorem logic_close(Theorem guarded);                 /* T->q -> T=q */
Theorem logic_rewrite(Theorem guarded, Theorem equality); /* p->a, a=b -> p->b */
/* p->a, b=a -> p->b, consuming the equality in its existing orientation. */
Theorem logic_rewrite_reverse(Theorem guarded, Theorem equality);
Theorem logic_change_guard(Theorem guarded, Theorem equality); /* a->b, a=c -> c->b */
Theorem logic_and_left(Theorem guarded);
Theorem logic_and_right(Theorem guarded);
Theorem logic_curry(Theorem guarded);                 /* (p and a)->b -> p->(a->b) */
Theorem logic_uncurry(Theorem guarded);
Theorem logic_apply(Theorem implication, Theorem argument); /* p->(a->b), p->a -> p->b */
Theorem logic_under(Symbol extra, Theorem guarded);    /* p->q -> (p and extra)->q */
Theorem logic_compose_under(Theorem first, Theorem second); /* p->(a->b), p->(b->c) -> p->(a->c) */

/* Prove rounding for recognized propositions (membership, eq, quantifiers,
 * subset, explicit rounding, and Boolean combinations). Unknown opaque
 * atoms are rejected, rather than silently assumed to be propositions. */
bool logic_proposition_available(Symbol formula); /* Shape check; no proof or assumption. */
Theorem logic_proposition(Symbol formula);             /* formula=round(formula) */
Theorem logic_round_result(Theorem equality);          /* a=b, b proposition -> round(a)=b */
Theorem logic_equivalence(Theorem forward, Theorem backward);
/* Exact raw-Boolean upper-bound decomposition:
 * eq((a||b)||p,p) = eq(a||p,p) && eq(b||p,p). */
Theorem logic_or_bound_split(Symbol a,Symbol b,Symbol p);
/* c -> (a -> b), c -> (b -> a) gives c -> eq(a,b).
 * Both endpoints must have provable roundedness. */
/* guard->conjunct, where conjunct must occur in guard's conjunction tree.
 * Extraction and weakening keep their internal paths as exact meet
 * equalities, shared within the optional bounded proof-cache scope. */
Theorem logic_extract(Symbol guard, Symbol conjunct);
/* Split a checked containment G=And(G,And(a,b)). Select children with bits
 * 0/1 of selected; unset results are zero. Each selected child is returned as
 * G=And(G,child), or True=Impl(G,child) when its bit in implications is set.
 * Related templates share one parameter substitution. No roundedness needed. */
typedef struct { Symbol guard;Theorem containment[2],implication[2],inner,outer,truth; } LogicConjunctionSplit;
/* Prepared handles have the lifetime of the recipe/scratch scope. */
LogicConjunctionSplit logic_prepare_conjunction_split(Symbol guard);
void logic_conjunction_split(const LogicConjunctionSplit *,Theorem containment,
                             unsigned selected,unsigned implications,Theorem children[2]);
Theorem logic_weaken(Symbol guard, Theorem guarded);
Theorem logic_or_intro(Theorem guarded, Symbol other, bool right);
Theorem logic_or_cases(Theorem disjunction, Theorem first_case, Theorem second_case);
/* p->(a or b), (p and a)->q, (p and b)->q -> p->q; arbitrary Boolean values. */
/* Propagate one guarded equality through an operation, keeping the other
 * argument fixed. second selects the changed argument; requires ite propagation. */
Theorem logic_eq_argument(Symbol operation, Theorem equality, Symbol fixed, bool second);
Theorem logic_eq_congruence(Symbol operation, Theorem first, Theorem second);
/* p->eq(a,b), p->eq(c,d) -> p->eq(operation(a,c),operation(b,d));
 * operation must support the existing uniform equality propagation. */
Theorem logic_eq_symmetry(Theorem guarded);
Theorem logic_eq_transitive(Theorem first, Theorem second);
Theorem logic_eq_rewrite(Theorem statement, Theorem equality);
/* p->a, p->eq(a,b) -> p->b */
Theorem logic_contradiction(Theorem positive, Theorem negative, Symbol conclusion);
/* p->a, p->not(a) -> p->conclusion; arbitrary Boolean values. */

/* p->a, p->not(a) -> True=not(p)(X,Y), without an intermediate p->false. */
Theorem logic_refute(Theorem positive, Theorem negative);

#endif
