#ifndef MICROMATH_PROVER_CANTOR_BERNSTEIN_FUNCTIONS_H
#define MICROMATH_PROVER_CANTOR_BERNSTEIN_FUNCTIONS_H

#include "prover/cantor-bernstein/construction.h"
#include "prover/sets/graphs.h"

Symbol fun_inverse_on(Symbol graph, Symbol domain);
/* Swap edges whose second coordinate belongs to domain. */
/* relation(g) && e in inverse_on(g,a) ->
 * shape(e) && (swap(e) in g && p0(e) in a). Uses image witnesses, not pair eta. */
Theorem fun_inverse_edge(Symbol graph, Symbol a, Symbol e);
Theorem fun_inverse_injection(Symbol graph, Symbol domain);
/* injectiveFun(g) && subset(a,funImage(g)) ->
 * cb_injection(a,domain(g),inverse_on(g,a)) */
Theorem fun_bijection_properties(Symbol a, Symbol b, Symbol graph);
/* cb_bijection(a,b,g) -> injectiveFun(g) &&
 * (eq(domain(g),a) && eq(funImage(g),b)) */

/* Given guarded w in graph and p1(w) in a, introduce swap(w) in inverse_on. */
Theorem fun_inverse_member(Symbol graph, Symbol a, Symbol w, Theorem member, Theorem in_a);

Symbol cb_function_statement(Symbol f, Symbol g);
Theorem cb_function_theorem(Symbol f, Symbol g);
/* injectiveFun(f) && injectiveFun(g) && domain(f) subset funImage(g) &&
 * domain(g) subset funImage(f) -> exists a bijection of their domains. */

#endif
