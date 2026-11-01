#ifndef PROVING_FUNCTIONS_H
#define PROVING_FUNCTIONS_H

#include "proving-cantor-bernstein.h"

Symbol fun_domain(Symbol graph);
Symbol fun_image(Symbol graph);
Symbol fun_relation(Symbol graph); /* Every edge is an actual pair. */
Symbol fun_function(Symbol graph);
/* A relation with one allImpl checking the two edges p0(bvar0),p1(bvar0). */
Symbol fun_inverse(Symbol graph);  /* Image under swapping coordinates. */
Symbol fun_injective(Symbol graph);
/* function(graph) && function(inverse(graph)). Domain and image
 * are the images of its two projections; no pair-surjectivity is assumed. */
Theorem fun_inverse_relation(Symbol graph); /* True=relation(inverse(graph)) */
Theorem fun_injective_criteria(Symbol graph);
/* injectiveFun(graph) = relation(graph) &&
 * (single-valuedness in the first coordinate && in the second coordinate).
 * Both conditions keep the single paired quantifier used by function.
 * Derived using witnesses for the inverse image, not an extra axiom. */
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

/* Internal equivalent predicate used by graph proofs, established from the
 * public injectiveFun predicate by fun_injective_criteria. */
Symbol fun_injective_conditions(Symbol graph);
/* Under a common guard, e in graph and eq(x,projection(e)) imply
 * x in the corresponding projection image. Reuse the supplied equality. */
Theorem fun_projection_intro(Symbol graph, Symbol x, Symbol e, bool second,
                             Theorem member, Theorem equality);
/* Reflexive special case, preserving member's guard. */
Theorem fun_projection_member(Symbol graph, Symbol e, bool second, Theorem member);
/* Extract a graph edge and eq(x,projection(edge)), preserving the guard. */
Theorem fun_projection_witness(Symbol graph, Symbol x, bool second, Theorem member, Symbol *w);
/* Given guarded w in graph and p1(w) in a, introduce swap(w) in inverse_on. */
Theorem fun_inverse_member(Symbol graph, Symbol a, Symbol w, Theorem member, Theorem in_a);

Symbol cb_function_statement(Symbol f, Symbol g);
Theorem cb_function_theorem(Symbol f, Symbol g);
/* injectiveFun(f) && injectiveFun(g) && domain(f) subset funImage(g) &&
 * domain(g) subset funImage(f) -> exists a bijection of their domains. */

#endif
