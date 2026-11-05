#ifndef MICROMATH_PROVER_CANTOR_BERNSTEIN_CONSTRUCTION_H
#define MICROMATH_PROVER_CANTOR_BERNSTEIN_CONSTRUCTION_H

#include "prover/sets/basic.h"

/* Set-sized graphs use the existing pair, not upair. Graph predicates
 * explicitly exclude non-pair elements; pair surjectivity is not assumed.
 * Each uniqueness condition uses one allImpl over p0(bvar0),p1(bvar0),
 * matching the function predicate throughout the proof. */
Symbol cb_injection(Symbol domain, Symbol codomain, Symbol graph);
Symbol cb_bijection(Symbol domain, Symbol codomain, Symbol graph);
Symbol cb_relation_image(Symbol graph, Symbol set);
Symbol cb_transform(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol set);
Theorem cb_relation_image_monotone(Symbol graph, Symbol first, Symbol second);
/* True=Impl(subset(first,second),subset(graph[first],graph[second])) */
Theorem cb_transform_monotone(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol first, Symbol second);
/* True=Impl(subset(first,second),subset(T(first),T(second))) */
Theorem cb_transform_subset(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol set);
/* True=subset(T(set),a)(X,Y) */
Theorem cb_cut_subset(Symbol a, Symbol b, Symbol forward, Symbol backward);
/* True=subset(the constructed cut,a)(X,Y) */
Theorem cb_transform_compose(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol set,
                             Symbol env, Symbol inverse, Theorem law);
/* T(a,b,f,g,S)*E = T(a*E,b*E,f*E,g*E,S*E), given inverse*E=ctxId. */
/* One- and two-binding environments use shared schemas with independently
 * derived inverse laws. The supplied law is checked even on a schema hit;
 * other invertible environments use the general derivation. */
Theorem cb_cut_lower(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol set);
/* True=Impl(subset(T(S),S),subset(C,S)); S need not be contained in A. */
Theorem cb_cut_prefixed(Symbol a, Symbol b, Symbol forward, Symbol backward);
/* True=subset(T(C),C)(X,Y) */
Theorem cb_fixed_point(Symbol a, Symbol b, Symbol forward, Symbol backward);
/* True=eq(T(C),C)(X,Y). Requires no injection hypotheses or infinity. */
Theorem cb_injection_edge(Symbol a, Symbol b, Symbol graph, Symbol edge);
/* injection(A,B,f) -> in(e,f) -> (eq(e,pair(p0(e),p1(e))) and typed(e,A,B)) */
Theorem cb_injection_unique(Symbol a, Symbol b, Symbol graph, Symbol first, Symbol second, bool injective);
/* injection -> in(first,graph) -> in(second,graph) -> eq(keys) -> eq(values) */
Theorem cb_injection_both_unique(Symbol a, Symbol b, Symbol g, Symbol e, Symbol d);
/* injection -> (in(e,g) && in(d,g)) -> both coordinate implications. */
Theorem cb_injection_total(Symbol a, Symbol b, Symbol graph, Symbol element);
/* injection -> in(element,A) -> exists a corresponding B-element */
Theorem cb_reverse_edge(Symbol a, Symbol b, Symbol graph, Symbol cut, Symbol edge);
/* injection(B,A,g) -> in(e,inverse(g restricted off cut)) ->
 * and(eq(e,pair(p0(e),p1(e))),and(in(pair(p1(e),p0(e)),g),not(in(p0(e),cut)))) */
Symbol cb_glued_graph(Symbol forward, Symbol backward, Symbol cut);
/* A forward branch edge u and a reverse branch edge v cannot collide.
 * H = and(and(injection(a,b,f),injection(b,a,g)),eq(T(cut),cut));
 * F = and(in(u,f),in(p0(u),cut));
 * R = and(in(pair(p1(v),p0(v)),g),not(in(p0(v),cut))).
 * True = Impl(and(H,and(F,and(R,eq(p1(u),p1(v))))),False). */
Theorem cb_mixed_collision(Symbol a, Symbol b, Symbol forward, Symbol backward,
                           Symbol cut, Symbol u, Symbol v);
Theorem cb_glued_edge(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol cut, Symbol edge);
/* Two injections imply every glued edge is a pair, and either a forward
 * edge over cut or a reversed backward edge outside cut. */
Theorem cb_glued_wellformed(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol cut);
Theorem cb_glued_functional(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol cut);
/* Two injections imply the glued graph has typed pair edges and is
 * single-valued, for an arbitrary cut (no fixed-point hypothesis needed). */
Theorem cb_glued_total(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol cut);
/* and(two injections,eq(T(cut),cut)) -> totality of the glued graph. */
Theorem cb_glued_surjective(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol cut);
Theorem cb_glued_injective(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol cut);
Theorem cb_glued_bijection(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol cut);
/* and(two injections,eq(T(cut),cut)) -> bijection(A,B,glued_graph(f,g,cut)). */

typedef struct {
  Symbol hypothesis;       /* injection(A,B,f) && injection(B,A,g) */
  Symbol cut;              /* least prefixed point of the monotone map below */
  Symbol graph;            /* f restricted to cut, plus inverse g off cut */
  Symbol fixed_point;      /* eq(A \ g[B \ f[cut]],cut) */
  Symbol candidate_bijective;
  Symbol conclusion;      /* exists(h. bijection(A,B,h)) */
  Symbol statement;       /* hypothesis -> conclusion */
} CantorBernstein;

/* Construct the standard fixed-point candidate without an infinity axiom.
 * This function returns definitions. cb_theorem proves the full statement,
 * using cb_fixed_point and cb_glued_bijection and introducing this graph
 * as the existential witness. */
CantorBernstein cb_construct(Symbol a, Symbol b, Symbol forward, Symbol backward);
Theorem cb_theorem(Symbol a, Symbol b, Symbol forward, Symbol backward);
/* True=cb_construct(...).statement(X,Y), with the constructed graph as
 * the existential witness. Only the existing axioms are used. */

#endif
