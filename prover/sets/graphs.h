#ifndef MICROMATH_PROVER_SETS_GRAPHS_H
#define MICROMATH_PROVER_SETS_GRAPHS_H
#include "prover/logic/fol.h"

/* Set-sized graphs; only the projection laws for pair are used. */
Symbol fun_domain(Symbol graph);
Symbol fun_image(Symbol graph);
Symbol fun_relation(Symbol graph);
Symbol fun_function(Symbol graph);
Theorem fun_projection_intro(Symbol graph, Symbol x, Symbol e, bool second,
                             Theorem member, Theorem equality);
Theorem fun_projection_member(Symbol graph, Symbol e, bool second, Theorem member);
Theorem fun_projection_witness(Symbol graph, Symbol x, bool second, Theorem member, Symbol *w);

Symbol fun_apply(Symbol graph, Symbol x);
Symbol fun_restrict(Symbol graph, Symbol domain);
Theorem fun_apply_edge(Symbol graph, Symbol x);
/* function(g) && x in domain(g) -> pair(x,apply(g,x)) in g. */
Theorem fun_apply_value(Symbol graph, Symbol x, Symbol y);
/* function(g) && pair(x,y) in g -> eq(apply(g,x),y). */
Theorem fun_edge_description(Symbol graph, Symbol edge);
/* function(g) && edge in g ->
 *   eq(edge,pair(p0(edge),apply(g,p0(edge)))). */
Theorem fun_restrict_membership(Symbol graph, Symbol domain, Symbol edge);
Theorem fun_subset_function(Symbol subgraph, Symbol graph);
/* subset(g,h) && function(h) -> function(g). */
Theorem fun_restrict_function(Symbol graph, Symbol domain);
/* function(g) -> function(restrict(g,a)). */
Theorem fun_restrict_value(Symbol graph, Symbol domain, Symbol x);
/* function(g) && (x in domain(g) && x in a) ->
 * eq(apply(restrict(g,a),x),apply(g,x)). */
/* Exact membership equation, valid for any graph g (even nonfunctions).
 * in(x,domain(restrict(g,a))) = in(x,domain(g)) && in(x,a). */
Theorem fun_restrict_domain_membership(Symbol graph, Symbol domain, Symbol x);
Theorem fun_restrict_domain(Symbol graph, Symbol domain, Symbol x);
/* function(g) -> eq(in(x,domain(restrict(g,a))),and(in(x,domain(g)),in(x,a))). */
Theorem fun_restrict_equal(Symbol graph, Symbol other, Symbol domain);
/* (function(g) && function(h)) &&
 * ((subset(a,domain(g)) && subset(a,domain(h))) &&
 *  all x in a. eq(apply(g,x),apply(h,x))) -> eq(restrict(g,a),restrict(h,a)). */
Theorem fun_restrict_nested(Symbol graph, Symbol inner, Symbol outer);
/* subset(a,b) -> eq(restrict(restrict(g,b),a),restrict(g,a)). */
Theorem fun_subset_domain(Symbol g, Symbol h);
Theorem fun_subset_value(Symbol g, Symbol h, Symbol x);
/* function(h) && (subset(g,h) && in(x,domain(g))) -> eq(apply(g,x),apply(h,x)). */
Theorem fun_restrict_subgraph(Symbol g, Symbol h, Symbol a);
/* function(h) && (subset(g,h) && subset(a,domain(g))) -> eq(restrict(g,a),restrict(h,a)). */
Symbol fun_insert(Symbol g, Symbol x, Symbol y);
Theorem fun_insert_membership(Symbol g, Symbol x, Symbol y, Symbol edge);
Theorem fun_insert_subset(Symbol g, Symbol x, Symbol y);
Theorem fun_insert_function(Symbol g, Symbol x, Symbol y);
/* function(g) && (in(x,domain(g)) -> eq(apply(g,x),y)) -> function(insert(g,x,y)). */
Theorem fun_insert_domain(Symbol g, Symbol x, Symbol y, Symbol z);
/* in(z,domain(insert(g,x,y))) = in(z,domain(g)) || eq(z,x). */
Theorem fun_restrict_image(Symbol g, Symbol a, Symbol body);
/* function(g) && (subset(a,domain(g)) && all x in a. eq(apply(g,x),body(x)))
 * -> eq(restrict(g,a),image(a,pair(bvar0,body))). */
Theorem fun_image_function(Symbol domain, Symbol body);
Theorem fun_image_value(Symbol domain, Symbol body, Symbol x);
/* in(x,a) -> eq(apply(image(a,pair(bvar0,body)),x),let(x,body)). */
#endif
