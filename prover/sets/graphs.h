#ifndef MICROMATH_PROVER_SETS_GRAPHS_H
#define MICROMATH_PROVER_SETS_GRAPHS_H
#include "prover/logic/fol.h"
#include "definitions/functions.h"

/* Set-sized graphs; only the projection laws for pair are used. */
Symbol fun_domain(Symbol graph);
Symbol fun_image(Symbol graph);
Symbol fun_relation(Symbol graph);
Symbol fun_function(Symbol graph);
/* (function(f) && function(g)) && disjoint(domain(f),domain(g))
 * -> function(union(f,g)). */
Theorem fun_disjoint_union_function(Symbol f,Symbol g);
/* Exact projection of a union; second selects image rather than domain. */
Theorem fun_union_projection(Symbol f,Symbol g,bool second);
/* relation(g) && (domain(g) subset a && image(g) subset b)
 * -> g subset cartProd(a,b). No functionality or finiteness is needed. */
Theorem fun_product_bound(Symbol graph,Symbol a,Symbol b);
/* graph subset cartProd(a,b) -> domain(graph) subset a && image(graph) subset b.
 * No relation or function assumption is needed in this direction. */
Theorem fun_product_projection_bounds(Symbol graph,Symbol a,Symbol b);
Theorem fun_projection_intro(Symbol graph, Symbol x, Symbol e, bool second,
                             Theorem member, Theorem equality);
Theorem fun_projection_member(Symbol graph, Symbol e, bool second, Theorem member);
Theorem fun_projection_witness(Symbol graph, Symbol x, bool second, Theorem member, Symbol *w);

Symbol fun_apply(Symbol graph, Symbol x);
/* Conjugation by a relabeling, total even for malformed graph arguments. */
Symbol fun_conjugate(Symbol relabeling,Symbol graph);
Theorem fun_conjugate_function(Symbol relabeling,Symbol graph);
/* True = domain(conjugate(f,g)) = image(f). */
Theorem fun_conjugate_domain(Symbol relabeling,Symbol graph);
/* injective(f) && x in domain(f) -> conjugate(f,g)(f(x))=f(g(x)). */
Theorem fun_conjugate_value(Symbol relabeling,Symbol graph,Symbol x);
/* injective(h) && (injective(p) &&
 *   (domain(p)=domain(h) && image(p)=domain(h)))
 * -> injective(conjugate(h,p)) && image(conjugate(h,p))=image(h). */
Theorem fun_conjugate_permutation(Symbol h,Symbol p);
/* injective(f) && (function(m) &&
 *   (domain(m)=domain(f) && image(m) subset domain(f)))
 * -> conjugate(inverse(f),conjugate(f,m))=m.
 * Equality of domains is essential: conjugation fills the whole carrier. */
Theorem fun_conjugate_round_trip(Symbol f,Symbol m);
/* The reverse round trip, with domain(m)=image(f) and
 * image(m) subset image(f), has result conjugate(f,conjugate(inverse(f),m))=m. */
Theorem fun_conjugate_image_round_trip(Symbol f,Symbol m);
Symbol fun_restrict(Symbol graph, Symbol domain);
Theorem fun_apply_edge(Symbol graph, Symbol x);
/* function(g) && x in domain(g) -> pair(x,apply(g,x)) in g. */
/* function(g) && x in domain(g) -> apply(g,x) in image(g). */
Theorem fun_apply_range(Symbol graph,Symbol x);
/* function(g) && all x in domain(g): apply(g,x) in target
 * -> image(g) subset target. */
Theorem fun_range_subset(Symbol graph,Symbol target);
/* function(g) && (all x in domain(g). apply(g,x) in domain(g)
 *                                     && apply(g,apply(g,x))=x)
 * -> image(g)=domain(g). */
Theorem fun_involution_range(Symbol graph);
/* Fixed-point-free involutions, on the graph's own domain. The condition
 * says f(x) is in the domain, f(f(x))=x, and f(x)!=x, under one quantifier. */
Symbol fun_involution_condition(Symbol graph);
Symbol fun_involution_half(Symbol graph); /* chosen endpoint of each two-cycle */
/* function(g) && condition(g) -> injective(g). */
Theorem fun_involution_injective(Symbol graph);
/* condition(g) && x in domain(g) -> (x in half(g)) = !(g(x) in half(g)). */
Theorem fun_involution_half_flip(Symbol graph,Symbol x);
/* function(g) && condition(g) -> injective(r) && (domain(r)=a && image(r)=b),
 * where a=half(g), b=domain(g) minus a, r=restrict(g,a). */
Theorem fun_involution_halves(Symbol graph);
/* function(g) -> image(g)=image(domain(g), b. apply(g,b)). */
Theorem fun_range_evaluation(Symbol graph);
/* Under the common guard, function(f) and value in image(f) yield
 * index in domain(f) && value=apply(f,index). The index is an existential
 * witness, with no ordering or finiteness assumption. */
Theorem fun_range_witness(Symbol f,Symbol value,Theorem function,Theorem member,Symbol *index);
Theorem fun_apply_value(Symbol graph, Symbol x, Symbol y);
/* function(g) && pair(x,y) in g -> eq(apply(g,x),y). */
Theorem fun_edge_description(Symbol graph, Symbol edge);
/* function(g) && edge in g ->
 *   eq(edge,pair(p0(edge),apply(g,p0(edge)))). */
Theorem fun_restrict_membership(Symbol graph, Symbol domain, Symbol edge);
/* Exact equations, including malformed graphs. */
Theorem fun_restrict_union(Symbol graph,Symbol a,Symbol b);
Theorem fun_restrict_full(Symbol graph); /* restrict(g,domain(g))=g */
/* function(g) && x in domain(g) -> restrict(g,{x})={pair(x,apply(g,x))}. */
Theorem fun_restrict_singleton(Symbol graph,Symbol x);
Theorem fun_subset_function(Symbol subgraph, Symbol graph);
/* subset(g,h) && function(h) -> function(g). */
Theorem fun_restrict_function(Symbol graph, Symbol domain);
/* subset(a,domain(g)) -> domain(restrict(g,a))=a; no functionality premise. */
Theorem fun_restrict_domain_exact(Symbol g,Symbol a);
/* Exact kernel equality, even for nonfunctional graphs:
 * domain(restrict(g,a)) = intersection(domain(g),a). */
Theorem fun_restrict_domain_intersection(Symbol g,Symbol a);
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
/* (function(g) && function(h)) && (domain(g)=domain(h) &&
 * all x in domain(g). apply(g,x)=apply(h,x)) -> g=h. */
Theorem fun_extensionality(Symbol g,Symbol h);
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
/* in(z,image(insert(g,x,y))) = in(z,image(g)) || eq(z,y). */
Theorem fun_insert_range(Symbol g,Symbol x,Symbol y,Symbol z);
/* True = domain(insert(g,x,y))=domain(g) union {x} && image(insert(g,x,y))=image(g) union {y}. */
Theorem fun_insert_projections(Symbol g,Symbol x,Symbol y);
/* Exact inverse(insert(g,x,y)) = insert(inverse(g),y,x). */
Theorem fun_inverse_insert(Symbol g,Symbol x,Symbol y);
/* injective(g) && (!in(x,domain(g)) && !in(y,image(g))) -> injective(insert(g,x,y)). */
Theorem fun_insert_injective(Symbol g,Symbol x,Symbol y);
/* in(z,domain(insert(g,x,y))) = in(z,domain(g)) || eq(z,x). */
Theorem fun_restrict_image(Symbol g, Symbol a, Symbol body);
/* function(g) && (subset(a,domain(g)) && all x in a. eq(apply(g,x),body(x)))
 * -> eq(restrict(g,a),image(a,pair(bvar0,body))). */
Theorem fun_image_function(Symbol domain, Symbol body);
Theorem fun_image_value(Symbol domain, Symbol body, Symbol x);
/* in(x,a) -> eq(apply(image(a,pair(bvar0,body)),x),let(x,body)). */
Symbol fun_inverse(Symbol graph);  /* Image under swapping coordinates. */
Symbol fun_injective(Symbol graph);
/* function(graph) && function(inverse(graph)). Domain and image
 * are the images of its two projections; no pair-surjectivity is assumed. */
/* subset(g,h) -> subset(inverse(g),inverse(h)); no relation premise. */
Theorem fun_inverse_subset(Symbol g,Symbol h);
/* subset(g,h) && injective(h) -> injective(g). */
Theorem fun_subset_injective(Symbol g,Symbol h);
/* injective(g) -> injective(restrict(g,a)). */
Theorem fun_restrict_injective(Symbol g,Symbol a);
Theorem fun_inverse_relation(Symbol graph); /* True=relation(inverse(graph)) */
Theorem fun_injective_criteria(Symbol graph);
/* injectiveFun(graph) = relation(graph) &&
 * (single-valuedness in the first coordinate && in the second coordinate).
 * Both conditions keep the single paired quantifier used by function.
 * Derived using witnesses for the inverse image, not an extra axiom. */
/* Internal equivalent predicate used by graph proofs, established from the
 * public injectiveFun predicate by fun_injective_criteria. */
Symbol fun_injective_conditions(Symbol graph);
/* relation(g) -> inverse(inverse(g)) = g. */
Theorem fun_inverse_involution(Symbol g);
/* injectiveFun(g) -> injectiveFun(inverse(g)). */
Theorem fun_inverse_injective(Symbol g);
/* True = (domain(inverse(g)) = image(g)) && (image(inverse(g)) = domain(g)). */
Theorem fun_inverse_projections(Symbol g);
/* injective(g) && ((x in domain(g) && y in domain(g)) && apply(g,x)=apply(g,y)) -> x=y. */
Theorem fun_injective_values(Symbol g,Symbol x,Symbol y);
/* Paired pointwise cancellation, on the graph's own domain. */
Symbol fun_value_injectivity(Symbol graph);
/* function(g) && fun_value_injectivity(g) -> injective(g). */
Theorem fun_injective_from_values(Symbol graph);
/* injective(g) && x in domain(g) -> apply(inverse(g),apply(g,x))=x. */
Theorem fun_inverse_value(Symbol g,Symbol x);
/* injective(g) && x in image(g) ->
 * inverse(g)(x) in domain(g) && g(inverse(g)(x))=x. */
Theorem fun_inverse_readback(Symbol g,Symbol x);
/* injective(h) && (A subset domain(h) && x in domain(h)) ->
 * (h(x) in image(A,y. h(y))) = (x in A). */
Theorem fun_injective_image_membership(Symbol h,Symbol a,Symbol x);
/* True = injective({pair(a,b)}) && (domain({pair(a,b)})={a} && image({pair(a,b)})={b}). */
Theorem fun_singleton_properties(Symbol a,Symbol b);
/* True = injective(0) && (domain(0)=0 && image(0)=0). */
Theorem fun_empty_properties(void);
/* True = domain(image(a,pair(bvar0,body))) = a. Body is under one binder. */
Theorem fun_image_domain(Symbol a,Symbol body);
/* True = image(image(a,pair(bvar0,bvar0))) = a. */
Theorem fun_identity_range(Symbol a);
/* Named functionGraph interface. The body is under one binder. Laws reuse
 * the image-graph library; bridge recipes and context laws are cached. */
Symbol fun_graph(DefinitionState *,Symbol domain,Symbol body);
Theorem fun_graph_function(DefinitionState *,Symbol domain,Symbol body);
Theorem fun_graph_domain(DefinitionState *,Symbol domain,Symbol body);
/* in(x,domain) -> apply(functionGraph(domain,body),x) = let(x,body). */
Theorem fun_graph_value(DefinitionState *,Symbol domain,Symbol body,Symbol x);
/* Pointwise body equality on the domain implies equality of the graphs. */
Theorem fun_graph_congruence(DefinitionState *,Symbol domain,Symbol first,Symbol second);
/* Exact membership equation with an existential index and its graph edge. */
Theorem fun_graph_membership(DefinitionState *,Symbol domain,Symbol body,Symbol edge);
/* Guarded member -> in(index,domain) && edge=pair(index,evaluated body). */
Theorem fun_graph_witness(DefinitionState *,Symbol domain,Symbol body,Symbol edge,Theorem member,Symbol *index);
Theorem fun_graph_identity_range(DefinitionState *,Symbol domain);
Theorem fun_graph_range(DefinitionState *,Symbol domain,Symbol body);
/* all x in domain: body(x) in target -> image(functionGraph(domain,body)) subset target. */
Theorem fun_graph_range_subset(DefinitionState *,Symbol domain,Symbol body,Symbol target);
/* all paired x,y in domain: body(x)=body(y) -> x=y. */
Symbol fun_graph_injectivity_predicate(Symbol domain,Symbol body);
Theorem fun_graph_injective(DefinitionState *,Symbol domain,Symbol body);
/* A paired relation between two images of a set is a bijection exactly
 * when its two value maps have the same equality classes on that set.
 * The theorem constructs injection, domain and image under that premise. */
Symbol fun_image_pair_equivalence(Symbol a,Symbol f,Symbol g);
Theorem fun_image_pair_bijection(Symbol a,Symbol f,Symbol g);
/* Injectivity on A and B, plus disjoint images, gives injectivity on A union B. */
Theorem fun_graph_injectivity_union(Symbol a,Symbol b,Symbol body);
/* functionGraph({a},body) = {pair(a,let(a,body))}. */
Theorem fun_graph_singleton(DefinitionState *,Symbol a,Symbol body);
/* eq(upair(a,b),upair(u,v)) && apply(f,a)!=apply(f,b)
 * -> apply(f,u)!=apply(f,v). No functionality premise is needed. */
Theorem fun_upair_distinct(Symbol f,Symbol a,Symbol b,Symbol u,Symbol v);
#endif
