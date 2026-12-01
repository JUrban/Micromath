#ifndef MICROMATH_PROVER_SETS_ALGEBRA_H
#define MICROMATH_PROVER_SETS_ALGEBRA_H
#include "prover/logic/fol.h"
/* Exact set equations; union_insert reassociates A union (B union {x}). */
/* subset(a,b) -> subset(union(a,c),union(b,c)). */
Theorem set_union_monotone(Symbol a,Symbol b,Symbol c);
Theorem set_union_empty(Symbol a);
Theorem set_union_empty_right(Symbol a);
Theorem set_union_insert(Symbol a,Symbol b,Symbol x);
Theorem set_insert_membership(Symbol z,Symbol a,Symbol x);
/* disjoint(A,B) = all x in A. not(x in B). */
Theorem set_disjoint_definition(Symbol a,Symbol b);
Theorem set_disjoint_symmetric(Symbol a,Symbol b); /* disjoint(a,b)=disjoint(b,a) */
/* disjoint(a,b) -> disjoint(intersection(a,c),intersection(b,c)). */
Theorem set_disjoint_intersections(Symbol a,Symbol b,Symbol c);
Theorem set_disjoint_member(Symbol a,Symbol b,Symbol x,Theorem disjoint,Theorem member);
/* disjoint(A,B union {x}) -> disjoint(A,B) && not(x in A). */
Theorem set_disjoint_insert_parts(Symbol a,Symbol b,Symbol x);
/* Membership includes pair shape: opaque pair need not be surjective. */
Theorem set_product_membership(Symbol z,Symbol a,Symbol b);
/* in(z, iunion(a, b. cartProd({b},body))) = pairShape(z) &&
 * (p0(z) in a && p1(z) in let(p0(z),body)). */
Theorem set_fiber_membership(Symbol z,Symbol a,Symbol body);
Theorem set_product_empty(Symbol b);
/* powerset(0) = {0}; powerset(A union {x}) = powerset(A) union
 * image(powerset(A), b. b union {x}). No freshness condition on x. */
Theorem set_powerset_empty(void);
Theorem set_powerset_insert(Symbol a,Symbol x);
/* (A union {x}) times B = (A times B) union ({x} times B). */
Theorem set_product_insert(Symbol a,Symbol b,Symbol x);
/* x not in A -> disjoint(A times B, {x} times B). */
Theorem set_product_row_disjoint(Symbol a,Symbol b,Symbol x);
/* in(x,A) -> A union {x} = A. */
Theorem set_insert_absorb(Symbol a,Symbol x);
Theorem set_iunion_singleton(Symbol a,Symbol body); /* iunion({a},body) = let(a,body) */
/* iunion(A union {x},F) = iunion(A,F) union let(x,F). */
Theorem set_iunion_insert(Symbol a,Symbol body,Symbol x);
/* allImpl(b in A, F(b)=G(b)) -> iunion(A,F)=iunion(A,G). */
Theorem set_iunion_congruence(Symbol a,Symbol first,Symbol second);
Theorem set_iunion_empty(Symbol body); /* iunion(0,body) = 0 */
Theorem set_image_empty(Symbol body);
/* image(A union {x},F) = image(A,F) union {let(x,F)}. */
Theorem set_image_insert(Symbol a,Symbol body,Symbol x);
/* select(A union {x},P) = ite(let(x,P),select(A,P) union {x},select(A,P)). */
Theorem set_select_insert(Symbol a,Symbol predicate,Symbol x);
Theorem set_select_empty(Symbol predicate);
/* all x in A. P(x)=Q(x) -> select(A,P)=select(A,Q).
 * P/Q need agree only on A, and need not be rounded. */
Theorem set_select_congruence(Symbol a,Symbol first,Symbol second);
/* A subset B -> select(B,P) intersect A = select(A,P). */
Theorem set_select_restrict(Symbol a,Symbol b,Symbol predicate);
Theorem set_product_empty_right(Symbol a);
/* witness in the other factor -> image(product,projection) = factor. */
Theorem set_product_projection(Symbol a,Symbol b,Symbol witness,bool second);
Theorem set_image_union(Symbol a,Symbol b,Symbol body);
/* image({a} times B,F) = image(B, b. F(pair(a,b))). */
Theorem set_product_row_image(Symbol a,Symbol b,Symbol body);
/* image(image(A,F),G) = image(A, b. let(F(b), rebased G)). */
Theorem set_image_composition(Symbol a,Symbol first,Symbol second);
/* exists x in image(A,F). P(x) = exists i in A. P(F(i)).
 * F and P are arbitrary context bodies; neither must be rounded. */
Theorem set_exists_image(Symbol a,Symbol body,Symbol predicate);
/* all x in image(A,F). P(x) = all i in A. P(F(i)). */
Theorem set_all_image(Symbol a,Symbol body,Symbol predicate);
Theorem set_bigunion_empty(void);
/* bigunion(image(A,F)) = iunion(A,F). */
Theorem set_bigunion_image(Symbol a,Symbol body);
/* Set lattice laws; join=true selects union, false selects intersection.
 */
Theorem set_intersection_membership(Symbol element,Symbol a,Symbol b);
Theorem set_lattice_commutative(bool join,Symbol a,Symbol b);
Theorem set_lattice_associative(bool join,Symbol a,Symbol b,Symbol c);
Theorem set_lattice_idempotent(bool join,Symbol a);
Theorem set_lattice_absorption(bool join,Symbol a,Symbol b);
/* op(other(a,b),c) = other(op(a,c),op(b,c)); join chooses op. */
Theorem set_lattice_distributive(bool join,Symbol a,Symbol b,Symbol c);
/* subset(a,b) -> eq(union(a,b),b), respectively eq(intersection(a,b),a). */
Theorem set_lattice_selected(bool join,Symbol a,Symbol b);
/* subset(a,b) = eq(intersection(a,b),a). */
Theorem set_subset_intersection(Symbol a,Symbol b);
/* subset(a,b) = eq(union(a,b),b). */
Theorem set_subset_union(Symbol a,Symbol b);
/* union({a},{b}) = upair(a,b). */
Theorem set_union_singletons(Symbol a,Symbol b);
/* in(a,c) && in(b,c) -> subset(upair(a,b),c). */
Theorem set_upair_subset(Symbol a,Symbol b,Symbol c);
Theorem set_upair_commutative(Symbol a,Symbol b);
Theorem set_empty_subset(Symbol a); /* True=subset(False,a). */
Symbol set_nonempty_witness(Symbol a);
/* not(eq(a,False)) -> in(set_nonempty_witness(a),a). No regularity needed. */
Theorem set_nonempty_member(Symbol a);
/* guard -> in(element,a) gives guard -> not(eq(a,False)). */
Theorem set_member_nonempty(Symbol a,Symbol element,Theorem member);
/* guard -> in(z,a), guard -> not(in(z,b)) give guard -> not(subset(a,b)). */
Theorem set_subset_refute(Symbol a,Symbol b,Symbol z,Theorem member,Theorem absent);
/* True=disjoint(a,b\a); union(a,b\a)=union(a,b). */
Theorem set_disjoint_difference(Symbol a,Symbol b);
Theorem set_union_difference(Symbol a,Symbol b);
/* disjoint(a,b) -> (a union b) minus a = b. */
Theorem set_disjoint_union_difference(Symbol a,Symbol b);
Theorem set_union_subset(Symbol a,Symbol b,Symbol c); /* subset(a,c) && subset(b,c) -> subset(union(a,b),c) */
/* True=subset(a,union(a,b)), or subset(b,union(a,b)) when right. */
Theorem set_union_inclusion(Symbol a,Symbol b,bool right);
/* disjoint(a,b) && subset(c,b) -> disjoint(a,c). */
Theorem set_disjoint_subset(Symbol a,Symbol b,Symbol c);
Theorem set_bigunion_membership(Symbol element,Symbol family);
Theorem set_bigunion_monotone(Symbol a,Symbol b);
/* bigunion(A union {x}) = bigunion(A) union x. */
Theorem set_bigunion_insert(Symbol a,Symbol x);
/* bigunion(A union B) = bigunion(A) union bigunion(B). */
Theorem set_bigunion_union(Symbol a,Symbol b);
/* A minus (B intersect A) = A minus B. */
Theorem set_difference_intersection(Symbol a,Symbol b);
Theorem set_difference_subset(Symbol a,Symbol b); /* True = subset(a minus b,a). */
Theorem set_difference_self(Symbol a); /* a minus a = False. */
/* A minus (B union C) = (A minus B) minus C. */
Theorem set_difference_union(Symbol a,Symbol b,Symbol c);
/* x,y in upair(a,b) and x!=y imply upair(a,b) subset upair(x,y). */
Theorem set_upair_exhaust(Symbol a,Symbol b,Symbol x,Symbol y);
/* image({a},body) = {let(a,body)}. */
Theorem set_image_singleton(Symbol a,Symbol body);
/* image(upair(a,b),body) = upair(let(a,body),let(b,body)). */
Theorem set_image_upair(Symbol a,Symbol b,Symbol body);
/* disjoint(a,c) && disjoint(b,c) -> disjoint(union(a,b),c). */
Theorem set_disjoint_union(Symbol a,Symbol b,Symbol c);
/* subset(a,{p}) && in(p,a) -> eq(a,{p}). */
Theorem set_singleton_upper_equal(Symbol a,Symbol p);
/* subset(intersection(a,b),{p}) && not(in(p,b)) -> disjoint(a,b). */
Theorem set_disjoint_point(Symbol a,Symbol b,Symbol p);
/* allImpl(b in A,P) && allImpl(b in B,P) -> allImpl(b in union(A,B),P). */
Theorem set_all_union(Symbol a,Symbol b,Symbol predicate);
/* Exact converse as well: all on a union = conjunction of both restrictions. */
Theorem set_all_union_equation(Symbol a,Symbol b,Symbol predicate);
/* roundBool(let(a,P)) -> allImpl(b in singleton(a),P). */
Theorem set_all_singleton(Symbol a,Symbol predicate);
/* all x in {a}. P(x) = roundBool(let(a,P)). */
Theorem set_all_singleton_equation(Symbol a,Symbol predicate);
/* allImpl(b in empty,P) = True. */
Theorem set_all_empty(Symbol predicate);
/* allImpl(b in union(A,{x}),P) =
 * and(allImpl(b in A,P),roundBool(let(x,P))). No typing premises. */
Theorem set_all_insert(Symbol a,Symbol x,Symbol predicate);
/* subset(A union {x},B) = subset(A,B) && in(x,B). */
Theorem set_insert_subset(Symbol a,Symbol x,Symbol b);
/* in(p,A) -> subset(singleton(p),A). */
Theorem set_singleton_subset_member(Symbol p,Symbol a);
/* subset(a,c) && subset(b,d) -> subset(intersection(a,b),intersection(c,d)). */
Theorem set_intersection_monotone(Symbol a,Symbol b,Symbol c,Symbol d);
/* Bounds on intersection(a,c) and intersection(b,c) bound intersection(union(a,b),c). */
Theorem set_intersection_union_bound(Symbol a,Symbol b,Symbol c,Symbol target);
/* disjoint(a,b) -> subset(intersection(a,b),target). */
Theorem set_disjoint_intersection_subset(Symbol a,Symbol b,Symbol target);
/* ((a intersect c) subset s && (b intersect c) subset t) && disjoint(s,t)
 * -> disjoint(a intersect b,c). */
Theorem set_intersection_bounds_disjoint(Symbol a,Symbol b,Symbol c,Symbol s,Symbol t);
/* subset(intersection(a,b),c) && disjoint(a,c) -> disjoint(a,b). */
Theorem set_intersection_bound_disjoint(Symbol a,Symbol b,Symbol c);
/* subset(a intersect b,c) && disjoint(a intersect b,c) -> disjoint(a,b). */
Theorem set_separated_intersection_disjoint(Symbol a,Symbol b,Symbol c);
/* (subset(a,c) && subset(b,d)) && (subset(c intersect d,q) && disjoint(a,q))
 * -> disjoint(a,b). */
Theorem set_restricted_intersection_disjoint(Symbol a,Symbol b,Symbol c,Symbol d,Symbol q);
/* disjoint(a,b) && (in(p,a) && in(q,b)) -> not(eq(p,q)). */
Theorem set_disjoint_members_distinct(Symbol a,Symbol b,Symbol p,Symbol q);
#endif
