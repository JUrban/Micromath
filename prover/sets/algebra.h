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
Theorem set_disjoint_member(Symbol a,Symbol b,Symbol x,Theorem disjoint,Theorem member);
/* disjoint(A,B union {x}) -> disjoint(A,B) && not(x in A). */
Theorem set_disjoint_insert_parts(Symbol a,Symbol b,Symbol x);
/* Membership includes pair shape: opaque pair need not be surjective. */
Theorem set_product_membership(Symbol z,Symbol a,Symbol b);
Theorem set_product_empty(Symbol b);
/* (A union {x}) times B = (A times B) union ({x} times B). */
Theorem set_product_insert(Symbol a,Symbol b,Symbol x);
/* x not in A -> disjoint(A times B, {x} times B). */
Theorem set_product_row_disjoint(Symbol a,Symbol b,Symbol x);
/* in(x,A) -> A union {x} = A. */
Theorem set_insert_absorb(Symbol a,Symbol x);
Theorem set_image_empty(Symbol body);
/* image(A union {x},F) = image(A,F) union {let(x,F)}. */
Theorem set_image_insert(Symbol a,Symbol body,Symbol x);
Theorem set_product_empty_right(Symbol a);
/* witness in the other factor -> image(product,projection) = factor. */
Theorem set_product_projection(Symbol a,Symbol b,Symbol witness,bool second);
Theorem set_image_union(Symbol a,Symbol b,Symbol body);
/* image({a} times B,F) = image(B, b. F(pair(a,b))). */
Theorem set_product_row_image(Symbol a,Symbol b,Symbol body);
/* image(image(A,F),G) = image(A, b. let(F(b), rebased G)). */
Theorem set_image_composition(Symbol a,Symbol first,Symbol second);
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
/* subset(a,b) -> eq(union(a,b),b), respectively eq(intersection(a,b),a). */
Theorem set_lattice_selected(bool join,Symbol a,Symbol b);
/* subset(a,b) = eq(intersection(a,b),a). */
Theorem set_subset_intersection(Symbol a,Symbol b);
/* subset(a,b) = eq(union(a,b),b). */
Theorem set_subset_union(Symbol a,Symbol b);
Theorem set_upair_commutative(Symbol a,Symbol b);
Theorem set_empty_subset(Symbol a); /* True=subset(False,a). */
Symbol set_nonempty_witness(Symbol a);
/* not(eq(a,False)) -> in(set_nonempty_witness(a),a). No regularity needed. */
Theorem set_nonempty_member(Symbol a);
/* guard -> in(element,a) gives guard -> not(eq(a,False)). */
Theorem set_member_nonempty(Symbol a,Symbol element,Theorem member);
/* guard -> in(z,a), guard -> not(in(z,b)) give guard -> not(subset(a,b)). */
Theorem set_subset_refute(Symbol a,Symbol b,Symbol z,Theorem member,Theorem absent);
Theorem set_disjoint_symmetric(Symbol a,Symbol b); /* disjoint(a,b)=disjoint(b,a) */
#endif
