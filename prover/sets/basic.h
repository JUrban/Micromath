#ifndef MICROMATH_PROVER_SETS_BASIC_H
#define MICROMATH_PROVER_SETS_BASIC_H

#include "prover/logic/quant.h"
#include "prover/logic/eq.h"

Symbol set_in(Symbol element, Symbol set);
Symbol set_upair(Symbol a, Symbol b);
Symbol set_iunion(Symbol index_set, Symbol body);
Symbol set_powerset(Symbol set);
Symbol set_subset(Symbol a, Symbol b);
Symbol set_disjoint(Symbol a, Symbol b);
Symbol set_singleton(Symbol a);
Symbol set_select(Symbol set, Symbol predicate);
Symbol set_bigunion(Symbol set);
Symbol set_is_transitive(Symbol set);
Symbol set_image(Symbol set, Symbol body);
Symbol set_union2(Symbol a, Symbol b);
Symbol set_intersect2(Symbol a, Symbol b);
Symbol set_difference(Symbol a, Symbol b); /* select(a,not(in(bvar0,lift(b)))) */

/* All results use scratch. Body/predicate arguments of indexed union,
 * image, and select already live under the new binder. */
Theorem set_in_proposition(Symbol element, Symbol set);
/* in(element,set) = round(in(element,set)) */
Theorem set_upair_membership(Symbol element, Symbol a, Symbol b);
/* in(element,upair(a,b)) = or(eq(element,a),eq(element,b)) */
Theorem set_iunion_membership(Symbol element, Symbol index_set, Symbol body);
/* in(element,iunion(index_set,body)) =
 * existsAnd(in(bvar0,lift(index_set)),in(lift(element),body)) */
Theorem set_extensionality(Symbol a, Symbol b);
/* and(subset(a,b),subset(b,a)) = eq(a,b) */
Theorem set_powerset_membership(Symbol a, Symbol b);
/* subset(a,b) = in(a,powerset(b)) */
Theorem set_empty(Symbol element); /* in(element,False) = False */
Theorem set_truth(void);           /* True = upair(False,False) */
Theorem set_regularity(Symbol a);
/* True = Impl(not(eq(a,False)),
 *   existsAnd(in(bvar0,lift(a)),disjoint(bvar0,lift(a)))) */
Theorem set_transitive_cover(Symbol a);
/* True = existsAnd(subset(lift(a),bvar0),isTransitiveSet(bvar0)). */

/* Expand a defined set operation, keeping its constituent named operations
 * intact. Supports Subset, Disjoint, Singleton, Select, Bigunion, Image,
 * Union2, Intersect2, and IsTransitiveSet. Unary operations ignore the second argument. */
Theorem set_definition(Symbol operation, Symbol first, Symbol second);
Theorem set_singleton_contains(Symbol a); /* in(a,singleton(a)) = True */
Theorem set_singleton_membership(Symbol element, Symbol a);
/* in(element,singleton(a)) = eq(element,a) */
Theorem set_image_membership(Symbol element, Symbol index_set, Symbol body);
/* in(element,image(index_set,body)) =
 * existsAnd(in(bvar0,lift(index_set)),eq(lift(element),body)) */
Theorem set_select_membership(Symbol element, Symbol set, Symbol predicate);
/* in(element,select(set,predicate)) =
 * and(in(element,set),round(let(element,predicate))) */

Symbol set_subset_witness(Symbol a, Symbol b);
/* Choice of a counterexample to the defining membership implication. */
/* These subset equations/eliminations use derived recipes when enabled. */
Theorem set_subset_counterexample(Symbol a, Symbol b);
/* subset(a,b) = implies(in(w,a),in(w,b)), w=set_subset_witness(a,b). */
Theorem set_subset_eliminate(Symbol element, Symbol a, Symbol b);
/* True=Impl(subset(a,b),Impl(in(element,a),in(element,b))) */
Theorem set_subset_intro(Symbol a, Symbol b, Theorem at_witness);
/* Given True=Impl(guard,Impl(in(w,a),in(w,b))) at precisely the counterexample
 * witness above, return True=Impl(guard,subset(a,b)). Guard is preserved. */
Theorem set_subset_reflexive(Symbol a); /* True=subset(a,a)(X,Y) */
Theorem set_subset_transitive(Symbol a, Symbol b, Symbol c);
/* True=Impl(and(subset(a,b),subset(b,c)),subset(a,c)) */
Theorem set_select_subset(Symbol a, Symbol predicate);
/* True=subset(select(a,predicate),a)(X,Y) */
Theorem set_difference_membership(Symbol element, Symbol a, Symbol b);
/* in(element,difference(a,b)) = and(in(element,a),not(in(element,b))) */
Theorem set_difference_antitone(Symbol a, Symbol b, Symbol bound);
/* True=Impl(subset(a,b),subset(difference(bound,b),difference(bound,a))) */
Theorem set_image_monotone(Symbol a, Symbol b, Symbol body);
/* True=Impl(subset(a,b),subset(image(a,body),image(b,body))) */
Theorem set_union2_membership(Symbol element, Symbol a, Symbol b);
/* in(element,union2(a,b)) = or(in(element,a),in(element,b)) */
Theorem set_select_predicate_monotone(Symbol set, Symbol first, Symbol second, Theorem at_witness);
/* For w=set_subset_witness(select(set,first),select(set,second)), given
 * True=Impl(guard,Impl(round(let(w,first)),round(let(w,second)))), return
 * True=Impl(guard,subset(select(set,first),select(set,second))). */

#endif
