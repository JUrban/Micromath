#ifndef PROVING_SET_CONTEXT_H
#define PROVING_SET_CONTEXT_H

#include "proving-set.h"

/* A callback must prove in(element,a)=in(element,b). It is called once at
 * the counterexample to the universally quantified pair of membership
 * implications. Both endpoints are checked before extensionality is used.
 * No hypotheses are introduced. */
typedef Theorem (*SetMembershipProof)(Symbol element, void *data);
Theorem set_equal_membership(Symbol a, Symbol b, SetMembershipProof prove, void *data);

/* Unrestricted binder propagation, derived from membership, extensionality,
 * and Choice's context propagation. No inverse or extra axiom is needed.
 * iunion(I,F) ** E = iunion(I ** E, F ** pair(bvar0,ctxLift(E))). */
Theorem set_iunion_context(Symbol index, Symbol body, Symbol env);

/* The following older composition helpers check inverse * env = ctxId. These are derived
 * substitution laws, not extra pointwise axioms for the set constructors.
 * Image/selection transport through one or two bindings shares derived
 * schemas. Supplied inverse laws are checked even on hits; other invertible
 * environments and full recipe tables use the general derivation. */
Theorem set_subset_compose(Symbol a, Symbol b, Symbol env, Symbol inverse, Theorem law);
Theorem set_select_compose(Symbol a, Symbol predicate, Symbol env, Symbol inverse, Theorem law);
Theorem set_image_compose(Symbol a, Symbol body, Symbol env, Symbol inverse, Theorem law);
Theorem set_difference_compose(Symbol a, Symbol b, Symbol env, Symbol inverse, Theorem law);
/* difference(a,b)*E = difference(a*E,b*E) */
/* subset(a,b)*E = subset(a*E,b*E)
 * select(a,P)*E = select(a*E,rebase(P,E))
 * image(a,F)*E = image(a*E,rebase(F,E)) */

#endif
