#ifndef MICROMATH_PROVER_CANTOR_BERNSTEIN_PREIMAGE_H
#define MICROMATH_PROVER_CANTOR_BERNSTEIN_PREIMAGE_H
#include "prover/cantor-bernstein/functions.h"
/* In this module "forward" and "backward" are original graphs, traversed
 * backwards by preimage, not materialized inverse graphs. */
Symbol pre_relation_image(Symbol graph, Symbol set);
Symbol pre_transform(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol set);
Theorem pre_relation_image_monotone(Symbol graph, Symbol first, Symbol second);
/* True=Impl(subset(first,second),subset(preimage(graph,first),preimage(graph,second))) */
Theorem pre_transform_monotone(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol first, Symbol second);
/* True=Impl(subset(first,second),subset(T(first),T(second))) */
Theorem pre_transform_subset(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol set);
/* True=subset(T(set),a)(X,Y) */
Theorem pre_cut_subset(Symbol a, Symbol b, Symbol forward, Symbol backward);
/* True=subset(the constructed cut,a)(X,Y) */
Theorem pre_transform_compose(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol set,
                             Symbol env, Symbol inverse, Theorem law);
/* T(a,b,f,g,S)*E = T(a*E,b*E,f*E,g*E,S*E), given inverse*E=ctxId. */
/* One- and two-binding environments use shared schemas with independently
 * derived inverse laws. The supplied law is checked even on a schema hit;
 * other invertible environments use the general derivation. */
Theorem pre_cut_lower(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol set);
/* True=Impl(subset(T(S),S),subset(C,S)); S need not be contained in A. */
Theorem pre_cut_prefixed(Symbol a, Symbol b, Symbol forward, Symbol backward);
/* True=subset(T(C),C)(X,Y) */
Theorem pre_fixed_point(Symbol a, Symbol b, Symbol forward, Symbol backward);
/* True=eq(T(C),C)(X,Y). Requires no injection hypotheses or infinity. */

Symbol pre_cut(Symbol a, Symbol b, Symbol forward, Symbol backward);
/* Same public conclusion as cb_function_theorem, with a direct preimage
 * construction. No infinity or additional axioms. */
Theorem cb_function_preimage(Symbol f, Symbol g);
#endif
