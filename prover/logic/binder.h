#ifndef MICROMATH_PROVER_LOGIC_BINDER_H
#define MICROMATH_PROVER_LOGIC_BINDER_H
#include "prover/logic/quant.h"

/* A checked schema f(X,X) ** Y = f(rebase(X,Y),rebase(X,Y)).
 * Only diagonal calls are used; no unary or ite law is required for f. */
typedef struct { Symbol op; Theorem propagation; } BinderPropagation;
/* True = Impl(all(eq(P,Q)),eq(f(P,P),f(Q,Q))). Uses Choice's context
 * law to transport All, and the supplied schema to transport f.
 * Does not assume pair eta or any extensionality axiom. Scratch lifetime. */
Theorem binder_extensionality(BinderPropagation f, Symbol p, Symbol q);
#endif
