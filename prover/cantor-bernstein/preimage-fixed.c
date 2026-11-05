#include "prover/core/profile.h"
#include "prover/core/recipes.h"
#include "prover/cantor-bernstein/preimage.h"
#include "prover/logic/fol.h"
#include "prover/sets/context.h"

/* Preimages select on the second coordinate and project the first. */
static Symbol lift2(Symbol a) { return ctx_lift(ctx_lift(a)); }
static Symbol and(Symbol a, Symbol b) { return term(boolean.And,a,b); }
static Symbol implies(Symbol a, Symbol b) { return term(boolean.Impl,a,b); }
static Symbol pair(Symbol a, Symbol b) { return term(boolean.Pair,a,b); }
#define CB_FIXED(name) pre_##name
#define CB_FIXED_LABEL "preimage "
#define CB_IMAGE_SOURCE boolean.P1
#define CB_IMAGE_TARGET boolean.P0
#include "prover/cantor-bernstein/fixed-point.inc"

Symbol pre_cut(Symbol a, Symbol b, Symbol forward, Symbol backward) {
  return set_select(a,cut_predicate(a,b,forward,backward));
}
