#include <stdio.h>
#include "prover/core/setup.h"
#include "prover/logic/guarded.h"
#include "prover/logic/binder.h"

/* A fresh opaque binder needs only its propagation schema. Choice's
 * propagation is part of the foundation; extensionality is derived. */
static unsigned checks;

static BinderPropagation assume_propagation(Symbol op) {
  Symbol body = quant_rebase(X, Y);
  Theorem law = theory_scratch_reserve(1);
  theory_require(_set_thm(ctx_comp(unary(op, X), Y), op, body, body, law),
                 "explicit test propagation assumption");
  return (BinderPropagation){op, law};
}

static void instance(Theorem schema, Symbol f, Symbol p, Symbol q) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = proof_instantiate(schema, p, q);
  ThmBody h = *get_thm(result);
  theory_require(h.out == boolean.True && h.f == boolean.Impl &&
    h.x == quant_all(eq_value(p, q)) && h.y == eq_value(unary(f, p), unary(f, q)),
    "instantiated binder extensionality");
  ++checks;
  theory_scratch_reset(mark);
}

int main(void) {
  theory_require(init(), "kernel initialization");
  axioms_init();
  ScratchMark mark = theory_scratch_mark();
  Symbol f = theory_opaque("f");
  /* Only diagonal calls f(P,P) occur, so no extra unary axiom is needed. */
  BinderPropagation binder = assume_propagation(f);
  Theorem result = binder_extensionality(binder, X, Y);
  Symbol p = theory_opaque("P"), q = theory_opaque("Q");
  instance(result, f, p, q);
  instance(result, f, context.Bvar0, ctx_lift(p));
  instance(result, f, quant_rebase(p, q), ite(context.Bvar0, p, q));
  theory_scratch_reset(mark);
  theory_require(theory_scratch_mark() == 0, "binder experiment released scratch");
  puts("Proved true = all(eq(X,Y)) => eq(f(X),f(Y)) for opaque f, using diagonal calls f(P,P).");
  printf("Passed %u binder proof checks with one additional propagation schema for opaque f.\n", checks);
  return 0;
}
