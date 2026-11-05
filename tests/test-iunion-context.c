#include <stdio.h>
#include <string.h>
#include "prover/core/setup.h"
#include "prover/sets/context.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"

static unsigned checks;
static void check(Symbol index, Symbol body, Symbol env) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = set_iunion_context(index, body, env);
  ThmBody expected = {ctx_comp(set_iunion(index, body), env),
                     set_iunion(ctx_comp(index, env), quant_rebase(body, env)), X, Y};
  theory_require(!memcmp(get_thm(result), &expected, sizeof(expected)), "indexed union propagation endpoints");
  ++checks;
  theory_scratch_reset(mark);
}

int main(void) {
  theory_require(init(), "kernel initialization");
  axioms_init();
  Symbol index = theory_opaque("I"), body = theory_opaque("F"), env = theory_opaque("E");
  FILE *snapshot = tmpfile(), *trace = tmpfile();
  theory_require(snapshot && trace && dump_theorems(snapshot), "indexed union snapshot");
  theory_require(record_proof_begin_raw(trace), "indexed union recording");
  for (unsigned shared = 0; shared < 2; ++shared) {
    if (shared) proof_recipes_begin_standard(256, true);
    check(index, body, env);                  /* No assumption about E. */
    check(X, Y, boolean.False);               /* A noninvertible map. */
    check(index, context.Bvar0, context.Id);
    check(index, ctx_lift(body), context.Tail);
    check(set_upair(X,Y), ite(context.Bvar0,body,ctx_lift(index)), ctx_extend(env));
    if (shared) proof_recipes_end();
  }
  theory_require(theory_scratch_mark() == 0, "indexed union scratch released");
  Theorem result = set_iunion_context(index, body, env);
  ThmBody final = *get_thm(result);
  theory_require(record_proof_end(), "finish indexed union recording");
  rewind(snapshot);
  rewind(trace);
  ThmBody replayed;
  theory_require(load_theorems(snapshot) && proof_stream_replay(trace, &replayed) &&
                 !memcmp(&final, &replayed, sizeof(final)), "independent indexed union proof replay");
  fclose(snapshot);
  fclose(trace);
  printf("Passed %u indexed-union context checks, with independent replay and no additional axioms.\n", checks);
  return 0;
}
