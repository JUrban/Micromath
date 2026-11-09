#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/core/setup.h"
#include "prover/logic/fol.h"
#include "tptp/extra-model.h"
#include "tptp/model-substitution.h"
#include "tptp/split-guards.h"
#include <stdio.h>
#include <string.h>

static unsigned checks;
static void same(Theorem t, ThmBody h) {
  theory_require(!memcmp(get_thm(t), &h, sizeof(h)),
                 "model substitution statement");
  ++checks;
}
int main(void) {
  theory_require(init(), "kernel init");
  axioms_init();
  Symbol a = theory_opaque("a"), b = theory_opaque("b");
  FILE *snapshot = tmpfile(), *trace = tmpfile();
  theory_require(snapshot && trace && dump_theorems(snapshot),
                 "model snapshot");
  theory_require(record_proof_begin_raw(trace), "model recording");
  proof_recipes_begin_standard(64, true);
  model_update_init();
  ScratchMark mark = theory_scratch_mark();
  Symbol u = model_update_operator(), data = model_update(a, Y);
  Symbol objects = unary(boolean.P0, unary(boolean.P0, Y));
  same(model_update_application(boolean.P0, data, data),
       (ThmBody){term(boolean.Pair, objects, a), boolean.P0, data, data});
  same(model_update_application(boolean.P1, data, data),
       (ThmBody){unary(boolean.P1, Y), boolean.P1, data, data});
  same(model_update_application(u, b, data),
       (ThmBody){model_update(b, Y), u, b, data});
  theory_require(!model_update_application(boolean.And, a, b),
                 "no unrelated update rule");
  ModelSubstitution *s = model_substitution_begin(data);
  Symbol extra = unary(boolean.P1, unary(boolean.P0, Y));
  Theorem value = model_substitution_term(s, extra);
  same(value, (ThmBody){a, extra, X, data});
  Theorem law = bool_or_commutative(extra, X);
  Theorem equation = model_substitution_equation(s, law);
  same(equation,
       (ThmBody){term(boolean.Or, a, X), term(boolean.Or, X, a), X, Y});
  Theorem fact = proof_as_application(law, boolean.Or, X, extra);
  Theorem instance = model_substitution_fact(s, fact);
  same(instance, (ThmBody){term(boolean.Or, a, X), boolean.Or, X, a});
  uint64_t before = record_proof_input_steps();
  theory_require(model_substitution_term(s, extra) == value &&
                     model_substitution_equation(s, law) == equation &&
                     model_substitution_fact(s, fact) == instance,
                 "shared model cache hits");
  theory_require(record_proof_input_steps() == before,
                 "cache hits perform no kernel steps");

  /* Named masks are explicitly expanded before their first use, independently
   * of the recipe vocabulary that keeps other registered symbols opaque. */
  Symbol mask = term(boolean.And, extra, unary(boolean.Not, X));
  proof_recipes_add_constructor(mask);
  Theorem definition = theory_node(mask).definition;
  model_substitution_define(s, definition);
  same(model_substitution_term(s, mask),
       (ThmBody){term(boolean.And, a, unary(boolean.Not, X)), mask, X, data});
  before = record_proof_input_steps();
  model_substitution_define(s, definition);
  theory_require(record_proof_input_steps() == before,
                 "mask definition reused");

  /* Rehashing preserves proofs and shared subterms. */
  Symbol nodes[1200];
  nodes[0] = term(boolean.Pair, extra, X);
  for (size_t i = 1; i < 1200; ++i)
    nodes[i] = term(boolean.Pair, nodes[i - 1], extra);
  for (size_t i = 0; i < 1200; ++i)
    model_substitution_term(s, nodes[i]);
  before = record_proof_input_steps();
  for (size_t i = 1200; i--;)
    model_substitution_term(s, nodes[i]);
  theory_require(record_proof_input_steps() == before,
                 "grown cache retains all nodes");
  /* Fact keys survive source scratch-slot reuse and table growth. */
  Theorem facts[300];
  for (size_t i = 0; i < 300; ++i) {
    ScratchMark scratch = theory_scratch_mark();
    facts[i] = model_substitution_equation(s, proof_refl(nodes[i]));
    theory_scratch_reset(scratch);
  }
  for (size_t i = 300; i--;) {
    ScratchMark scratch = theory_scratch_mark();
    Theorem source = proof_refl(nodes[i]);
    before = record_proof_input_steps();
    theory_require(model_substitution_equation(s, source) == facts[i] &&
                       record_proof_input_steps() == before,
                   "statement cache survives scratch reuse and growth");
    theory_scratch_reset(scratch);
  }
  /* Object arguments are supplied simultaneously, not recursively substituted.
   */
  Symbol actual = term(boolean.Pair, X, Y);
  same(model_substitution_term_at(s, term(boolean.Pair, X, extra), actual),
       (ThmBody){term(boolean.Pair, actual, a), term(boolean.Pair, X, extra),
                 actual, data});
  Symbol closed = unary(boolean.P0, Y);
  SplitGuards *guards =
      split_guards_begin(closed, proof_template_substitute(closed, Y, Y));
  Symbol branch = term(boolean.And, closed, unary(boolean.P1, Y));
  SplitGuards *child = split_guards_with_base(guards, branch);
  split_guard_intern(child, NULL, 0);
  split_guards_end(child);
  before = record_proof_input_steps();
  child = split_guards_with_base(guards, branch);
  theory_require(record_proof_input_steps() == before,
                 "closed-variable independence shared across model scopes");
  split_guards_end(child);
  split_guards_end(guards);
  /* Normalizing a context spine must not inherit a C recursion cap. */
  ExtraModel *model = extra_model_begin(boolean.True, Y, proof_expand, fol_equal, NULL);
  Symbol nested = a;
  for (size_t i = 0; i < 1280; ++i)
    nested = ctx_comp(nested, context.Id);
  Theorem normalized = extra_model_normal(model, nested);
  same(normalized, (ThmBody){nested, a, X, Y});
  before = record_proof_input_steps();
  theory_require(extra_model_normal(model, nested) == normalized &&
                     record_proof_input_steps() == before,
                 "deep context normalization reuses its checked result");
  extra_model_end(model);
  model_substitution_end(s);
  model_update_end();
  theory_scratch_reset(mark);
  proof_recipes_end();
  ThmBody last, final = *get_thm(proof_refl(a));
  theory_require(record_proof_end(), "model recording completion");
  rewind(snapshot);
  rewind(trace);
  theory_require(load_theorems(snapshot) && proof_stream_replay(trace, &last) &&
                     !memcmp(&last, &final, sizeof(final)),
                 "model raw proof replay");
  fclose(snapshot);
  fclose(trace);
  printf("Passed %u model-substitution checks; cache hits cost zero steps; raw "
         "replay passed.\n",
         checks);
  return 0;
}
