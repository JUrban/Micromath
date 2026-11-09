#include "prover/core/library.h"
#include "prover/core/setup.h"
#include <stdio.h>
#include <string.h>
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/logic/quant.h"
#include "prover/logic/eq.h"
#include "prover/logic/guarded.h"
#include "prover/logic/fol.h"
#include "prover/core/cache.h"

static unsigned checks;

static void expect(Theorem t, Symbol out, Symbol f, Symbol x, Symbol y) {
  ThmBody h = *get_thm(t);
  if (h.out != out || h.f != f || h.x != x || h.y != y) {
    fprintf(stderr, "Unexpected quantifier theorem %llu: ", (unsigned long long)t);
    print_thm(t);
    fprintf(stderr, "Expected IDs %llu = %llu(%llu,%llu)\n",
            (unsigned long long)out, (unsigned long long)f,
            (unsigned long long)x, (unsigned long long)y);
    theory_require(false, "quantifier theorem body");
  }
  ++checks;
}

static void exact(Theorem t, Symbol left, Symbol right) { expect(t, left, right, X, Y); }

static void laws_at(Symbol witness, Symbol f, Symbol g) {
  ScratchMark mark = theory_scratch_mark();
  expect(quant_exists_intro(witness, f), boolean.True, boolean.Impl,
         ite_round(ctx_let(witness, f)), quant_exists(f));
  exact(quant_evaluate_object_equality(witness,f,g),
        ite_round(ctx_let(witness,eq_value(f,g))),eq_value(ctx_let(witness,f),ctx_let(witness,g)));
  exact(quant_rebase_at(witness,f,g),ctx_let(witness,quant_rebase(f,g)),
        ctx_comp(f,term(boolean.Pair,witness,g)));
  exact(quant_evaluate_equality(witness,f,g),
        ite_round(ctx_let(witness,eq_value(ite_round(f),ite_round(g)))),
        eq_value(ite_round(ctx_let(witness,f)),ite_round(ctx_let(witness,g))));
  exact(quant_exists_witness(f), quant_exists(f), ite_round(ctx_let(quant_choice(f), f)));
  exact(quant_all_definition(f), quant_all(f), unary(boolean.Not, quant_exists(unary(boolean.Not, f))));
  expect(quant_choice_extensional(f, g), boolean.True, boolean.Impl,
         quant_all(term(prover_iff(), f, g)), eq_value(quant_choice(f), quant_choice(g)));
  expect(quant_all_equal_body(f,g),boolean.True,boolean.Impl,
         quant_all(eq_value(f,g)),eq_value(quant_all(f),quant_all(g)));
  expect(quant_exists_equal_body(f,g),boolean.True,boolean.Impl,
         quant_all(eq_value(f,g)),eq_value(quant_exists(f),quant_exists(g)));
  exact(quant_exists_proposition(f), quant_exists(f), ite_round(quant_exists(f)));
  exact(quant_all_counterexample(f), quant_all(f), ite_round(ctx_let(quant_choice(unary(boolean.Not, f)), f)));
  expect(quant_all_eliminate(witness, f), boolean.True, boolean.Impl, quant_all(f), ite_round(ctx_let(witness, f)));
  expect(quant_all_implies_eliminate(witness,f,g),boolean.True,boolean.Impl,
         quant_all_implies(f,g),term(boolean.Impl,ite_round(ctx_let(witness,f)),ite_round(ctx_let(witness,g))));
  exact(quant_all_proposition(f), quant_all(f), ite_round(quant_all(f)));
  exact(quant_exists_singleton(witness, f), quant_exists_and(eq_value(context.Bvar0, ctx_lift(witness)), f),
        ite_round(ctx_let(witness, f)));
  exact(quant_exists_and_definition(f, g), quant_exists_and(f, g),
        quant_exists(term(boolean.And, f, g)));
  exact(quant_all_implies_definition(f, g), quant_all_implies(f, g),
        quant_all(term(boolean.Impl, f, g)));
  exact(quant_choice_round(f), quant_choice(f), quant_choice(ite_round(f)));
  exact(quant_exists_round(f), quant_exists(ite_round(f)), quant_exists(f));
  exact(quant_all_round(f), quant_all(ite_round(f)), quant_all(f));
  exact(eq_round_iff(f, g), eq_value(ite_round(f), ite_round(g)),
        ite_round(term(prover_iff(), f, g)));
  /* Arbitrary maps, including a constant map, need no left inverse. */
  Symbol maps[] = {witness, boolean.False};
  for (unsigned i = 0; i < 2; ++i) {
    Symbol e = maps[i], body = quant_rebase(f, e);
    exact(quant_choice_context(f, e), ctx_comp(quant_choice(f), e), quant_choice(body));
    exact(quant_exists_context(f, e), ctx_comp(quant_exists(f), e), quant_exists(body));
    exact(quant_all_context(f, e), ctx_comp(quant_all(f), e), quant_all(body));
  }
  Symbol env = ctx_extend(witness);
  Theorem inverse = ctx_normalize(context.Tail, env);
  exact(quant_exists_compose(f, env, context.Tail, inverse),
        ctx_comp(quant_exists(f), env), quant_exists(quant_rebase(f, env)));
  exact(quant_all_compose(f, env, context.Tail, inverse),
        ctx_comp(quant_all(f), env), quant_all(quant_rebase(f, env)));

  Symbol functions[] = { quantifiers.Choice, quantifiers.Exists, quantifiers.All };
  for (size_t i = 0; i < sizeof(functions) / sizeof(functions[0]); ++i)
    exact(proof_equation(proof_app(functions[i], f, g)), unary(functions[i], f), unary(functions[i], f));
  theory_scratch_reset(mark);
}

static void constants(void) {
  ScratchMark mark = theory_scratch_mark();
  Symbol values[] = { boolean.True, boolean.False };
  for (unsigned i = 0; i < 2; ++i) {
    Symbol value = values[i];
    Theorem result = quant_exists_witness(value);
    result = proof_trans(result, ite_rewrite(ctx_assign(quant_choice(value), value),
                                            proof_refl(boolean.True), proof_refl(boolean.False)));
    Theorem rounded = i == 0 ? ite_true(boolean.True, boolean.False)
                             : ite_false(boolean.True, boolean.False);
    exact(proof_trans(result, rounded), quant_exists(value), value);
  }
  theory_scratch_reset(mark);
}

static void singleton(Symbol a) {
  ScratchMark mark = theory_scratch_mark();
  /* F(z)=eq(z,a), with a lifted over the binder. Prove a witness exists,
   * then show choice(F)=a using the defining witness equation. */
  Symbol f = eq_value(context.Bvar0, ctx_lift(a));
  Theorem instance = proof_trans(ctx_assign(a, f), proof_symm(proof_equation(eq_reflexive(a))));
  Theorem rounded = ite_rewrite(instance, proof_refl(boolean.True), proof_refl(boolean.False));
  rounded = proof_trans(rounded, ite_true(boolean.True, boolean.False));
  Theorem exists = bool_apply_implication(quant_exists_intro(a, f), proof_symm(rounded));
  exact(exists, boolean.True, quant_exists(f));

  Symbol chosen = quant_choice(f);
  Theorem selected = proof_trans(exists, quant_exists_witness(f));
  exact(selected, boolean.True, ite_round(ctx_let(chosen, f)));
  selected = proof_trans(selected, ite_rewrite(ctx_assign(chosen, f),
                          proof_refl(boolean.True), proof_refl(boolean.False)));
  selected = proof_trans(selected, proof_symm(eq_proposition(chosen, a)));
  exact(selected, boolean.True, eq_value(chosen, a));
  Theorem application = proof_app(equality_axioms.Eq, chosen, a);
  Theorem truth = theory_scratch_reserve(3);
  eq_unfold(selected, application, truth, truth + 1);
  exact(eq_eliminate(truth), chosen, a);
  theory_scratch_reset(mark);
}

/* Equality to one's Boolean complement is false, without any new premise. */
static Theorem complement_unequal(Symbol a) {
  Symbol na = unary(boolean.Not, a), e = eq_value(a, na);
  Theorem forward = proof_trans(proof_expand(boolean.Impl, a, na), bool_or_idempotent(na));
  Theorem backward = proof_expand(boolean.Impl, na, a);
  Theorem involution = proof_equation_symm(proof_instantiate(boolean.involution, a, Y));
  backward = proof_trans(backward, proof_congruence(boolean.Or, involution, proof_refl(a)));
  backward = proof_trans(backward, bool_or_idempotent(a));
  Theorem negative = logic_rewrite(eq_implies(a, na), forward);
  Theorem positive = bool_implication_transitive(eq_symmetry(a, na), eq_implies(na, a));
  positive = logic_rewrite(positive, backward);
  Theorem contradiction = logic_contradiction(positive, negative, boolean.False);
  return proof_trans(proof_symm(bool_implies_meet(contradiction)), bool_and_false(e));
}

static void binder_context_counterexample(void) {
  ScratchMark mark = theory_scratch_mark();
  /* f(P)=ctxId is unary and satisfies local extensionality, even though
   * its result is the ambient environment rather than a fixed value. */
  Symbol f = context.Id, first = unary(f, X), second = unary(f, Y);
  Symbol guard = quant_all(eq_value(X, Y));
  expect(logic_from_truth(guard, proof_equation(eq_reflexive(context.Id))), boolean.True, boolean.Impl,
         guard, eq_value(first, second));

  /* The corrected rebasing preserves the head and changes only the tail.
   * f(P)*E = E, whereas f(rebase(P,E)) = ctxId. Taking E=not(ctxId)
   * gives a kernel-proved false equality, not merely a failed proof search. */
  Symbol env = unary(boolean.Not, context.Id);
  Symbol shifted = quant_rebase(X, env);
  exact(quant_rebase_at(Y, X, env), ctx_let(Y, shifted),
        ctx_comp(X, term(boolean.Pair, Y, env)));
  Symbol left = ctx_comp(first, env), right = unary(f, shifted);
  Theorem unequal = proof_congruence(equality_axioms.Eq, ctx_left_identity(env), proof_refl(right));
  unequal = proof_trans(unequal, eq_symmetric_values(env, context.Id));
  unequal = proof_trans(unequal, complement_unequal(context.Id));
  exact(unequal, eq_value(left, right), boolean.False);
  theory_scratch_reset(mark);
}

/* Equal on extended pair environments, without assuming arbitrary objects
 * satisfy pair eta. Alternation forces repeated quantified comparison. */
static uint64_t quantified_comparison(Symbol p,unsigned depth) {
  ScratchMark mark=theory_scratch_mark();
  Symbol atom=ctx_comp(p,context.Id),eta_atom=ctx_comp(p,term(boolean.Pair,context.Bvar0,context.Tail));
  Symbol a=boolean.True,b=boolean.True;
  for(unsigned i=0;i<depth;++i) {
    a=term(boolean.And,atom,a);b=term(boolean.And,eta_atom,b);
    a=i%2?quant_exists(a):quant_all(a);
    b=i%2?quant_exists(b):quant_all(b);
  }
  uint64_t start=record_proof_input_steps();
  exact(fol_equal(a,b),a,b);
  uint64_t steps=record_proof_input_steps()-start;
  printf("Quantified comparison depth %u: %llu steps\n",depth,(unsigned long long)steps);
  theory_scratch_reset(mark);
  return steps;
}

static Theorem decline_comparison(Symbol a,Symbol b,void *data) {
  (void)a;(void)b;++*(unsigned *)data;return 0;
}
static void failed_comparison(Symbol f,Symbol g) {
  ScratchMark mark=theory_scratch_mark();unsigned calls=0;
  theory_require(!fol_equal_quantified(quant_all(f),quant_all(g),decline_comparison,&calls)
    && calls==1 && theory_scratch_mark()==mark,"failed quantifier comparison releases scratch");
  FolMatchOptions options={.work_limit=512,.binders=true};
  theory_require(!fol_match_with(quant_exists(f),quant_exists(g),&options),
                 "unequal quantified atoms rejected");
  theory_scratch_reset(mark);
}

static uint64_t small_schema_cost(Symbol witness,Symbol first,Symbol second) {
  ScratchMark mark=theory_scratch_mark();uint64_t start=record_proof_input_steps();
  quant_all_counterexample(first);
  quant_all_proposition(first);
  quant_exists_proposition(second);
  quant_all_eliminate(witness,first);
  quant_rebase_at(witness,first,second);
  uint64_t result=record_proof_input_steps()-start;
  theory_scratch_reset(mark);return result;
}

int main(void) {
  theory_require(init(), "kernel initialization");
  axioms_init();

  theory_require(theory_node(quantifiers.Choice).definition == 0 &&
                 theory_node(quantifiers.Exists).definition != 0 &&
                 theory_node(quantifiers.All).definition != 0, "only choice is opaque");
  theory_require(theory_node(quantifiers.ExistsAnd).definition != 0 &&
                 theory_node(quantifiers.AllImpl).definition != 0 &&
                 !theory_node(quantifiers.ExistsAnd).unary &&
                 !theory_node(quantifiers.AllImpl).unary,
                 "binary quantifiers are definitions retaining both arguments");
  theory_require(!ctx_is_pointwise(quantifiers.Choice) &&
                 !ctx_is_pointwise(quantifiers.Exists) && !ctx_is_pointwise(quantifiers.All),
                 "binding operations have no assumed pointwise context propagation");
  Symbol a = theory_opaque("A"), f = theory_opaque("F"), g = theory_opaque("G");
  FILE *snapshot = tmpfile(), *trace = tmpfile();
  theory_require(snapshot && trace && dump_theorems(snapshot), "quantifier snapshot");
  theory_require(record_proof_begin_raw(trace), "quantifier proof recording");
  laws_at(a, f, g);
  laws_at(X, Y, f);
  laws_at(a, X, Y);
  laws_at(boolean.False, boolean.True, boolean.False);
  laws_at(a, eq_value(context.Bvar0, ctx_lift(a)), unary(boolean.Not, context.Bvar0));
  constants();
  singleton(a);
  singleton(X);
  binder_context_counterexample();

  size_t reserved = theory_reserved_count(), symbols = theory_symbol_count();
  for (unsigned i = 0; i < 4; ++i) {
    laws_at(a, f, g);
    constants();
    singleton(a);
  }
  theory_require(theory_reserved_count() == reserved && theory_symbol_count() == symbols,
                 "quantifier proofs retain no intermediate theorems");
  theory_require(theory_scratch_mark() == 0,
                 "quantifier scratch released");
  uint64_t direct_schemas=small_schema_cost(a,f,g);
  proof_recipes_begin_standard(256, true);
  laws_at(a, f, g);
  laws_at(boolean.False, eq_value(context.Bvar0, ctx_lift(a)), unary(boolean.Not, context.Bvar0));
  failed_comparison(f,g);
  small_schema_cost(a,f,g); /* Warm the five reusable proofs. */
  ProofRecipeStats before_schemas=proof_recipes_stats();
  uint64_t shared_schemas=small_schema_cost(a,f,g);
  theory_require(shared_schemas<direct_schemas/2 && proof_recipes_stats().builds==before_schemas.builds,
                 "quantifier schemas avoid rebuilding witness derivations");
  printf("Quantifier schemas: %llu -> %llu warm steps\n",
         (unsigned long long)direct_schemas,(unsigned long long)shared_schemas);
  quantified_comparison(f,4);
  proof_cache_begin(8192);
  uint64_t previous=0;
  for(unsigned depth=4;depth<=256;depth*=2) {
    uint64_t steps=quantified_comparison(f,depth);
    theory_require(!previous || steps<3*previous,"quantifier comparison scaling");
    previous=steps;
  }
  proof_cache_end();
  ThmBody final = *get_thm(proof_equation(quant_choice_extensional(X, Y)));
  theory_require(record_proof_end(), "finish quantifier proof recording");
  proof_recipes_end();
  rewind(snapshot);
  rewind(trace);
  ThmBody replayed;
  theory_require(load_theorems(snapshot) && proof_stream_replay(trace, &replayed) &&
                 !memcmp(&final, &replayed, sizeof(final)), "independent quantifier proof replay");
  fclose(snapshot);
  fclose(trace);
  printf("Passed %u quantifier checks: existence, derived choice extensionality, context substitution, and proof replay.\n", checks);
  printf("Repeated proofs add no reserved slots; peak live scratch = %zu slots.\n", theory_scratch_peak());
  return 0;
}
