#include "prover/core/setup.h"
#include <inttypes.h>
#include "prover/core/lemma-store.h"
#include "axiom-declarations.h"
#include "prover/logic/ctx.h"
#include "prover/logic/ite.h"

/* The declaration phase finishes before these proof dependencies run.
 * None of the derivation helpers admits an axiom. Metadata registration
 * checks the actual kernel theorem bodies. */

static Theorem definition_diagonal(Symbol s, Theorem first, Theorem second) {
  char key[96]; snprintf(key,sizeof(key),"lemma.unary.v1/%" PRIu64,s);
  ThmBody expected={s,s,X,X};
  Theorem loaded=lemma_store_lookup(key,&expected);
  if (loaded) return loaded;
  Theorem definition = theory_node(s).definition;
  Theorem result = theory_scratch_reserve(1);
  theory_require(rule_substitute2(definition, first, second, definition, result), "defined unary law");
  lemma_store_publish(key,result);
  return result;
}

static void context_metadata(void) {
  if (!context.id_constant) {
    context.id_constant=theory_reserve(2);
    axioms_copy_theorem(context.id_no_y,context.id_constant);
    axioms_copy_theorem(context.id_no_x,context.id_constant+1);
  }
  theory_constant(context.Id, context.id_constant);
  axioms_derive_constant(context.Bvar0, context.id_constant, context.id_constant);
  axioms_derive_constant(context.Tail, context.id_constant, context.id_constant);
  Theorem projection = theory_scratch_reserve(1);
  theory_require(rule_proj1(X, X, projection), "lift diagonal projection");
  Theorem diagonal = theory_keep(definition_diagonal(context.Lift, projection, theory_node(context.Tail).constant));
  theory_unary(context.Lift, diagonal);
}

static Theorem round_metadata(Theorem projection) {
  ThmBody round = *get_thm(theory_node(conditional.RoundBool).definition);
  Theorem truth_values = definition_diagonal(round.y, boolean.true_constant, boolean.false_constant);
  Theorem round_unary = theory_keep(definition_diagonal(conditional.RoundBool, projection, truth_values));
  theory_unary(conditional.RoundBool, round_unary);
  return round_unary;
}

static void quantifier_metadata(void) {
  QuantifierAxioms *q = &quantifiers;
  ThmBody exists = *get_thm(theory_node(q->Exists).definition);
  Theorem projection = theory_scratch_reserve(1);
  theory_require(rule_proj1(X, X, projection), "quantifier diagonal projection");
  Theorem round_unary = round_metadata(projection);
  /* Choice=Choice(RoundBool,RoundBool), and RoundBool=RoundBool(X,X).
   * Substitute the latter into both arguments of the former, then use
   * that same rounding axiom to obtain Choice=Choice(X,X). */
  ThmBody choice_shape={q->Choice,q->Choice,X,X};
  q->choice_unary=lemma_store_lookup("lemma.quant.choice_unary.v1",&choice_shape);
  if (!q->choice_unary) {
    q->choice_unary = theory_reserve(1);
    theory_require(rule_substitute2(q->choice_round, round_unary, round_unary,
                                   q->choice_round, q->choice_unary), "choice diagonal from rounding");
    lemma_store_publish("lemma.quant.choice_unary.v1",q->choice_unary);
  }
  theory_unary(q->Choice, q->choice_unary);
  Theorem witness = definition_diagonal(exists.x, q->choice_unary, projection);
  q->exists_unary = theory_keep(definition_diagonal(q->Exists, witness, witness));
  theory_unary(q->Exists, q->exists_unary);
  ThmBody all = *get_thm(theory_node(q->All).definition);
  Theorem negated = definition_diagonal(all.x, boolean.not_unary, boolean.not_unary);
  q->all_unary = theory_keep(definition_diagonal(q->All, negated, negated));
  theory_unary(q->All, q->all_unary);
}

static void set_metadata(void) {
  theory_unary(sets.Powerset, sets.powerset_unary);
  Theorem projection = theory_scratch_reserve(1);
  theory_require(rule_proj1(X, X, projection), "set diagonal projection");
  sets.singleton_unary = theory_keep(definition_diagonal(sets.Singleton, projection, projection));
  theory_unary(sets.Singleton, sets.singleton_unary);
  sets.bigunion_unary = theory_keep(definition_diagonal(sets.Bigunion, projection, theory_node(context.Bvar0).constant));
  theory_unary(sets.Bigunion, sets.bigunion_unary);
  Theorem transitive = theory_keep(definition_diagonal(sets.IsTransitiveSet, sets.bigunion_unary, projection));
  theory_unary(sets.IsTransitiveSet, transitive);
}

static void derive_ite_diagonal(void) {
  Theorem loaded=lemma_store_lookup("lemma.ite.diagonal.v1",NULL);
  if (loaded) {
    ThmBody expected={Y,conditional.Ite,X,term(boolean.Pair,Y,Y)};
    conditional.diagonal=lemma_store_lookup("lemma.ite.diagonal.v1",&expected);
    return;
  }
  /* let(v,lift(Y))=Y for every v. Using lift(Y) as the body of the let/ite
   * axiom therefore gives Y=ite(X,Y,Y), without ite's diagonal law. */
  Symbol body = ctx_lift(Y), selected = ite(X, X, Y);
  Theorem left = ctx_assign(selected, body);
  Theorem law = ctx_let_ite(X, X, Y, body);
  Theorem branches = ite_rewrite(proof_refl(X), ctx_assign(X, body), ctx_assign(Y, body));
  Theorem result = proof_trans(proof_trans(proof_symm(left), law), branches);
  result = proof_as_application(result, conditional.Ite, X, term(boolean.Pair, Y, Y));
  conditional.diagonal = theory_keep(result);
  lemma_store_publish("lemma.ite.diagonal.v1",conditional.diagonal);
}

void axioms_prove_metadata(void) {
  ScratchMark mark = theory_scratch_mark();
  axioms_prove_bool_metadata();
  context_metadata();
  quantifier_metadata();
  set_metadata();
  derive_ite_diagonal();
  theory_scratch_reset(mark);
}

void axioms_prove_equality_metadata(void) {
  ScratchMark mark = theory_scratch_mark();
  axioms_prove_bool_metadata();
  context_metadata();
  Theorem projection = theory_scratch_reserve(1);
  theory_require(rule_proj1(X, X, projection), "roundBool diagonal projection");
  round_metadata(projection);
  derive_ite_diagonal();
  theory_scratch_reset(mark);
}

void axioms_prove_quantifier_metadata(void) {
  ScratchMark mark = theory_scratch_mark();
  axioms_prove_bool_metadata();
  context_metadata();
  quantifier_metadata();
  derive_ite_diagonal();
  theory_scratch_reset(mark);
}

void axioms_init(void) {
  axioms_declare();
  theory_import_begin(axioms_theorem_limit());
  for (Symbol s = 2, last = get_last_const(); s <= last; ++s)
    theory_import_node(s, NULL, theory_import_theorem(axioms_definition(s)));
  axioms_prove_metadata();
}
