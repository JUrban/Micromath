#include "prover/core/setup.h"
#include <stdio.h>
#include "prover/logic/eq.h"
#include "prover/logic/ctx.h"

static unsigned checks;

static void expect(Theorem t, Symbol out, Symbol f, Symbol x, Symbol y) {
  ThmBody h = *get_thm(t);
  if (h.out != out || h.f != f || h.x != x || h.y != y) {
    fprintf(stderr, "Unexpected equality theorem %llu: ", (unsigned long long)t);
    print_thm(t);
    fprintf(stderr, "Expected IDs %llu = %llu(%llu,%llu)\n",
      (unsigned long long)out, (unsigned long long)f, (unsigned long long)x, (unsigned long long)y);
    theory_require(false, "equality test theorem body");
  }
  ++checks;
}

static void exact(Theorem t, Symbol a, Symbol b) { expect(t, a, b, X, Y); }
static void truth(Theorem t, Symbol f, Symbol a, Symbol b) { expect(t, boolean.True, f, a, b); }

static void laws_at(Symbol a, Symbol b, Symbol c, Symbol condition) {
  ScratchMark mark = theory_scratch_mark();
  Symbol ab = eq_value(a, b), ba = eq_value(b, a), bc = eq_value(b, c), ac = eq_value(a, c);
  truth(eq_reflexive(a), equality_axioms.Eq, a, a);
  exact(eq_proposition(a, b), ab, ite_round(ab));
  exact(eq_select(a, b), ite(ab, a, b), b);
  truth(eq_symmetry(a, b), boolean.Impl, ab, ba);
  exact(eq_symmetric_values(a, b), ab, ba);
  truth(eq_transitivity(a, b, c), boolean.Impl, term(boolean.And, ab, bc), ac);
  Symbol selected = ite(condition, a, b);
  truth(eq_ite_branches(condition, a, b), boolean.Or, eq_value(selected, a), eq_value(selected, b));
  theory_scratch_reset(mark);
}

static void let_substitution(Symbol a, Symbol b, Symbol body) {
  ScratchMark mark = theory_scratch_mark();
  truth(eq_let_substitution(a, b, body), boolean.Impl, eq_value(a, b),
        eq_value(ctx_let(a, body), ctx_let(b, body)));
  theory_scratch_reset(mark);
}

/* These are explicit, local hypotheses, not global axioms. Every theorem
 * depending on them is scratch and is discarded before leaving the test.
 * The proving modules themselves never use _set_thm. */
static Theorem assume(Symbol f, Symbol a, Symbol b) {
  Theorem t = theory_scratch_reserve(1);
  theory_require(_set_thm(boolean.True, f, a, b, t), "test hypothesis");
  return t;
}

static void hypotheses(Symbol a, Symbol b, Symbol c, Symbol condition, Symbol predicate) {
  ScratchMark mark = theory_scratch_mark();
  Theorem ab = assume(equality_axioms.Eq, a, b), bc = assume(equality_axioms.Eq, b, c);
  exact(eq_eliminate(ab), a, b);
  truth(eq_symmetry_rule(ab), equality_axioms.Eq, b, a);
  truth(eq_transitivity_rule(ab, bc), equality_axioms.Eq, a, c);
  exact(eq_rewrite_left(ab, predicate, c), term(predicate, a, c), term(predicate, b, c));
  Theorem statement = assume(predicate, a, c);
  truth(eq_rewrite_statement(ab, statement), predicate, b, c);
  Theorem twice = assume(predicate, a, a);
  truth(eq_rewrite_statement(ab, twice), predicate, b, b);
  theory_scratch_reset(mark);

  mark = theory_scratch_mark();
  Theorem implication = assume(boolean.Impl, condition, eq_value(a, b));
  Theorem selected = eq_conditional_select(implication);
  exact(selected, ite(condition, a, b), b);
  truth(eq_conditional_intro(condition, a, b, selected), boolean.Impl,
        ite_round(condition), eq_value(a, b));
  Symbol contexts[] = { boolean.And, boolean.Or, boolean.Pair, equality_axioms.Eq,
                        ite(X, boolean.And, unary(boolean.Not, Y)) };
  for (size_t i = 0; i < sizeof(contexts) / sizeof(contexts[0]); ++i) {
    Symbol f = contexts[i], left = term(f, a, c), right = term(f, b, c);
    exact(eq_conditional_rewrite(implication, f, c), ite(condition, left, right), right);
    exact(eq_conditional_mask(implication, f, c), term(boolean.And, condition, left),
          term(boolean.And, condition, right));
    Theorem guarded_statement = assume(boolean.Impl, condition, left);
    truth(eq_conditional_implication(implication, f, c, guarded_statement), boolean.Impl, condition, right);
  }
  /* An explicitly available C discharges the guard for ordinary rewriting. */
  Theorem condition_true = assume(condition, X, Y);
  truth(eq_assuming_condition(implication, condition_true), equality_axioms.Eq, a, b);
  statement = assume(predicate, a, c);
  truth(eq_conditional_statement(implication, condition_true, statement), predicate, b, c);
  theory_scratch_reset(mark);
}

/* I(eq(a,b),C,False) = C and eq(a,b). Only eq(a,b) is rounded. */
static Theorem equality_condition_meet(Symbol a, Symbol b, Symbol condition) {
  ScratchMark mark = theory_scratch_mark();
  Symbol e = eq_value(a, b);
  Theorem result = ite_boolean_and(e, condition);
  result = proof_trans(result, proof_congruence(boolean.And,
                       proof_symm(eq_proposition(a, b)), proof_refl(condition)));
  result = proof_trans(result, proof_equation(proof_instantiate(boolean.commutative, e, condition)));
  return theory_scratch_return(mark, result);
}

/* Normalize the Boolean implication after propagation has already finished:
 * (C -> (C and P)) = (C -> P). */
static Theorem implication_mask(Symbol condition, Symbol value) {
  ScratchMark mark = theory_scratch_mark();
  Symbol nc = unary(boolean.Not, condition), disjunction = term(boolean.Or, nc, value);
  Theorem tautology = proof_trans(bool_or_commutative(nc, condition), bool_or_complement(condition));
  Theorem result = proof_expand(boolean.Impl, condition, term(boolean.And, condition, value));
  result = proof_trans(result, bool_or_distributive(nc, condition, value));
  result = proof_trans(result, proof_congruence(boolean.And, tautology, proof_refl(disjunction)));
  result = proof_trans(result, proof_equation(proof_instantiate(boolean.commutative, boolean.True, disjunction)));
  result = proof_trans(result, proof_symm(proof_equation(proof_instantiate(boolean.identity, disjunction, Y))));
  result = proof_trans(result, proof_symm(proof_expand(boolean.Impl, condition, value)));
  return theory_scratch_return(mark, result);
}

/* The f-specific proof has already produced I(E,left,right)=right.
 * Turn it into E and left = E and right, then use C -> E to restrict it
 * to C. Neither f nor its propagation law is needed in this stage. */
static Theorem apply_boolean_condition(Symbol condition, Symbol e, Symbol left, Symbol right,
                                      Theorem selection, Theorem proposition, Theorem implication) {
  ScratchMark mark = theory_scratch_mark();
  Theorem rounded = proof_symm(proposition);
  Theorem left_mask = proof_trans(ite_mask(e, left, right),
                                  proof_congruence(boolean.And, rounded, proof_refl(left)));
  Theorem right_mask = proof_congruence(boolean.And, rounded, selection);
  Theorem masked = proof_trans(proof_symm(left_mask), right_mask);
  Theorem meet = bool_implies_meet(implication);
  Theorem result = proof_congruence(boolean.And, proof_symm(meet), proof_refl(left));
  result = proof_trans(result, proof_equation(proof_instantiate3(boolean.associative, condition, e, left)));
  result = proof_trans(result, proof_congruence(boolean.And, proof_refl(condition), masked));
  result = proof_trans(result, proof_symm(proof_equation(proof_instantiate3(boolean.associative, condition, e, right))));
  result = proof_trans(result, proof_congruence(boolean.And, meet, proof_refl(right)));
  return theory_scratch_return(mark, result);
}

static void equality_condition_pipeline(Symbol a, Symbol b, Symbol fixed, Symbol condition) {
  Symbol contexts[] = { boolean.And, boolean.Or, boolean.Pair, equality_axioms.Eq,
                        ite(X, boolean.And, unary(boolean.Not, Y)) };
  for (size_t i = 0; i < sizeof(contexts) / sizeof(contexts[0]); ++i) {
    ScratchMark mark = theory_scratch_mark();
    Symbol f = contexts[i], e = eq_value(a, b);
    Symbol left = term(f, a, fixed), right = term(f, b, fixed);

    /* Start with exact equality as the selector. There are no hypotheses
     * yet, and the external condition C has not participated in the proof. */
    Theorem selection = eq_select(a, b);
    exact(selection, ite(e, a, b), b);
    Theorem propagation = ite_congruence(f, e, a, b, fixed, fixed);
    exact(propagation, term(f, ite(e, a, b), ite(e, fixed, fixed)), ite(e, left, right));
    Theorem propagated = proof_trans(proof_symm(propagation),
      proof_congruence(f, selection, ite_diagonal(e, fixed)));
    exact(propagated, ite(e, left, right), right);
    Theorem proposition = eq_proposition(a, b);
    Theorem selector_meet = equality_condition_meet(a, b, condition);
    Symbol encoded = ite(e, condition, boolean.False);
    exact(selector_meet, encoded, term(boolean.And, condition, e));

    /* Only now introduce C -> E. Check the reversible encoding without
     * substituting round(C) for C. */
    ScratchMark assumptions = theory_scratch_mark();
    Theorem implication = assume(boolean.Impl, condition, e);
    Theorem encoding = proof_symm(proof_trans(selector_meet, bool_implies_meet(implication)));
    exact(encoding, condition, encoded);
    Theorem recovered_meet = proof_trans(proof_symm(selector_meet), proof_symm(encoding));
    truth(bool_implies_intro(condition, e, recovered_meet), boolean.Impl, condition, e);
    theory_scratch_reset(assumptions);

    /* Test the reverse direction independently: the earlier implication
     * and everything depending on it have been discarded. The sole new
     * hypothesis is C = I(E,C,False), NOT C = round(C). */
    encoding = theory_scratch_reserve(1);
    theory_require(_set_thm(condition, encoded, X, Y, encoding), "encoded conditional equality hypothesis");
    recovered_meet = proof_trans(proof_symm(selector_meet), proof_symm(encoding));
    implication = bool_implies_intro(condition, e, recovered_meet);
    truth(implication, boolean.Impl, condition, e);

    Theorem masked = apply_boolean_condition(condition, e, left, right, propagated, proposition, implication);
    exact(masked, term(boolean.And, condition, left), term(boolean.And, condition, right));
    Theorem rewritten = proof_trans(proof_symm(implication_mask(condition, left)),
      proof_congruence(boolean.Impl, proof_refl(condition), masked));
    rewritten = proof_trans(rewritten, implication_mask(condition, right));
    exact(rewritten, term(boolean.Impl, condition, left), term(boolean.Impl, condition, right));

    Theorem statement = assume(boolean.Impl, condition, left);
    Theorem rewritten_truth = proof_trans(proof_equation(statement), rewritten);
    Theorem application = proof_app(boolean.Impl, condition, right), result = theory_scratch_reserve(3);
    eq_unfold(rewritten_truth, application, result, result + 1);
    truth(result, boolean.Impl, condition, right);
    theory_scratch_reset(mark);
  }
}

int main(void) {
  theory_require(init(), "kernel initialization");
  axioms_init();

  Symbol a = theory_opaque("A"), b = theory_opaque("B"), c = theory_opaque("D");
  Symbol condition = theory_opaque("C"), predicate = theory_opaque("P");

  ScratchMark transport_mark = theory_scratch_mark();
  truth(eq_let_round_true(condition, predicate), boolean.Impl, ite_round(condition),
        eq_value(ctx_let(ite_round(condition), predicate), ctx_let(boolean.True, predicate)));
  theory_scratch_reset(transport_mark);

  /* Exercise the added Boolean support on arbitrary values. */
  ScratchMark mark = theory_scratch_mark();
  exact(bool_or_complement(a), term(boolean.Or, a, unary(boolean.Not, a)), boolean.True);
  exact(bool_and_idempotent(a), term(boolean.And, a, a), a);
  exact(bool_and_false(a), term(boolean.And, a, boolean.False), boolean.False);
  exact(bool_or_true(a), term(boolean.Or, a, boolean.True), boolean.True);
  exact(bool_implies_refl(a), term(boolean.Impl, a, a), boolean.True);
  exact(bool_implies_true(a), term(boolean.Impl, boolean.True, a), a);
  exact(ite_boolean_or(condition, a), ite(condition, boolean.True, a), term(boolean.Or, ite_round(condition), a));
  exact(ite_boolean_implies(condition, a), ite(condition, a, boolean.True), term(boolean.Impl, ite_round(condition), a));
  Theorem distinct = proof_trans(eq_proposition(boolean.True, boolean.False),
                                eq_select(boolean.True, boolean.False));
  exact(distinct, eq_value(boolean.True, boolean.False), boolean.False);
  exact(proof_trans(eq_symmetric_values(boolean.False, boolean.True), distinct),
        eq_value(boolean.False, boolean.True), boolean.False);
  theory_scratch_reset(mark);

  laws_at(a, b, c, condition);
  laws_at(X, Y, boolean.P0, boolean.P1);
  laws_at(ite(condition, a, b), term(boolean.Pair, a, c), unary(boolean.Not, b), condition);
  laws_at(boolean.True, boolean.False, boolean.True, boolean.False);
  hypotheses(a, b, c, condition, predicate);
  hypotheses(X, Y, boolean.P0, condition, predicate); /* includes canonical Eq(X,Y) */
  equality_condition_pipeline(a, b, c, condition);
  equality_condition_pipeline(X, Y, boolean.P0, term(boolean.And, condition, c));

  /* Universal substitution needs no hypothesis or propagation law for P.
   * Also exercise identical values, Boolean constants, and nested bodies. */
  let_substitution(a, b, predicate);
  let_substitution(X, Y, predicate);
  let_substitution(a, a, predicate);
  let_substitution(boolean.True, boolean.False, predicate);
  let_substitution(a, b, term(boolean.And, context.Bvar0, ctx_lift(c)));
  let_substitution(a, b, ctx_let(ctx_lift(c),
                               term(boolean.Pair, context.Bvar0, ctx_bvar(1))));

  /* A complete proof with no hypotheses: reify and's commutativity into Eq,
   * eliminate it again, and rewrite through an otherwise opaque predicate. */
  mark = theory_scratch_mark();
  Symbol left = term(boolean.And, a, b), right = term(boolean.And, b, a);
  Theorem comm = proof_equation(proof_instantiate(boolean.commutative, a, b));
  Theorem reified = eq_introduce(comm);
  truth(reified, equality_axioms.Eq, left, right);
  exact(eq_eliminate(reified), left, right);
  exact(eq_rewrite_left(reified, predicate, c), term(predicate, left, c), term(predicate, right, c));
  /* Discharge the proved substitution implication using a proved equality,
   * then eliminate eq to obtain exact equality of the two substitutions. */
  Theorem substitution = eq_let_substitution(left, right, predicate);
  Theorem substituted = eq_assuming_condition(substitution, proof_equation(reified));
  truth(substituted, equality_axioms.Eq, ctx_let(left, predicate), ctx_let(right, predicate));
  exact(eq_eliminate(substituted), ctx_let(left, predicate), ctx_let(right, predicate));
  theory_scratch_reset(mark);

  /* Scratch hypotheses must not contaminate the universal proofs. */
  laws_at(a, b, c, condition);
  size_t reserved = theory_reserved_count(), symbols = theory_symbol_count();
  for (unsigned i = 0; i < 4; ++i) {
    laws_at(a, b, c, condition);
    hypotheses(a, b, c, condition, predicate);
    equality_condition_pipeline(a, b, c, condition);
    let_substitution(a, b, predicate);
  }
  theory_require(theory_reserved_count() == reserved && theory_symbol_count() == symbols,
                 "equality proofs retain no intermediate theorems");
  theory_require(theory_scratch_mark() == 0,
                 "equality scratch released");
  printf("Passed %u equality checks: logical laws, rewriting, let substitution, and branch disjunction.\n", checks);
  printf("Repeated proofs add no reserved slots; peak live scratch = %zu slots.\n", theory_scratch_peak());
  return 0;
}
