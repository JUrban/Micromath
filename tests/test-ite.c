#include "prover/core/library.h"
#include "prover/core/setup.h"
#include <stdio.h>
#include "prover/logic/ite.h"
#include "prover/logic/ctx.h"
#include "prover/logic/guarded.h"

static unsigned checks;

static void equality(Theorem t, Symbol left, Symbol right) {
  ThmBody body = *get_thm(t);
  if (body.out != left || body.f != right || body.x != X || body.y != Y) {
    fprintf(stderr, "Unexpected ite theorem %llu: ", (unsigned long long)t);
    print_thm(t);
    fprintf(stderr, "Expected symbol IDs %llu = %llu(X,Y)\n",
            (unsigned long long)left, (unsigned long long)right);
    theory_require(false, "ite theorem body");
  }
  ++checks;
}

static void propagation(Symbol f, Symbol c, Symbol a, Symbol b, Symbol d, Symbol e) {
  ScratchMark mark = theory_scratch_mark();
  equality(ite_congruence(f, c, a, b, d, e),
           term(f, ite(c, a, b), ite(c, d, e)), ite(c, term(f, a, d), term(f, b, e)));
  theory_scratch_reset(mark);
}

static void rules_at(Symbol c, Symbol d, Symbol a, Symbol b, Symbol u, Symbol v) {
  ScratchMark mark = theory_scratch_mark();
  equality(ite_true(a, b), ite(boolean.True, a, b), a);
  equality(ite_false(a, b), ite(boolean.False, a, b), b);
  equality(ite_diagonal(c, a), ite(c, a, a), a);
  equality(ite_swap(c, a, b), ite(unary(boolean.Not, c), a, b), ite(c, b, a));
  equality(ite_and_condition(c, d, a, b), ite(term(boolean.And, c, d), a, b),
           ite(c, ite(d, a, b), b));
  equality(ite_or_condition(c, d, a, b), ite(term(boolean.Or, c, d), a, b),
           ite(c, a, ite(d, a, b)));
  equality(ite_interchange(c, d, a, b, u, v), ite(c, ite(d, a, b), ite(d, u, v)),
           ite(d, ite(c, a, u), ite(c, b, v)));
  equality(ite_round_condition(c, a, b), ite(ite_round(c), a, b), ite(c, a, b));
  equality(ite_round_definition(c), unary(conditional.RoundBool, c), ite_round(c));
  equality(ite_round_idempotent(c), ite_round(ite_round(c)), ite_round(c));
  equality(ite_round_not(c), ite_round(unary(boolean.Not, c)), unary(boolean.Not, ite_round(c)));
  equality(ite_round_and(c, d), ite_round(term(boolean.And, c, d)),
           term(boolean.And, ite_round(c), ite_round(d)));
  theory_scratch_reset(mark);
}

static void overlapping_atoms(Symbol a, Symbol b, Symbol c, Symbol d) {
  ScratchMark mark=theory_scratch_mark();
  Symbol atoms[]={ite_round(a),0,0,0};
  atoms[1]=term(boolean.And,atoms[0],ite_round(b));
  atoms[2]=term(boolean.Or,atoms[1],ite_round(c));
  atoms[3]=term(boolean.And,atoms[2],ite_round(d));
  Theorem props[4];
  for(size_t i=0;i<4;++i) props[i]=logic_proposition(atoms[i]);
  Symbol disjunction=term(boolean.Or,atoms[0],atoms[3]);
  Symbol formula=term(boolean.Or,unary(boolean.Not,disjunction),disjunction);
  equality(ite_tautology(formula,4,props),boolean.True,formula);
  for(size_t i=0;i<4;++i)
    theory_require(get_thm(props[i])->out==atoms[i],"tautology preserves supplied atom order");
  Theorem reverse[]={props[3],props[2],props[1],props[0]};
  equality(ite_tautology(formula,4,reverse),boolean.True,formula);
  theory_scratch_reset(mark);
}

int main(void) {
  theory_require(init(), "kernel initialization");
  axioms_init();

  Symbol c = theory_opaque("C"), d = theory_opaque("D");
  Symbol a = theory_opaque("A"), b = theory_opaque("B");
  Symbol u = theory_opaque("U"), v = theory_opaque("V");
  overlapping_atoms(a,b,c,d);
  ScratchMark constants = theory_scratch_mark();
  equality(ite_true(boolean.True, boolean.False), ite_round(boolean.True), boolean.True);
  equality(ite_false(boolean.True, boolean.False), ite_round(boolean.False), boolean.False);
  theory_scratch_reset(constants);

  /* The same interface covers every primitive and every defined function.
   * In particular, Ite is tested as a binary operation on arbitrary payloads. */
  Symbol composite = ite(X, boolean.And, unary(boolean.Not, Y));
  Symbol functions[] = { X, Y, boolean.True, boolean.False, context.Id,
    boolean.Not, boolean.And, boolean.Pair, boolean.P0, boolean.P1, conditional.Ite, equality_axioms.Eq,
    boolean.Or, boolean.Impl, prover_iff(), prover_xor(), composite, ite_round(X),
    term(boolean.And, X, context.Id) };
  for (size_t i = 0; i < sizeof(functions) / sizeof(functions[0]); ++i)
    propagation(functions[i], c, a, b, u, v);
  theory_require(axioms_ctx_congruence(boolean.Or) == 0 &&
                 axioms_ctx_congruence(composite) == 0 && axioms_ctx_congruence(c) == 0,
                 "defined propagation is proved; opaque variables get no automatic axiom");

  rules_at(c, d, a, b, u, v);
  rules_at(X, Y, boolean.P0, boolean.P1, X, Y);
  rules_at(ite(c, d, a), unary(boolean.Not, d), term(boolean.Pair, a, b),
           ite(d, b, a), boolean.True, boolean.False);
  Symbol values[] = { boolean.False, boolean.True };
  for (unsigned i = 0; i < 2; ++i)
    for (unsigned j = 0; j < 2; ++j)
      rules_at(values[i], values[j], a, b, u, v);

  /* Explicitly save one result, then prove the same facts repeatedly using
   * recycled scratch. Definitions have already been constructed above. */
  ScratchMark mark = theory_scratch_mark();
  Theorem saved = theory_keep(ite_interchange(c, d, a, b, u, v));
  theory_scratch_reset(mark);
  size_t reserved = theory_reserved_count(), symbols = theory_symbol_count();
  for (unsigned i = 0; i < 5; ++i) {
    rules_at(c, d, a, b, u, v);
    propagation(composite, c, a, b, u, v);
    equality(saved, ite(c, ite(d, a, b), ite(d, u, v)), ite(d, ite(c, a, u), ite(c, b, v)));
  }
  theory_require(theory_reserved_count() == reserved && theory_symbol_count() == symbols,
                 "ite proofs retain no intermediate theorems");
  theory_require(theory_scratch_mark() == 0, "ite scratch released");

  printf("Passed %u ite theorem checks: primitive/defined propagation, rearrangements, and rounding.\n", checks);
  printf("Repeated proofs add no reserved slots; peak live scratch = %zu slots.\n", theory_scratch_peak());
  return 0;
}
