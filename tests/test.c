#include "prover/core/library.h"
#include "prover/core/setup.h"
#include <stdio.h>
#include "prover/logic/bool.h"

static unsigned checks;

static void expect(Theorem t, Symbol out, Symbol f, Symbol x, Symbol y) {
  ThmBody b = *get_thm(t);
  if (b.out != out || b.f != f || b.x != x || b.y != y) {
    fprintf(stderr, "Unexpected theorem %llu: ", (unsigned long long)t);
    print_thm(t);
    theory_require(false, "test theorem body");
  }
  ++checks;
}

static void equality(Theorem t, Symbol left, Symbol right) {
  expect(t, left, right, X, Y);
}

static void constants_and_pairs(void) {
  ScratchMark mark = theory_scratch_mark();
  Symbol a = theory_opaque("a"), b = theory_opaque("b");
  Symbol c = theory_opaque("c");
  Symbol constants[] = { boolean.False, boolean.True };
  Theorem laws[] = { boolean.false_constant, boolean.true_constant };
  for (unsigned i = 0; i < 2; ++i) {
    expect(laws[i], constants[i], constants[i], X, X);
    expect(laws[i] + 1, constants[i], constants[i], Y, Y);
    expect(proof_app(constants[i], a, b), constants[i], constants[i], a, b);
  }
  Symbol pair = term(boolean.Pair, a, b);
  expect(proof_app(boolean.P0, boolean.Pair, boolean.Pair), X,
         boolean.P0, boolean.Pair, boolean.Pair);
  expect(proof_app(boolean.P1, boolean.Pair, boolean.Pair), Y,
         boolean.P1, boolean.Pair, boolean.Pair);
  expect(proof_app(boolean.P0, pair, pair), a, boolean.P0, pair, pair);
  expect(proof_app(boolean.P1, pair, c), b, boolean.P1, pair, c);
  Symbol nested = term(boolean.Pair, pair, c);
  theory_require(unary(boolean.P0, unary(boolean.P0, nested)) == a, "nested pair");
  theory_require(unary(boolean.P1, nested) == c, "nested pair second");

  Symbol unary_symbols[] = { boolean.Not, boolean.P0, boolean.P1 };
  for (unsigned i = 0; i < 3; ++i) {
    Symbol f = unary_symbols[i];
    expect(proof_app(f, X, X), f, f, X, X);
    Symbol fa = unary(f, a);
    expect(proof_app(f, a, b), fa, f, a, b);
  }

  Symbol ab = term(boolean.And, a, b);
  size_t count = theory_symbol_count();
  theory_require(term(boolean.And, a, b) == ab && theory_symbol_count() == count,
                "interned application");
  theory_require(term(boolean.And, X, Y) == boolean.And, "identity application");
  Theorem comm = proof_equation(proof_instantiate(boolean.commutative, a, b));
  Symbol ba = term(boolean.And, b, a);
  equality(comm, ab, ba);
  equality(proof_symm(comm), ba, ab);
  equality(proof_trans(comm, proof_symm(comm)), ab, ab);
  equality(proof_congruence(boolean.Not, comm, comm),
           unary(boolean.Not, ab), unary(boolean.Not, ba));

  Theorem assoc = proof_equation(proof_instantiate3(boolean.associative, a, b, c));
  equality(assoc, term(boolean.And, ab, c),
           term(boolean.And, a, term(boolean.And, b, c)));
  Theorem dist = proof_equation(proof_instantiate3(boolean.distributive, a, b, c));
  equality(dist, term(boolean.And, a, term(boolean.Or, b, c)),
           term(boolean.Or, ab, term(boolean.And, a, c)));
  equality(bool_or_false(a), term(boolean.Or, a, boolean.False), a);
  printf("Derived a or false = a: ");
  print_thm(bool_or_false(a));
  theory_scratch_reset(mark);
}

static void truth_tables(void) {
  ScratchMark mark = theory_scratch_mark();
  Symbol values[] = { boolean.False, boolean.True };
  Symbol operations[] = { boolean.And, boolean.Or, boolean.Impl, prover_iff(), prover_xor() };
  for (unsigned x = 0; x < 2; ++x) {
    Symbol n = unary(boolean.Not, values[x]);
    equality(bool_evaluate(n), n, values[!x]);
    for (unsigned y = 0; y < 2; ++y) {
      unsigned expected[] = { x && y, x || y, !x || y, x == y, x != y };
      for (unsigned op = 0; op < 5; ++op) {
        Symbol expression = term(operations[op], values[x], values[y]);
        equality(bool_evaluate(expression), expression, values[expected[op]]);
      }
    }
  }

  /* Nested formulas exercise definitions and congruence. */
  for (unsigned x = 0; x < 2; ++x)
    for (unsigned y = 0; y < 2; ++y)
      for (unsigned z = 0; z < 2; ++z) {
        Symbol a = values[x], b = values[y], c = values[z];
        Symbol left = term(boolean.And, a, term(boolean.Or, b, c));
        Symbol right = term(boolean.Or, term(boolean.And, a, b), term(boolean.And, a, c));
        Symbol formula = term(prover_iff(), left, right);
        equality(bool_evaluate(formula), formula, boolean.True);
      }
  theory_scratch_reset(mark);
}

static void or_rules_at(Symbol a, Symbol b, Symbol c) {
  ScratchMark mark = theory_scratch_mark();
  Symbol ab = term(boolean.Or, a, b), bc = term(boolean.Or, b, c);
  equality(bool_or_commutative(a, b), ab, term(boolean.Or, b, a));
  equality(bool_or_associative(a, b, c), term(boolean.Or, ab, c), term(boolean.Or, a, bc));
  equality(bool_or_distributive(a, b, c), term(boolean.Or, a, term(boolean.And, b, c)),
           term(boolean.And, ab, term(boolean.Or, a, c)));
  equality(bool_not_or(a, b), unary(boolean.Not, ab),
           term(boolean.And, unary(boolean.Not, a), unary(boolean.Not, b)));
  equality(bool_implies_not_and(a,b),term(boolean.Impl,a,b),
           unary(boolean.Not,term(boolean.And,a,unary(boolean.Not,b))));
  equality(bool_not_and(a, b), unary(boolean.Not, term(boolean.And, a, b)),
           term(boolean.Or, unary(boolean.Not, a), unary(boolean.Not, b)));
  /* Use a representation different from the node's original definition. */
  Theorem guard=proof_instantiate(boolean.commutative,a,b);
  Theorem left=proof_app(boolean.Not,b,b),right=proof_app(boolean.Not,a,a);
  expect(bool_complement_conjunction(guard,left,right),
         term(boolean.Or,get_thm(left)->out,get_thm(right)->out),boolean.Not,
         get_thm(guard)->out,get_thm(guard)->out);
  theory_scratch_reset(mark);
}

static void or_rules(void) {

  Symbol a = theory_opaque("u"), b = theory_opaque("v"), c = theory_opaque("w");
  /* Uninterpreted symbols establish the laws without assuming truth values. */
  or_rules_at(a, b, c);
  /* Also exercise canonical symbols and the encoding of three variables. */
  or_rules_at(X, Y, X);
  or_rules_at(boolean.P0, boolean.P1, Y);
  or_rules_at(term(boolean.Or, a, b), unary(boolean.Not, b), term(boolean.And, b, c));

  Symbol values[] = { boolean.False, boolean.True };
  for (unsigned x = 0; x < 2; ++x)
    for (unsigned y = 0; y < 2; ++y)
      for (unsigned z = 0; z < 2; ++z)
        or_rules_at(values[x], values[y], values[z]);

  printf("Proved or commutativity, associativity, and distributivity over and.\n");
}

static void scratch_and_growth(void) {
  ScratchMark mark = theory_scratch_mark();
  /* Exercise the old helpers with dest == scratch and force kernel table
   * reallocation between reading a source body and writing scratch. */
  Theorem source = proof_equation(proof_instantiate(boolean.commutative,
                                    boolean.True, boolean.False));
  ThmBody b = *get_thm(source);
  Theorem scratch = theory_scratch_reserve(3);
  eq_symm(source, scratch, scratch);
  equality(scratch, b.f, b.out);
  /* Write at the far end of a large temporary block to force growth. */
  Theorem block = theory_scratch_reserve(100003);
  scratch = block + 100000;
  eq_symm(source, scratch, scratch);
  equality(scratch, b.f, b.out);
  scratch = theory_scratch_reserve(2);
  subst_const(boolean.true_constant, boolean.Not, boolean.And, scratch, scratch);
  expect(scratch, boolean.True, boolean.True, boolean.Not, boolean.And);
  theory_scratch_reset(mark);
}

static void scratch_reuse(void) {
  ScratchMark mark = theory_scratch_mark();

  /* Reserving an interior slot must protect it while its surrounding
   * scratch slots become available again. There is no numerical boundary. */
  Theorem block = theory_scratch_reserve(5);
  theory_require(rule_refl(X, block + 1), "scratch result");
  size_t reserved = theory_reserved_count();
  Theorem kept = theory_keep(block + 1);
  theory_require(kept == block + 1 && theory_is_reserved(kept) &&
                 theory_reserved_count() == reserved + 1, "reserve result in place");
  theory_scratch_reset(mark);
  Theorem reused;
  do {
    reused = theory_scratch_reserve(1);
    theory_require(reused <= block, "reuse released slots below a reserved theorem");
    theory_require(rule_refl(Y, reused), "overwrite released scratch");
  } while (reused != block);
  Theorem other = theory_reserve(1);
  theory_require(other != reused && other != kept, "reserve without overwriting live scratch");
  theory_require(rule_refl(Y, other), "new reserved theorem");
  theory_scratch_reset(mark);
  equality(kept, X, X);
  equality(other, Y, Y);

  Symbol a = theory_opaque("scratch_a"), b = theory_opaque("scratch_b"), c = theory_opaque("scratch_c");
  or_rules_at(a, b, c); /* Create the necessary symbol definitions once. */
  Theorem temporary = bool_or_distributive(a, b, c);
  Theorem saved = theory_keep(temporary);
  theory_require(saved == temporary, "keep without copying");
  theory_scratch_reset(mark);
  Symbol left = term(boolean.Or, a, term(boolean.And, b, c));
  Symbol right = term(boolean.And, term(boolean.Or, a, b), term(boolean.Or, a, c));

  reserved = theory_reserved_count();
  size_t symbols = theory_symbol_count(), peak = theory_scratch_peak();
  for (unsigned i = 0; i < 25; ++i) {
    or_rules_at(a, b, c);
    theory_require(theory_scratch_mark() == mark, "all intermediate scratch released");
    equality(saved, left, right);
  }
  theory_require(theory_reserved_count() == reserved && theory_symbol_count() == symbols &&
                 theory_scratch_peak() == peak, "repeated proofs reuse space");
  theory_require(theory_keep(saved) == saved && theory_reserved_count() == reserved,
                 "keeping an already reserved result is a no-op");
  printf("Repeated proofs: no new reserved slots; peak live scratch = %zu slots.\n", peak);
}

int main(void) {
  theory_require(init(), "kernel initialization");
  axioms_init();
  size_t setup_symbols = theory_symbol_count();

  printf("Setup: %zu symbols (including X,Y)\n", setup_symbols);
  or_rules();
  constants_and_pairs();
  truth_tables();
  scratch_reuse();
  scratch_and_growth();
  theory_require(theory_scratch_mark() == 0, "no scratch survives the tests");

  printf("Passed %u theorem checks; all Boolean truth-table entries proved.\n", checks);
  return 0;
}
