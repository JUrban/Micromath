#include "prover/core/library.h"
#include <stdio.h>
#include <string.h>
#include "prover/core/setup.h"
#include "axiom-declarations.h"
#include "prover/logic/ite.h"

static void expect(Theorem t, Symbol out, Symbol f, Symbol x, Symbol y) {
  ThmBody h = *get_thm(t);
  theory_require(h.out == out && h.f == f && h.x == x && h.y == y, "bootstrap derived theorem");
  theory_require(theory_is_reserved(t), "derived law is retained");
}

int main(int argc, char **argv) {
  theory_require(init(), "kernel initialization");
  if (argc == 2 && !strcmp(argv[1], "duplicate-import")) {
    Symbol f = new_node_opaque();
    Symbol first = new_node_def(f, X, X, 1), second = new_node_def(f, X, X, 2);
    theory_require(first && second, "duplicate definition fixture");
    theory_import_begin(3);
    theory_import_node(f, "f", 0);
    theory_import_node(first, "first", 1);
    theory_import_node(second, "second", 2);
    theory_require(theory_node(first).definition == 1 && theory_node(second).definition == 2 &&
                   theory_define(f, X, X) == 1, "duplicate imports keep identities and first representative");
    Theorem equal = proof_trans(proof_equation(2), proof_symm(proof_equation(1)));
    ThmBody h = *get_thm(equal);
    theory_require(h.out == second && h.f == first && h.x == X && h.y == Y,
                   "duplicate equality is proved with kernel rules");
    puts("Distinct imported definitions share a representative through proved equality.");
    return 0;
  }
  if (argc > 1) {
    theory_require(!strcmp(argv[1], "bad-import"), "unknown import test");
    Symbol a = new_node_opaque(), defined = new_node_def(a, X, X, 1);
    theory_require(a && defined && rule_refl(a, 1), "replace definition by a different valid theorem");
    theory_import_begin(2);
    theory_import_node(a, "a", 0);
    theory_import_node(defined, NULL, 1); /* Must reject the mismatching kernel body. */
    return 0;
  }
  axioms_init();
  expect(boolean.not_unary, boolean.Not, boolean.Not, X, X);
  expect(boolean.false_constant, boolean.False, boolean.False, X, X);
  expect(conditional.diagonal, Y, conditional.Ite, X, term(boolean.Pair, Y, Y));
  expect(theory_node(conditional.RoundBool).unary, conditional.RoundBool, conditional.RoundBool, X, X);
  expect(theory_node(prover_ctx_keep()).unary, prover_ctx_keep(), prover_ctx_keep(), X, X);
  expect(quantifiers.choice_unary, quantifiers.Choice, quantifiers.Choice, X, X);
  theory_require(quantifiers.choice_unary >= axioms_theorem_limit(), "choice unarity is derived after declarations");
  size_t reserved = theory_reserved_count(), symbols = theory_symbol_count();
  for (Symbol s = 2; s <= get_last_const(); ++s) {
    Theorem definition = axioms_definition(s);
    if (definition == NO_DEFINITION) continue;
    theory_require(theory_node(s).definition == definition, "definition import preserves identity");
    ThmBody h = *get_thm(definition);
    theory_require(theory_define(h.f, h.x, h.y) == definition, "imported definitions are interned");
  }
  theory_require(theory_reserved_count() == reserved && theory_symbol_count() == symbols &&
                 theory_scratch_mark() == 0, "bootstrap/import retain no scratch or duplicate definitions");
  printf("Verified removed axioms, including choice unarity, as derived kernel theorems, and checked declaration import.\n");
  return 0;
}
