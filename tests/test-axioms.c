#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "axioms.h"
#include "axiom-declarations.h"
#include "definitions.h"

static void check(bool ok, const char *message) {
  if (!ok) { fprintf(stderr, "%s\n", message); exit(EXIT_FAILURE); }
}

static void expect(Theorem t, Symbol out, Symbol f, Symbol x, Symbol y) {
  ThmBody h = *get_thm(t);
  check(h.out == out && h.f == f && h.x == x && h.y == y, "declaration body");
}

static void memoization(void) {
  axiom_declarations_begin();
  Symbol f = axiom_opaque(), g = axiom_opaque(), a = axiom_opaque();
  axiom_assume(a, f, a, X); /* A self-reference does not define a. */
  Theorem first = axiom_assume(a, f, X, X);
  axiom_assume(a, g, X, X); /* A later qualifying equation is not its definition. */
  check(axioms_definition(a) == first, "select first qualifying equation");
  Theorem limit = axioms_theorem_limit();
  Symbol last = get_last_const();
  check(axiom_define(f, X, X) == a && axioms_theorem_limit() == limit && get_last_const() == last,
        "reuse a definition without allocating symbols or slots");
  Symbol b = axiom_define(g, X, X);
  check(b != a && axioms_definition(b) == limit, "later equation cannot supply memoized body");
  Symbol duplicate = axiom_fresh_definition(g, X, X);
  check(duplicate != b && axiom_define(g, X, X) == b, "duplicate bodies reuse the earliest definition");
  check(axiom_define(X, a, b) == a && axiom_define(Y, a, b) == b && axiom_define(f, X, Y) == f,
        "kernel projection and reflexivity simplifications");

  /* Definition lookup follows the actual kernel, not a stale side table. */
  check(_set_thm(a, f, a, X, first), "replace the first definition by a nonqualifying equation");
  check(axioms_definition(a) == first + 1 && axiom_define(g, X, X) == a,
        "selection and sharing follow the first remaining qualifying equation");

  Symbol outside = axiom_opaque();
  limit = axioms_theorem_limit();
  check(_set_thm(outside, g, Y, Y, limit + 10), "theorem outside the declaration prefix");
  check(axioms_definition(outside) == NO_DEFINITION && axiom_define(g, Y, Y) != outside,
        "memoization ignores facts beyond its reserved prefix");
  check(_set_thm(outside, g, X, X, 0) && definition_find(outside, limit) == 0,
        "shared selector recognizes a definition in slot zero");
  check(axioms_definition(outside)==0 && axiom_define(g,X,X)==outside,
        "declaration lookup and interning include theorem zero");
  check(definition_find(X, limit) == NO_DEFINITION && definition_find(Y, limit) == NO_DEFINITION,
        "built-in projections never have definitions");
  puts("Definition scanning, first-equation selection, sharing, and prefix bounds checked.");
}

int main(int argc, char **argv) {
  check(init(), "kernel initialization");
  if (argc == 2 && !strcmp(argv[1], "memoization")) { memoization(); return 0; }
  axioms_declare();
  if (argc > 1) {
    if (!strcmp(argv[1], "repeat")) { axioms_declare(); return 0; }
    Theorem t;
    if (!strcmp(argv[1], "overwrite-axiom")) t = equality_axioms.reflexive;
    else if (!strcmp(argv[1], "overwrite-definition")) t = axioms_definition(boolean.False);
    else if (!strcmp(argv[1], "overwrite-derived")) {
      t = axiom_reserve(1);
      check(rule_refl(boolean.True, t), "fill reserved slot with a kernel derivation");
    } else { fputs("Unknown test case\n", stderr); return EXIT_FAILURE; }
    /* Must reject all occupied slots without tracking how they were filled. */
    axiom_assume_at(boolean.True, equality_axioms.Eq, X, X, t);
    return 0;
  }
  check(boolean.not_unary == 0 && conditional.diagonal == 0 && quantifiers.choice_unary == 0,
        "derived laws are not admitted");
  check(boolean.false_constant == 0, "no slot reserved for a derived law");
  expect(boolean.false_no_x, boolean.False, boolean.False, Y, Y);
  expect(0, X, boolean.Not, boolean.Not, boolean.Not);
  expect(equality_axioms.reflexive, boolean.True, equality_axioms.Eq, X, X);
  expect(equality_axioms.proposition, equality_axioms.Eq, conditional.RoundBool,
         equality_axioms.Eq, equality_axioms.Eq);
  for (Symbol s = 2; s <= get_last_const(); ++s) {
    Theorem definition = axioms_definition(s);
    if (definition == NO_DEFINITION) continue;
    ThmBody h = *get_thm(definition);
    check(h.out == s && h.f < s && h.x < s && h.y < s, "fresh conservative definition");
  }
  /* Reserved destinations beyond kernel capacity are also empty and usable. */
  Theorem capacity = get_thm_limit();
  Theorem t = axiom_reserve(capacity + 1) + capacity;
  axiom_assume_at(boolean.True, equality_axioms.Eq, X, X, t);
  expect(t, boolean.True, equality_axioms.Eq, X, X);
  puts("Kernel-only declarations, reserved slots, and conservative definitions checked.");
  return 0;
}
