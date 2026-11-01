#include <stdio.h>
#include <stdlib.h>
#include "axiom-declarations.h"
#include "definitions.h"

/* Only slot allocation and the one-time initialization guard are stateful.
 * Symbols and their defining equations are read directly from the kernel. */
static Theorem next_theorem = 1;
static bool declared;

void axiom_setup_require(bool ok, const char *what) {
  if (!ok) { fprintf(stderr, "Axiom setup failure: %s\n", what); exit(EXIT_FAILURE); }
}

Theorem axiom_reserve(size_t count) {
  axiom_setup_require(count && count <= UINT64_MAX - next_theorem, "theorem capacity");
  Theorem first = next_theorem;
  next_theorem += count;
  return first;
}

Symbol axiom_opaque(void) {
  Symbol s = new_node_opaque();
  axiom_setup_require(s != 0, "opaque symbol");
  return s;
}

Symbol axiom_fresh_definition(Symbol f, Symbol x, Symbol y) {
  Symbol last = get_last_const();
  axiom_setup_require(f <= last && x <= last && y <= last, "definition symbols");
  Theorem t = axiom_reserve(1);
  Symbol s = new_node_def(f, x, y, t);
  axiom_setup_require(s != 0, "definition");
  return s;
}

Symbol axiom_define(Symbol f, Symbol x, Symbol y) {
  Symbol last = get_last_const();
  axiom_setup_require(f <= last && x <= last && y <= last, "definition symbols");
  /* Exactly the three kernel projection/reflexivity identities. No
   * constant or unary metadata, and no axiom-based simplification. */
  if (f == X) return x;
  if (f == Y) return y;
  if (x == X && y == Y) return f;
  for (Theorem t = 1; t < next_theorem; ++t) {
    ThmBody h = *get_thm(t);
    if (h.out <= last && h.f == f && h.x == x && h.y == y &&
        definition_candidate(h) && definition_find(h.out, next_theorem) == t) return h.out;
  }
  return axiom_fresh_definition(f, x, y);
}

void axiom_assume_at(Symbol out, Symbol f, Symbol x, Symbol y, Theorem t) {
  Symbol last = get_last_const();
  axiom_setup_require(out <= last && f <= last && x <= last && y <= last,
          "axiom symbols");
  axiom_setup_require(t && t < next_theorem, "axiom destination/count");
  const ThmBody *previous = get_thm(t);
  axiom_setup_require(!previous->out && !previous->f && !previous->x && !previous->y,
                      "axiom destination must be empty");
  axiom_setup_require(_set_thm(out, f, x, y, t), "axiom");
}

Theorem axiom_assume(Symbol out, Symbol f, Symbol x, Symbol y) {
  Theorem t = axiom_reserve(1);
  axiom_assume_at(out, f, x, y, t);
  return t;
}

Theorem axioms_theorem_limit(void) { return next_theorem; }
Theorem axioms_definition(Symbol s) {
  Theorem t = definition_find(s, next_theorem);
  /* Declaration slots start at 1; the prover uses 0 for opaque symbols. */
  return t == NO_DEFINITION ? 0 : t;
}

Symbol axiom_define_unary(Symbol f, Symbol x) { return axiom_define(f, x, x); }

void axiom_declarations_begin(void) {
  axiom_setup_require(!declared, "declarations may only be initialized once");
  declared = true;
}
