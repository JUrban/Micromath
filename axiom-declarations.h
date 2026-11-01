#ifndef AXIOM_DECLARATIONS_H
#define AXIOM_DECLARATIONS_H
/* Kernel-only declaration helpers used by every fragment in axioms.c.
 * No theory allocator or proving dependencies. */
#include "symbols.h"
void axiom_declarations_begin(void);
void axiom_setup_require(bool ok, const char *what);
Theorem axiom_reserve(size_t count);
Symbol axiom_opaque(void);
Symbol axiom_define(Symbol f, Symbol x, Symbol y);
Symbol axiom_define_unary(Symbol f, Symbol x);
/* Always allocate a fresh symbol, even for aliases or duplicate bodies. */
Symbol axiom_fresh_definition(Symbol f, Symbol x, Symbol y);
void axiom_assume_at(Symbol out, Symbol f, Symbol x, Symbol y, Theorem t);
Theorem axiom_assume(Symbol out, Symbol f, Symbol x, Symbol y);
/* Slots [1, axioms_theorem_limit()) belong to the declarations, including
 * slots reserved for later derivations. Recover the first definition in
 * this prefix, or 0 if absent; no separate definition table is retained. */
Theorem axioms_definition(Symbol symbol);
Theorem axioms_theorem_limit(void);
#endif
