#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "axiom-declarations.h"
#include "definitions.h"

/* Slots, stable identifier output, and the initialization guard are tracked.
 * Definition bodies are still read directly from the kernel. */
static Theorem next_theorem = 1;
static bool declared;
static const AxiomLookup *lookup;
static AxiomIdentifier *identifiers;
static size_t identifier_count;

void axiom_declarations_lookup(const AxiomLookup *backend) {
  lookup=backend;
}
const AxiomIdentifier *axiom_identifiers(size_t *count) {
  *count=identifier_count; return identifiers;
}
static void identify(const char *key, uint64_t value, bool theorem) {
  for (size_t i=0;i<identifier_count;++i)
    axiom_setup_require(identifiers[i].theorem!=theorem || strcmp(identifiers[i].key,key),"unique axiom identifier");
  axiom_setup_require(identifier_count<SIZE_MAX/sizeof(*identifiers),"identifier capacity");
  AxiomIdentifier *p=realloc(identifiers,(identifier_count+1)*sizeof(*p));
  axiom_setup_require(p!=NULL,"identifier allocation");
  identifiers=p; p[identifier_count++]=(AxiomIdentifier){key,value,theorem};
}
Symbol axiom_named_opaque(const char *key) {
  if (lookup) return lookup->opaque(key);
  Symbol s=axiom_opaque(); identify(key,s,false); return s;
}
Symbol axiom_named_definition(const char *key, Symbol f, Symbol x, Symbol y, bool fresh) {
  if (lookup) return lookup->definition(key,f,x,y);
  Symbol s=fresh ? axiom_fresh_definition(f,x,y) : axiom_define(f,x,y);
  identify(key,s,false); return s;
}
Theorem axiom_named_assume_at(const char *key, Symbol out, Symbol f, Symbol x, Symbol y, Theorem t) {
  if (lookup) return lookup->assumption(key,out,f,x,y);
  axiom_assume_at(out,f,x,y,t); identify(key,t,true); return t;
}
Theorem axiom_named_assume(const char *key, Symbol out, Symbol f, Symbol x, Symbol y) {
  if (lookup) return lookup->assumption(key,out,f,x,y);
  return axiom_named_assume_at(key,out,f,x,y,axiom_reserve(1));
}

void axiom_setup_require(bool ok, const char *what) {
  if (!ok) { fprintf(stderr, "Axiom setup failure: %s\n", what); exit(EXIT_FAILURE); }
}

Theorem axiom_reserve(size_t count) {
  if (lookup) return 0;
  axiom_setup_require(count && count <= UINT64_MAX - next_theorem, "theorem capacity");
  Theorem first = next_theorem;
  next_theorem += count;
  return first;
}

Symbol axiom_opaque(void) {
  axiom_setup_require(!lookup,"opaque symbol requires a stable identifier during lookup");
  Symbol s = new_node_opaque();
  axiom_setup_require(s != 0, "opaque symbol");
  return s;
}

Symbol axiom_fresh_definition(Symbol f, Symbol x, Symbol y) {
  axiom_setup_require(!lookup,"fresh definition requires a stable identifier during lookup");
  Symbol last = get_last_const();
  axiom_setup_require(f <= last && x <= last && y <= last, "definition symbols");
  Theorem t = axiom_reserve(1);
  Symbol s = new_node_def(f, x, y, t);
  axiom_setup_require(s != 0, "definition");
  return s;
}

Symbol axiom_define(Symbol f, Symbol x, Symbol y) {
  if (lookup) return lookup->definition(NULL,f,x,y);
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
  axiom_setup_require(!lookup,"axiom requires a stable identifier during lookup");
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
