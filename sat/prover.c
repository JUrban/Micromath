#include <stdlib.h>
#include <string.h>
#include "axioms.h"
#include "axiom-declarations.h"
#include "theory.h"
#include "prover.h"

void sat_prover_load(const char *path, SatClauses *s) {
  /* Obtain handles, then discard all locally declared facts on load. */
  theory_require(init(), "initialize expected axiom layout");
  axioms_declare_fragment(AXIOMS_BOOL);
  Symbol base_last = get_last_const();
  Theorem prefix = axioms_theorem_limit();
  ThmBody *expected = malloc(prefix * sizeof(*expected));
  theory_require(expected != NULL, "remember axiom layout");
  for (Theorem t = 0; t < prefix; ++t) expected[t] = *get_thm(t);
  if (!sat_clauses_load(path, s)) exit(EXIT_FAILURE);
  Theorem loaded = get_thm_used_space();
  theory_require(loaded >= prefix && s->last_symbol >= base_last, "SAT axiom prefix");
  for (Theorem t = 0; t < prefix; ++t)
    theory_require(!memcmp(&expected[t], get_thm(t), sizeof(*expected)), "matching SAT axiom layout");
  free(expected);
  const char **names = calloc((size_t)s->last_symbol + 1, sizeof(*names));
  theory_require(names != NULL, "SAT name index");
  for (size_t i = 0; i < s->metadata.name_count; ++i) names[s->metadata.names[i].symbol] = s->metadata.names[i].name;
  theory_import_begin(loaded);
  for (Symbol symbol = 2; symbol <= s->last_symbol; ++symbol) {
    Theorem definition = symbol <= base_last ? axioms_definition(symbol) : s->definitions[symbol];
    /* Extensions may include opaque symbols. They are imported without
     * metadata or assumptions beyond the loaded snapshot and are not used by
     * SAT proofs. Only the fixed Boolean prefix is required to match. */
    theory_import_node(symbol, names[symbol], definition);
  }
  free(names);
}
