#include <stdlib.h>
#include "finitary.h"
#include "axiom-declarations.h"
#include "axioms.h"

bool four_color_audit_combinatorial_challenge(FILE *input) {
  if (!input || !init()) return false;
  axioms_declare_fragment(AXIOMS_FINITARY);
  TheoremMetadata expected = {.roles = {boolean.True, boolean.False, 0}};
  size_t count;
  const AxiomIdentifier *ids = axiom_identifiers(&count);
  for (size_t i = 0; i < count; ++i) {
    bool added = ids[i].theorem
      ? theorem_metadata_add_theorem_id(&expected, ids[i].key, ids[i].value)
      : theorem_metadata_add_symbol_id(&expected, ids[i].key, ids[i].value);
    definitions_require(added, "canonical finitary axiom identifier");
  }
  DefinitionState *s = definitions_begin(&expected, NULL);
  const DefinitionChallenge *c = four_color_finitary_challenge("four-color-combinatorial");
  definition_challenge(s, definition_require(s, &c->recipe));
  definitions_end(s);
  Symbol last = get_last_const();
  Theorem slots = get_thm_used_space();
  ThmBody *bodies = calloc(slots, sizeof(*bodies));
  definitions_require(bodies != NULL, "canonical finitary theorem inventory");
  for (Theorem t = 0; t < slots; ++t) bodies[t] = *get_thm(t);

  TheoremMetadata actual = {0};
  bool ok = load_theorem_snapshot(input, &actual) && fgetc(input) == EOF && !ferror(input)
    && get_last_const() == last && get_thm_used_space() == slots
    && actual.roles.truth == expected.roles.truth && actual.roles.falsity == expected.roles.falsity
    && actual.roles.challenge == expected.roles.challenge
    && actual.theorem_id_count == expected.theorem_id_count
    && actual.symbol_id_count == expected.symbol_id_count;
  for (Theorem t = 0; ok && t < slots; ++t) {
    ThmBody h = *get_thm(t), want = bodies[t];
    ok = h.out == want.out && h.f == want.f && h.x == want.x && h.y == want.y;
  }
  for (size_t i = 0; ok && i < expected.theorem_id_count; ++i) {
    TheoremIdentifier id = expected.theorem_ids[i];
    Theorem t;
    ok = theorem_metadata_theorem_id(&actual, id.key, &t) && t == id.value;
  }
  for (size_t i = 0; ok && i < expected.symbol_id_count; ++i) {
    TheoremIdentifier id = expected.symbol_ids[i];
    Symbol value;
    ok = theorem_metadata_symbol_id(&actual, id.key, &value) && value == id.value;
  }
  free(bodies);
  free_theorem_metadata(&actual);
  free_theorem_metadata(&expected);
  return ok;
}
