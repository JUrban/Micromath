#include "setup.h"
#include "axiom-declarations.h"
#include "proving-bool.h"

Theorem axioms_derive_constant(Symbol s, Theorem first, Theorem second) {
  Theorem definition = theory_node(s).definition, laws = theory_reserve(2);
  for (unsigned i = 0; i < 2; ++i)
    theory_require(rule_substitute2(definition, first + i, second + i, definition, laws + i),
                   "derived constant");
  theory_constant(s, laws);
  return laws;
}

void axioms_prove_bool_metadata(void) {
  ScratchMark mark = theory_scratch_mark();
  BoolAxioms *b = &boolean;
  Theorem projection = theory_scratch_reserve(1);
  b->not_unary = theory_reserve(1);
  /* Involution is X=N(N,N). Substitute (N,N) into it, using that same
   * theorem for both inner applications: N=N(X,X). No new symbol. */
  theory_require(rule_proj1(b->Not, b->Not, projection), "involution projection");
  theory_require(rule_substitute1(b->involution, b->involution, b->involution,
                                 projection, b->not_unary), "unarity from involution");
  theory_unary(b->Not, b->not_unary);
  theory_unary(b->P0, b->p0_unary);
  theory_unary(b->P1, b->p1_unary);

  Theorem false_definition = theory_node(b->False).definition;
  theory_require(rule_proj1(X, X, projection), "false diagonal projection");
  theory_require(rule_substitute2(false_definition, b->not_unary, projection,
                                 false_definition, b->false_constant), "false diagonal from its definition");
  theory_constant(b->False, b->false_constant);
  b->true_constant = axioms_derive_constant(b->True, b->false_constant, b->false_constant);

  Theorem projections = theory_scratch_reserve(2);
  theory_require(rule_proj2(b->Not, X, projections), "complement projection Y");
  theory_require(rule_proj1(b->Not, X, projections + 1), "complement projection X");
  b->complement = theory_reserve(1);
  theory_require(rule_substitute1(b->commutative, projections, projections + 1,
                                 false_definition, b->complement), "complement derivation");
  theory_scratch_reset(mark);
}

void axioms_init_bool(void) {
  axioms_declare_bool();
  theory_import_begin(axioms_theorem_limit());
  for (Symbol s = 2, last = get_last_const(); s <= last; ++s)
    theory_import_node(s, NULL, axioms_definition(s));
  axioms_prove_bool_metadata();
}
