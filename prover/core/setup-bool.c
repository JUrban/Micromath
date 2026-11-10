#include "prover/core/setup.h"
#include <inttypes.h>
#include "axiom-declarations.h"
#include "prover/logic/bool.h"
#include "prover/core/lemma-store.h"

void axioms_copy_theorem(Theorem source, Theorem destination) {
  ThmBody h=*get_thm(source);
  Theorem x=proof_refl(h.x), y=proof_refl(h.y), out=proof_refl(h.out);
  theory_require(rule_substitute1(source,x,y,out,destination),"copy loaded theorem");
}

static void constant_key(char key[96], Symbol s, unsigned axis) {
  snprintf(key,96,"lemma.constant.v1/%" PRIu64 "/%u",s,axis);
}
Theorem axioms_saved_constant(Symbol s) {
  char key[96]; Theorem laws[2];
  for (unsigned i=0;i<2;++i) {
    constant_key(key,s,i);
    ThmBody expected={s,s,i,i};
    laws[i]=lemma_store_lookup(key,&expected);
  }
  if (!laws[0] || !laws[1]) return 0;
  if (laws[1]==laws[0]+1) return laws[0];
  Theorem pair=theory_reserve(2);
  axioms_copy_theorem(laws[0],pair); axioms_copy_theorem(laws[1],pair+1);
  return pair;
}
void axioms_publish_constant(Symbol s, Theorem laws) {
  char key[96];
  for (unsigned i=0;i<2;++i) {
    constant_key(key,s,i); lemma_store_publish(key,laws+i);
  }
}

Theorem axioms_derive_constant(Symbol s, Theorem first, Theorem second) {
  Theorem laws=axioms_saved_constant(s);
  if (laws) { theory_constant(s,laws); return laws; }
  Theorem definition = theory_node(s).definition;
  laws = theory_reserve(2);
  for (unsigned i = 0; i < 2; ++i)
    theory_require(rule_substitute2(definition, first + i, second + i, definition, laws + i),
                   "derived constant");
  axioms_publish_constant(s,laws);
  theory_constant(s, laws);
  return laws;
}

void axioms_prove_bool_metadata(void) {
  ScratchMark mark = theory_scratch_mark();
  BoolAxioms *b = &boolean;
  b->involution=theory_import_theorem(b->involution);
  Theorem projection = theory_scratch_reserve(1);
  ThmBody not_shape={b->Not,b->Not,X,X};
  b->not_unary=lemma_store_lookup("lemma.bool.not_unary.v1",&not_shape);
  if (!b->not_unary) {
    b->not_unary = theory_reserve(1);
    /* Involution is X=N(N,N). Substitute (N,N) into it using the
     * involution itself for both inner applications. */
    theory_require(rule_proj1(b->Not, b->Not, projection), "involution projection");
    theory_require(rule_substitute1(b->involution, b->involution, b->involution,
                                   projection, b->not_unary), "unarity from involution");
    lemma_store_publish("lemma.bool.not_unary.v1",b->not_unary);
  }
  theory_unary(b->Not, b->not_unary);
  theory_unary(b->P0, b->p0_unary);
  theory_unary(b->P1, b->p1_unary);

  Theorem false_definition = theory_node(b->False).definition;
  Theorem saved_false=axioms_saved_constant(b->False);
  if (saved_false) b->false_constant=saved_false;
  else {
    if (!b->false_constant) {
      b->false_constant=theory_reserve(2);
      axioms_copy_theorem(b->false_no_x,b->false_constant+1);
    }
    theory_require(rule_proj1(X, X, projection), "false diagonal projection");
    theory_require(rule_substitute2(false_definition, b->not_unary, projection,
                                   false_definition, b->false_constant), "false diagonal from its definition");
    axioms_publish_constant(b->False,b->false_constant);
  }
  theory_constant(b->False, b->false_constant);
  b->true_constant = axioms_derive_constant(b->True, b->false_constant, b->false_constant);

  ThmBody complement_shape={b->False,b->And,X,b->Not};
  b->complement=lemma_store_lookup("lemma.bool.complement.v1",&complement_shape);
  if (!b->complement) {
    Theorem projections = theory_scratch_reserve(2);
    theory_require(rule_proj2(b->Not, X, projections), "complement projection Y");
    theory_require(rule_proj1(b->Not, X, projections + 1), "complement projection X");
    b->complement = theory_reserve(1);
    theory_require(rule_substitute1(b->commutative, projections, projections + 1,
                                   false_definition, b->complement), "complement derivation");
    lemma_store_publish("lemma.bool.complement.v1",b->complement);
  }
  theory_scratch_reset(mark);
}

void axioms_init_bool(void) {
  axioms_declare_bool();
  theory_import_begin(axioms_theorem_limit());
  for (Symbol s = 2, last = get_last_const(); s <= last; ++s)
    theory_import_node(s, NULL, theory_import_theorem(axioms_definition(s)));
  axioms_prove_bool_metadata();
}
