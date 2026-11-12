#include "prover/cantor-bernstein/theorem.h"
#include "definitions/cantor-bernstein.h"
#include "prover/core/lemma-store.h"
#include "prover/core/load-axioms.h"
#include "prover/core/setup.h"
#include "prover/cantor-bernstein/functions.h"
#include "prover/cantor-bernstein/preimage.h"

/* Expand the minimal challenge builder's new named operations recursively,
 * proving normalized(s(x,y)) = s(x,y) solely by kernel substitution. */
static Theorem normalize_at(Symbol s, Symbol x, Symbol y) {
  if (prover_foundation_symbol(s)) {
    /* A bare unary operator is a boundary just like its application below.
     * In particular, substituting into ctxLift must preserve ctxLift rather
     * than unfold it into context composition. */
    TheoryNode node=theory_node(s);
    if (s<=Y || node.unary || node.constant || !node.definition || (x==X && y==Y))
      return proof_app(s,x,y);
  }
  ScratchMark mark = theory_scratch_mark();
  Theorem definition = theory_node(s).definition;
  theory_require(definition != 0, "challenge definition");
  ThmBody h = *get_thm(definition);
  Theorem first = normalize_at(h.x,x,y), second = h.x == h.y ? first : normalize_at(h.y,x,y);
  Symbol u=get_thm(first)->out, v=get_thm(second)->out;
  Theorem applied=prover_foundation_symbol(h.f) ? proof_app(h.f,u,v) : normalize_at(h.f,u,v);
  Theorem result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(definition,first,second,applied,result),"challenge normalization");
  return theory_scratch_return(mark,result);
}


typedef struct { Symbol challenge; bool inverse; } Request;
static Theorem build(void *data) {
  const Request *r=data;
  axioms_prove_metadata();
  Theorem normalized=proof_symm(normalize_at(r->challenge,X,Y));
  theory_require(get_thm(normalized)->f==cb_function_statement(X,Y),"matching Cantor-Bernstein statement");
  Theorem proven=r->inverse ? cb_function_theorem(X,Y) : cb_function_preimage(X,Y);
  return proof_trans(proven,proof_symm(normalized));
}
Theorem require_cantor_bernstein_theorem(DefinitionState *definitions, bool inverse) {
  Request r={require_cantor_bernstein(definitions),inverse};
  ThmBody expected={boolean.True,r.challenge,X,Y};
  return lemma_require("theorem.cantor-bernstein.v1",expected,build,&r);
}
