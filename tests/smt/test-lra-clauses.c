#include "smt/lra-boolean.h"
#include "prover/core/state.h"
#include "prover/core/setup.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/logic/meet.h"
#include <assert.h>
#include <inttypes.h>
#include <stdlib.h>
int main(int argc,char **argv) {
  assert(argc==4);TheoremMetadata m={0};FILE *in=fopen(argv[1],"rb");assert(in);
  assert(prover_state_load(in,&m,AXIOMS_FINITARY));assert(!fclose(in));
  DefinitionState *s=prover_definitions_begin(&m);lra_encoding_begin(s,&m);lra_encoding_import();
  Symbol body=boolean.True;
  for (size_t i=0;i<lra_clause_count();++i) {
    LraClause cl=lra_clause(i);Symbol fact=cl.global?cl.s:term(boolean.Impl,lra_assertions(),cl.s);
    assert(cl.global || cl.s==cl.source);
    body=term(boolean.And,body,fact);
  }
  Symbol challenge=definition_fresh(s,X,body,body);m.roles.challenge=challenge;
  FILE *out=fopen(argv[2],"wb");assert(out);assert(dump_theorem_snapshot_metadata(out,&m));assert(!fclose(out));
  out=fopen(argv[3],"wb");assert(out);assert(record_proof_begin(out));
  axioms_prove_equality_metadata();proof_cache_begin(4096);proof_recipes_begin_standard(getenv("LRA_TEST_TINY_CACHE")?1:256,true);lra_boolean_proofs_begin(s);
  Theorem result=proof_refl(boolean.True);
  for (size_t i=0;i<lra_clause_count();++i) {
    ScratchMark mark=theory_scratch_mark();Theorem t=lra_prove_boolean_clause(i);LraClause cl=lra_clause(i);
    if (!cl.global) t=bool_implies_intro(lra_assertions(),cl.s,proof_symm(proof_equation(t)));
    result=proof_trans(proof_symm(bool_and_idempotent(boolean.True)),proof_congruence(boolean.And,result,proof_equation(t)));
    result=theory_scratch_return(mark,result);
  }
  result=proof_trans(result,proof_symm(proof_equation(theory_node(challenge).definition)));
  Theorem final=theory_scratch_reserve(4);
  assert(rule_proj1(X,Y,final) && rule_proj2(X,Y,final+1) && rule_refl(boolean.True,final+2));
  assert(rule_substitute1(result,final,final+1,final+2,final+3));assert(record_proof_end());assert(!fclose(out));
  fprintf(stderr,"%zu clauses: %" PRIu64 " exported / %" PRIu64 " generated steps\n",lra_clause_count(),record_proof_steps(),record_proof_input_steps());
  lra_boolean_proofs_end();proof_recipes_end();proof_cache_end();lra_encoding_end();definitions_end(s);free_theorem_metadata(&m);return 0;
}
