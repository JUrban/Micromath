#include "smt/lra-normalize.h"
#include "prover/core/state.h"
#include "prover/core/setup.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/logic/eq.h"
#include <assert.h>
#include <inttypes.h>
#include <stdlib.h>
int main(int argc,char **argv) {
  assert(argc==5);TheoremMetadata m={0};FILE *in=fopen(argv[1],"rb");assert(in);
  assert(prover_state_load(in,&m,AXIOMS_FINITARY));assert(!fclose(in));
  DefinitionState *s=prover_definitions_begin(&m);lra_encoding_begin(s,&m);lra_encoding_import();
  in=fopen(argv[2],"r");assert(in);LraExpr *forms=lra_read(in,argv[2]);assert(!fclose(in));
  Symbol *expressions=calloc(forms->n,sizeof(*expressions)),*expected=calloc(forms->n,sizeof(*expected));assert(expressions && expected);
  Symbol body=boolean.True;
  for (size_t i=0;i<forms->n;++i) {
    assert(forms->items[i]->n==2);expressions[i]=lra_compile(forms->items[i]->items[0]).s;expected[i]=lra_compile(forms->items[i]->items[1]).s;
    body=term(boolean.And,body,eq_value(expressions[i],expected[i]));
  }
  Symbol challenge=definition_fresh(s,X,body,body);m.roles.challenge=challenge;
  FILE *out=fopen(argv[3],"wb");assert(out);assert(dump_theorem_snapshot_metadata(out,&m));assert(!fclose(out));
  out=fopen(argv[4],"wb");assert(out);assert(record_proof_begin(out));axioms_prove_metadata();
  proof_cache_begin(4096);proof_recipes_begin_standard(512,true);LraNormalizer *normal=lra_normalizer_begin(s);
  Theorem result=proof_refl(boolean.True);
  for (size_t i=0;i<forms->n;++i) {
    uint64_t start=record_proof_input_steps();ScratchMark mark=theory_scratch_mark();RationalNumber coefficient;
    Theorem separated=lra_linear_constant_expression(normal,expressions[i]);
    Theorem evaluated=lra_linear_constant(normal,get_thm(separated)->f,&coefficient);
    Theorem t=proof_trans(separated,evaluated);
    if (get_thm(t)->out!=expressions[i] || get_thm(t)->f!=expected[i]) print_thm(t);
    assert(get_thm(t)->out==expressions[i] && get_thm(t)->f==expected[i]);
    result=proof_trans(proof_symm(bool_and_idempotent(boolean.True)),proof_congruence(boolean.And,result,proof_equation(eq_introduce(t))));
    result=theory_scratch_return(mark,result);
    fprintf(stderr,"normalization %zu: %" PRIu64 " generated steps\n",i+1,record_proof_input_steps()-start);
  }
  result=proof_trans(result,proof_symm(proof_equation(theory_node(challenge).definition)));
  Theorem final=theory_scratch_reserve(4);
  assert(rule_proj1(X,Y,final) && rule_proj2(X,Y,final+1) && rule_refl(boolean.True,final+2));
  assert(rule_substitute1(result,final,final+1,final+2,final+3));assert(record_proof_end());assert(!fclose(out));
  fprintf(stderr,"%zu normalizations: %" PRIu64 " exported / %" PRIu64 " generated steps\n",forms->n,record_proof_steps(),record_proof_input_steps());
  lra_normalizer_end(normal);proof_recipes_end();proof_cache_end();lra_encoding_end();lra_expr_free(forms);free(expressions);free(expected);definitions_end(s);free_theorem_metadata(&m);return 0;
}
