#include <assert.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include "definitions/numerals.h"
#include "prover/rationals/calculation.h"
#include "prover/core/state.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/constants.h"
#include "prover/core/recipes.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/eq.h"
static Symbol integer(DefinitionState *s,const char *str) {
  bool negative=*str=='-';Symbol n=definition_numeral(s,str+negative);
  return negative && n!=definition_symbol(s,"bool.False")?definition_unary(s,require_integer_neg(s),n):n;
}
static Symbol value(DefinitionState *s,RationalNumber v) {
  if (v.numerator==definition_symbol(s,"bool.False") || v.denominator==definition_symbol(s,"bool.True")) return v.numerator;
  return definition_term(s,require_rational_div(s),v.numerator,v.denominator);
}
int main(int argc,char **argv) {
  assert(argc>=6);bool build=!strcmp(argv[1],"build"),mul=!strcmp(argv[5],"mul"),div=!strcmp(argv[5],"div"),neg=!strcmp(argv[5],"neg"),cache=true;
  const char *save=NULL;
  for (int i=6;i<argc;++i) {
    if (!strcmp(argv[i],"--no-cache")) cache=false;
    else { assert(!strcmp(argv[i],"--save") && i+1<argc);save=argv[++i]; }
  }
  FILE *in=fopen(argv[2],"rb");assert(in);TheoremMetadata metadata={0};
  assert(build?load_theorem_snapshot(in,&metadata):prover_state_load(in,&metadata,AXIOMS_FINITARY));assert(!fclose(in));
  if (!build && save) lemma_store_begin(&metadata,true);
  DefinitionState *s=build?definitions_begin(&metadata,NULL):prover_definitions_begin(&metadata);
  FILE *out=fopen(argv[4],"wb");assert(out);RationalCalculator *calculator=NULL;
  if (!build) {
    assert(record_proof_begin(out));proof_cache_begin(4096);proof_cache_identities(32768);
    proof_constants_begin(64);proof_recipes_begin_standard(256,true);
    calculator=rational_calculator_begin(s);
    rational_calculator_cache_small(calculator,cache);
  }
  Symbol one=definition_symbol(s,"bool.True"),eq=definition_symbol(s,"eq.Eq"),and=definition_symbol(s,"bool.And");
  Symbol op=neg?require_rational_neg(s):div?require_rational_div(s):mul?require_rational_mul(s):require_rational_add(s),body=one;
  Theorem result=build?0:proof_refl(one);
  in=fopen(argv[3],"r");assert(in);char n[3][256],d[3][256];size_t count=0;
  while (fscanf(in,"%255s %255s %255s %255s %255s %255s",n[0],d[0],n[1],d[1],n[2],d[2])==6) {
    RationalNumber a[3];for (unsigned i=0;i<3;++i) a[i]=(RationalNumber){integer(s,n[i]),definition_numeral(s,d[i])};
    Symbol x=value(s,a[0]),y=value(s,a[1]),z=value(s,a[2]),expression=definition_term(s,op,x,neg?x:y);
    Symbol statement=definition_term(s,eq,expression,z);body=definition_term(s,and,statement,body);
    if (!build) {
      RationalNumber calculated;
      Theorem t=neg?rational_calculate_negate(calculator,a[0],&calculated):div?rational_calculate_div(calculator,a[0],a[1],&calculated):
        mul?rational_calculate_mul(calculator,a[0],a[1],&calculated):rational_calculate_add(calculator,a[0],a[1],&calculated);
      if (get_thm(t)->out!=expression || get_thm(t)->f!=z) fprintf(stderr,"case %zu: unexpected result\n",count);
      assert(get_thm(t)->out==expression && get_thm(t)->f==z);
      assert(calculated.numerator==a[2].numerator && calculated.denominator==a[2].denominator);
      result=proof_trans(proof_symm(bool_and_idempotent(one)),proof_congruence(and,proof_equation(eq_introduce(t)),result));
    }
    ++count;
  }
  assert(feof(in));assert(!fclose(in));
  if (build) {
    Symbol challenge=definition_fresh(s,X,body,body);metadata.roles.challenge=0;
    assert(theorem_metadata_set_role(&metadata,"challenge",challenge));
    assert(dump_theorem_snapshot_metadata(out,&metadata));
  } else {
    result=proof_trans(result,proof_symm(proof_equation(theory_node(metadata.roles.challenge).definition)));
    Theorem final=theory_scratch_reserve(4);
    assert(rule_proj1(X,Y,final) && rule_proj2(X,Y,final+1) && rule_refl(one,final+2));
    assert(rule_substitute1(result,final,final+1,final+2,final+3));
    assert(record_proof_end());
    fprintf(stderr,"%zu calculations: %" PRIu64 " exported / %" PRIu64 " generated steps\n",count,record_proof_steps(),record_proof_input_steps());
    RationalCalculationStats stats=rational_calculator_stats(calculator);
    fprintf(stderr,"cache requests=%" PRIu64 " hits=%" PRIu64 " builds=%" PRIu64 " loaded=%" PRIu64 " entries=%zu full=%" PRIu64 "\n",
      stats.requests,stats.hits,stats.builds,stats.loaded,stats.entries,stats.full);
    rational_calculator_end(calculator);proof_recipes_end();proof_constants_end();proof_cache_end();
  }
  assert(!fclose(out));
  if (!build && save) {
    out=fopen(save,"wb");assert(out);ProverStateStats stats;
    assert(prover_state_save(out,&metadata,&stats));assert(!fclose(out));
  }
  definitions_end(s);free_theorem_metadata(&metadata);return 0;
}
