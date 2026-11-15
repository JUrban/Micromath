#include <assert.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include "definitions/numerals.h"
#include "definitions/arithmetic.h"
#include "prover/arithmetic/numerals.h"
#include "prover/core/state.h"
#include "prover/core/definition-state.h"
#include "prover/core/lemma-store.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/core/constants.h"
#include "prover/core/setup.h"
#include "prover/logic/eq.h"
#include "prover/logic/ite-rewrite.h"

static int decimal_compare(const char *a,const char *b) {
  while (a[0]=='0' && a[1]) ++a;
  while (b[0]=='0' && b[1]) ++b;
  size_t na=strlen(a),nb=strlen(b);
  if (na!=nb) return na<nb?-1:1;
  int cmp=strcmp(a,b);return (cmp>0)-(cmp<0);
}
static Symbol signed_number(DefinitionState *s,const char *text) {
  bool negative=*text=='-';Symbol magnitude=definition_numeral(s,text+negative);
  if (!negative || magnitude==definition_symbol(s,"bool.False")) return magnitude;
  return definition_unary(s,require_integer_neg(s),magnitude);
}

/* The fixture file lists decimal a,b,a+b (or a*b with --mul), independently computed by Python. */
int main(int argc,char **argv) {
  assert(argc>=5);bool build=!strcmp(argv[1],"build"),cache=true,mul=false,share=true,compare=false,signed_values=false;
  const char *save=NULL;
  for (int i=5;i<argc;++i) {
    if (!strcmp(argv[i],"--no-work-cache")) share=false;
    else if (!strcmp(argv[i],"--signed")) signed_values=true;
    else if (!strcmp(argv[i],"--compare")) compare=true;
    else if (!strcmp(argv[i],"--mul")) mul=true;
    else if (!strcmp(argv[i],"--no-small-cache")) cache=false;
    else { assert(!strcmp(argv[i],"--save") && i+1<argc);save=argv[++i]; }
  }
  FILE *in=fopen(argv[2],"rb");assert(in);TheoremMetadata m={0};
  assert(build?load_theorem_snapshot(in,&m):prover_state_load(in,&m,AXIOMS_FINITARY));assert(!fclose(in));
  if (!build && save) lemma_store_begin(&m,true);
  DefinitionState *s=build?definitions_begin(&m,NULL):prover_definitions_begin(&m);
  FILE *out=fopen(argv[4],"wb");assert(out);
  ScratchMark mark=0;NumeralProver *p=NULL;uint64_t library=0,start=0;Theorem result=0;
  if (!build) {
    assert(record_proof_begin(out));
    for (size_t i=0;i<m.name_count;++i) record_proof_preserve_symbol(m.names[i].symbol);
    mark=theory_scratch_mark();proof_cache_begin(4096);proof_cache_identities(32768);
    proof_constants_begin(64);proof_recipes_begin_standard(256,true);conditional_equations_use_ite(true);
    p=numeral_prover_begin(s);numeral_prover_share_work(p,share);numeral_prover_cache_small(p,cache);numeral_prover_prepare(p);
    if (mul) numeral_prover_prepare_mul(p);
    library=record_proof_input_steps();
  }
  Symbol one=definition_symbol(s,"bool.True"),op=mul?require_integer_mul(s):require_integer_add(s),eq=definition_symbol(s,"eq.Eq"),and=definition_symbol(s,"bool.And"),body=one;
  if (!build) result=proof_refl(one);
  FILE *cases=fopen(argv[3],"r");assert(cases);char a[6000],b[6000],c[6000];unsigned count=0;
  start=record_proof_input_steps();
  while (fscanf(cases,"%5999s %5999s %5999s",a,b,c)==3) {
    Symbol x=signed_values?signed_number(s,a):definition_numeral(s,a);
    Symbol y=signed_values?signed_number(s,b):definition_numeral(s,b);
    Symbol z=signed_values?signed_number(s,c):definition_numeral(s,c);
    bool swapped=decimal_compare(a,b)<0;
    Symbol larger=swapped?y:x,smaller=swapped?x:y;
    if (!build && !signed_values) {
      assert(numeral_compare(p,x,y)==decimal_compare(a,b));
      assert(numeral_compare(p,y,x)==-decimal_compare(a,b));
    }
    Symbol sum=definition_term(s,op,x,y),statement=definition_term(s,eq,sum,z);
    body=definition_term(s,and,statement,body);
    if (!build) {
      Theorem t=signed_values?(mul?numeral_prove_signed_mul(p,x,y):numeral_prove_signed_add(p,x,y)):
        (mul?numeral_prove_mul(p,x,y):numeral_prove_add(p,x,y));ThmBody h=*get_thm(t);
      if (h.out!=sum || h.f!=z) fprintf(stderr,"numeral case %s %s: got %" PRIu64 " = %" PRIu64 ", expected %" PRIu64 " = %" PRIu64 "\n",a,b,h.out,h.f,sum,z);
      assert(h.out==sum && h.f==z && h.x==X && h.y==Y);
      if (!signed_values && cache && strlen(a)<=2 && strlen(b)<=2 && strtoul(a,NULL,10)<16 && strtoul(b,NULL,10)<16) {
        uint64_t before=record_proof_input_steps();
        assert((mul?numeral_prove_mul(p,x,y):numeral_prove_add(p,x,y))==t);
        assert(record_proof_input_steps()==before);
      }
      result=proof_trans(proof_symm(bool_and_idempotent(one)),proof_congruence(and,proof_equation(eq_introduce(t)),result));
    }
    if (compare) {
      Symbol min=definition_term(s,require_integer_min(s),x,y),max=definition_term(s,require_integer_max(s),x,y);
      body=definition_term(s,and,definition_term(s,eq,min,smaller),body);
      body=definition_term(s,and,definition_term(s,eq,max,larger),body);
      if (smaller!=larger) body=definition_term(s,and,
        definition_term(s,eq,definition_term(s,require_integer_less(s),smaller,larger),one),body);
      if (!build) {
        Theorem minimum=numeral_prove_min(p,x,y);
        assert(get_thm(minimum)->out==min && get_thm(minimum)->f==smaller);
        result=proof_trans(proof_symm(bool_and_idempotent(one)),proof_congruence(and,proof_equation(eq_introduce(minimum)),result));
        Theorem maximum=numeral_prove_max(p,x,y);
        assert(get_thm(maximum)->out==max && get_thm(maximum)->f==larger);
        result=proof_trans(proof_symm(bool_and_idempotent(one)),proof_congruence(and,proof_equation(eq_introduce(maximum)),result));
        if (smaller!=larger) {
          Theorem strict=numeral_prove_less(p,smaller,larger);
          assert(get_thm(strict)->out==one && get_thm(strict)->f==definition_term(s,require_integer_less(s),smaller,larger));
          result=proof_trans(proof_symm(bool_and_idempotent(one)),proof_congruence(and,proof_equation(eq_introduce(proof_symm(strict))),result));
        }
      }
    }
    ++count;
  }
  assert(feof(cases));assert(!fclose(cases));
  if (build) {
    Symbol challenge=definition_fresh(s,X,body,body);
    assert(theorem_metadata_set_role(&m,"challenge",challenge));
    assert(dump_theorem_snapshot_metadata(out,&m));
  } else {
    uint64_t work=record_proof_input_steps()-start;
    Symbol challenge;assert(theorem_metadata_symbol(&m,"challenge",&challenge));
    result=proof_trans(result,proof_symm(proof_equation(theory_node(challenge).definition)));
    Theorem final=theory_scratch_reserve(4);
    assert(rule_proj1(X,Y,final) && rule_proj2(X,Y,final+1) && rule_refl(one,final+2));
    assert(rule_substitute1(result,final,final+1,final+2,final+3));
    assert(record_proof_end());
    NumeralProofStats stats=numeral_prover_stats(p);
    fprintf(stderr,"cases=%u library=%"PRIu64" work=%"PRIu64" exported=%"PRIu64" generated=%"PRIu64" small_hits=%"PRIu64" small_builds=%"PRIu64"\n",count,library,work,record_proof_steps(),record_proof_input_steps(),stats.small_hits,stats.small_builds);
    fprintf(stderr,"products=%"PRIu64" product_hits=%"PRIu64" product_builds=%"PRIu64" shifts=%"PRIu64"\n",stats.multiplications,stats.product_hits,stats.product_builds,stats.shifts);
    fprintf(stderr,"work_hits=%"PRIu64" work_peak=%"PRIu64"\n",stats.work_hits,stats.work_peak);
    if (signed_values) fprintf(stderr,"signed_requests=%"PRIu64" signed_hits=%"PRIu64" signed_builds=%"PRIu64"\n",stats.signed_requests,stats.signed_hits,stats.signed_builds);
    if (compare) fprintf(stderr,"natural_requests=%"PRIu64" natural_hits=%"PRIu64" order_requests=%"PRIu64" order_hits=%"PRIu64"\n",
      stats.natural_requests,stats.natural_hits,stats.order_requests,stats.order_hits);
    numeral_prover_end(p);proof_recipes_end();proof_constants_end();proof_cache_end();theory_scratch_reset(mark);
    if (save) { FILE *f=fopen(save,"wb");assert(f);assert(prover_state_save(f,&m,NULL));assert(!fclose(f)); }
  }
  assert(!fclose(out));definitions_end(s);if (!build) lemma_store_end();free_theorem_metadata(&m);
  return 0;
}
