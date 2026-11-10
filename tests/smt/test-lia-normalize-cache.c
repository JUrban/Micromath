#include "smt/lia-normalize.h"
#include "prover/core/state.h"
#include "prover/core/setup.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/logic/eq.h"
#include "definitions/numerals.h"
#include <assert.h>
#include <inttypes.h>
#include <stdlib.h>

static void exact(Theorem t,Symbol a,Symbol b) {
  ThmBody h=*get_thm(t);assert(h.out==a && h.f==b && h.x==X && h.y==Y);
}
int main(int argc,char **argv) {
  assert(argc==4 || argc==5);TheoremMetadata metadata={0};FILE *f=fopen(argv[1],"rb");assert(f);
  assert(prover_state_load(f,&metadata,AXIOMS_FINITARY));fclose(f);
  DefinitionState *s=prover_definitions_begin(&metadata);lia_encoding_begin(s,&metadata);lra_encoding_import();
  Symbol x=lra_variable(lra_find_variable("x")-1).s,y=lra_variable(lra_find_variable("y")-1).s;
  Symbol add=require_integer_add(s),mul=require_integer_mul(s),neg=require_integer_neg(s);
  Symbol a=term(add,term(add,x,y),unary(neg,y)),b=x;
  /* Raw replay checks every intermediate equality. Keep the final challenge
   * independent of the cache keys, so it cannot accidentally root them. */
  Symbol challenge=definition_fresh(s,X,boolean.True,boolean.True);metadata.roles.challenge=challenge;
  TheoryRoots *roots=theory_roots(&challenge,1);
  f=fopen(argv[2],"wb");assert(f && dump_theorem_snapshot_metadata(f,&metadata));fclose(f);
  f=fopen(argv[3],"wb");assert(f && record_proof_begin_raw(f));axioms_prove_metadata();
  proof_cache_begin(4096);proof_recipes_begin_standard(512,true);LiaNormalizer *n=lia_normalizer_begin(s);
  assert(n->equalities);ScratchMark mark=theory_scratch_mark();uint64_t start=record_proof_input_steps();
  exact(lia_equal(n,a,b),a,b);uint64_t cold=record_proof_input_steps()-start;
  assert(n->equality_builds==1);theory_scratch_reset(mark);
  /* The cache is now the only live proof of the equality. */
  theory_collect_definitions(true);start=record_proof_input_steps();Theorem held=lia_equal(n,a,b);
  uint64_t warm=record_proof_input_steps()-start;exact(held,a,b);
  assert(n->equality_hits==1 && warm<cold && warm<=8);
  /* Eviction must preserve an unretained result in the caller's scratch
   * scope, and retained cache keys must survive intervening collections. */
  for (size_t i=0;i<LIA_EQUALITY_CACHE_CAPACITY+4;++i) {
    ScratchMark local=theory_scratch_mark();Symbol k=definition_numeral_u64(s,i+2),v=term(mul,k,x);
    Symbol expression=term(add,term(add,v,y),unary(neg,y));exact(lia_equal(n,expression,v),expression,v);
    theory_scratch_reset(local);if (i%8==0) theory_collect_definitions(true);
  }
  assert(n->equality_count==LIA_EQUALITY_CACHE_CAPACITY && n->equality_evictions>0);
  exact(held,a,b);exact(proof_symm(held),b,a);
  uint64_t builds=n->equality_builds;exact(lia_equal(n,a,b),a,b);assert(n->equality_builds==builds+1);
  uint64_t hits=n->equality_hits;exact(lia_equal(n,a,b),a,b);assert(n->equality_hits==hits+1);
  if (argc==5) { lia_equal(n,a,term(add,b,boolean.True));abort(); }
  /* Comparison conversions are unconditional and survive scratch resets,
   * collection and growth of their shared table. Keep the direction used
   * directly by guarded substitution, not a proof reversed on each hit. */
  Symbol lt=require_integer_less(s),le=require_integer_le(s);
  Symbol strict=term(lt,x,y),discrete=term(le,term(add,x,boolean.True),y);
  ScratchMark local=theory_scratch_mark();
  exact(lia_discrete_equal(n,x,y),discrete,strict);theory_scratch_reset(local);
  theory_collect_definitions(true);start=record_proof_input_steps();
  Theorem conversion=lia_discrete_equal(n,x,y);exact(conversion,discrete,strict);
  assert(record_proof_input_steps()==start);
  for (size_t i=0;i<80;++i) {
    local=theory_scratch_mark();Symbol k=definition_numeral_u64(s,i+2),v=term(add,k,x);
    exact(lia_discrete_equal(n,v,y),term(le,term(add,v,boolean.True),y),term(lt,v,y));
    theory_scratch_reset(local);if (i%8==0) theory_collect_definitions(true);
  }
  assert(n->comparison_count>=81);exact(conversion,discrete,strict);
  Symbol x1=term(add,x,boolean.True),y1=term(add,y,boolean.True);
  exact(lia_compare_equal(n,x,y,x1,y1),term(le,x,y),term(le,x1,y1));
  assert(lia_discrete_equal(n,x,y)==conversion);
  lia_normalizer_end(n);theory_collect_definitions(true);exact(held,a,b);
  exact(proof_symm(held),b,a);
  proof_symm(proof_equation(theory_node(challenge).definition));
  assert(record_proof_end());fclose(f);
  theory_roots_end(roots);
  fprintf(stderr,"LIA equality cache: %" PRIu64 " cold / %" PRIu64 " hit steps; eviction, collection and result lifetime checked\n",cold,warm);
  return 0;
}
