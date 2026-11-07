#include "prover/logic/boolean-prover.h"
#include "prover/core/setup.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/core/lemma-store.h"
#include "prover/core/library.h"
#include <stdio.h>
#include <string.h>
static Symbol A(Symbol a,Symbol b) { return term(boolean.And,a,b); }
static Symbol O(Symbol a,Symbol b) { return term(boolean.Or,a,b); }
static Symbol N(Symbol a) { return unary(boolean.Not,a); }
static Symbol I(Symbol a,Symbol b) { return term(boolean.Impl,a,b); }
static unsigned checks;
static void same(Theorem t,Symbol lhs,Symbol rhs) {
  ThmBody expected={lhs,rhs,X,Y};theory_require(t && !memcmp(get_thm(t),&expected,sizeof(expected)),"Boolean prover statement");++checks;
}
int main(void) {
  theory_require(init(),"initialize kernel");axioms_init_bool();
  theory_require(!conditional.Ite && !conditional.RoundBool && !equality_axioms.Eq,"Boolean fragment only");
  Symbol atoms[]={theory_opaque("a"),theory_opaque("b"),theory_opaque("c"),theory_opaque("d")};
  Symbol a=atoms[0],b=atoms[1],c=atoms[2],d=atoms[3];
  Symbol many[82];for (size_t i=0;i<82;++i) many[i]=theory_opaque("irrelevant");
  FILE *snapshot=tmpfile(),*trace=tmpfile();theory_require(snapshot && trace && dump_theorems(snapshot),"Boolean test snapshot");
  theory_require(record_proof_begin_raw(trace),"Boolean test recording");axioms_prove_bool_metadata();
  proof_cache_begin(128);proof_recipes_begin_boolean(128);
  ScratchMark mark=theory_scratch_mark();
  /* Independent truth masks check both positive and negative answers for
   * generated DAGs, including implication, equivalence and XOR. */
  Symbol pool[54]={a,b,c,d,boolean.True,boolean.False};
  unsigned masks[54]={0xaaaa,0xcccc,0xf0f0,0xff00,0xffff,0};uint32_t seed=4751;
  Symbol operators[]={boolean.Not,boolean.And,boolean.Or,boolean.Impl,prover_iff(),prover_xor()};
  for (size_t i=6;i<54;++i) {
    seed=1664525*seed+1013904223;size_t x=seed%i;
    seed=1664525*seed+1013904223;size_t y=seed%i;
    seed=1664525*seed+1013904223;size_t op=seed%6;
    pool[i]=op?term(operators[op],pool[x],pool[y]):N(pool[x]);
    unsigned u=masks[x],v=masks[y];
    masks[i]=(op==0?~u:op==1?u&v:op==2?u|v:op==3?~u|v:op==4?~(u^v):u^v)&0xffff;
    Theorem t;BooleanStatus status=boolean_prove(pool[i],4,atoms,16384,&t);
    theory_require(status==(masks[i]==0xffff?BOOLEAN_PROVED:BOOLEAN_NOT_TAUTOLOGY),"independent truth-mask result");
    if (status==BOOLEAN_PROVED) same(t,boolean.True,pool[i]);else theory_require(!t,"failed search has no proof");
  }
  theory_require(!conditional.Ite && !conditional.RoundBool && !equality_axioms.Eq,"prover remains in Boolean fragment");
  Symbol formulas[]={I(A(a,b),O(a,c)),O(a,N(a)),I(A(I(a,b),I(b,c)),I(a,c)),
    I(O(A(a,b),A(a,N(b))),a),I(a,O(A(a,b),A(a,N(b)))),
    I(A(O(a,b),N(a)),b),I(N(O(a,b)),A(N(a),N(b)))};
  for (size_t i=0;i<sizeof(formulas)/sizeof(*formulas);++i) same(boolean_tautology(formulas[i],4,atoms),boolean.True,formulas[i]);
  same(boolean_equation(A(a,O(b,c)),O(A(a,b),A(a,c)),4,atoms),A(a,O(b,c)),O(A(a,b),A(a,c)));
  same(boolean_tautology(formulas[0],4,atoms),boolean.True,formulas[0]);
  BooleanProverStats before=boolean_prover_stats();
  Symbol renamed[]={d,c,b,a},f=I(A(d,c),O(d,b));same(boolean_tautology(f,4,renamed),boolean.True,f);
  BooleanProverStats after=boolean_prover_stats();theory_require(after.builds==before.builds && after.cache_hits>before.cache_hits,"shape reuse across atom renaming");
  Symbol reordered[]={a,b,c,d};
  same(boolean_tautology(f,4,reordered),boolean.True,f);
  /* The atom boundary is opaque even when its term contains another atom. */
  Symbol overlap[]={a,A(a,b)},dependent=I(overlap[1],O(overlap[1],a));
  same(boolean_tautology(dependent,2,overlap),boolean.True,dependent);
  Symbol long_tail=many[1];for (size_t i=2;i<81;++i) long_tail=A(long_tail,many[i]);
  Symbol short_circuit=I(A(many[0],long_tail),O(many[0],many[81]));
  before=boolean_prover_stats();same(boolean_tautology(short_circuit,82,many),boolean.True,short_circuit);
  after=boolean_prover_stats();theory_require(after.splits-before.splits==1,"irrelevant variables disappear after one split");
  Theorem out=123;
  BooleanStatus rejected=boolean_prove(I(a,b),4,atoms,16384,&out);
  theory_require(rejected==BOOLEAN_NOT_TAUTOLOGY && !out,"non-tautology result");
  theory_require(boolean_prove(formulas[0],4,atoms,1,&out)==BOOLEAN_BUDGET_EXCEEDED && !out,"budget result");
  theory_require(boolean_prove(a,0,NULL,16384,&out)==BOOLEAN_UNSUPPORTED && !out,"unsupported atom result");
  proof_cache_invalidate(PROOF_CACHE_BOOLEAN_SCHEMA);
  theory_require(boolean_prove(formulas[2],4,atoms,24,&out)==BOOLEAN_BUDGET_EXCEEDED && !out,"mid-search exhaustion");
  same(boolean_tautology(formulas[2],4,atoms),boolean.True,formulas[2]);
  Symbol false_schema=I(I(a,b),I(b,a));
  theory_require(boolean_prove(false_schema,4,atoms,16384,&out)==BOOLEAN_NOT_TAUTOLOGY && !out,"repeated-atom pattern distinguishes schemas");
  TheoremMetadata metadata={0};lemma_store_begin(&metadata,true);
  same(boolean_tautology(formulas[0],4,atoms),boolean.True,formulas[0]);
  proof_cache_clear();before=boolean_prover_stats();
  same(boolean_tautology(f,4,renamed),boolean.True,f);after=boolean_prover_stats();
  theory_require(after.builds==before.builds && after.cache_hits>before.cache_hits,"published anonymous schema reuse");
  lemma_store_end();free_theorem_metadata(&metadata);
  BooleanLemma *lemma=NULL;
  theory_require(boolean_lemma_acquire(formulas[0],4,atoms,16384,&lemma)==BOOLEAN_PROVED,"retrieve anonymous lemma");
  theory_scratch_reset(mark);proof_cache_clear();
  mark=theory_scratch_mark();before=boolean_prover_stats();
  same(boolean_lemma_apply(lemma,4,renamed),boolean.True,f);
  after=boolean_prover_stats();theory_require(after.builds==before.builds && after.work==before.work,"retained lemma avoids search and shape traversal");
  boolean_lemma_release(lemma);theory_scratch_reset(mark);
  /* Exact equations can also be retrieved once in the Boolean fragment. */
  theory_require(boolean_equation_acquire(A(a,O(a,b)),a,4,atoms,16384,&lemma)==BOOLEAN_PROVED,"retrieve Boolean equation");
  Theorem applied=boolean_lemma_apply(lemma,4,renamed);boolean_lemma_release(lemma);
  same(applied,A(d,O(d,c)),d);
  theory_require(boolean_lemma_acquire(boolean.True,0,NULL,16384,&lemma)==BOOLEAN_PROVED,"closed schema handle");
  applied=boolean_lemma_apply(lemma,0,NULL);boolean_lemma_release(lemma);same(applied,boolean.True,boolean.True);
  theory_require(boolean_lemma_acquire(formulas[0],4,atoms,16384,&lemma)==BOOLEAN_PROVED,"handle before cache scope ends");
  proof_recipes_end();proof_cache_end();
  applied=boolean_lemma_apply(lemma,4,renamed);boolean_lemma_release(lemma);same(applied,boolean.True,f);
  ThmBody final=*get_thm(proof_refl(a));theory_require(record_proof_end(),"finish Boolean trace");
  rewind(snapshot);rewind(trace);ThmBody last;
  theory_require(load_theorems(snapshot) && proof_stream_replay(trace,&last) && !memcmp(&last,&final,sizeof(final)),"Boolean-only raw replay");
  fclose(snapshot);fclose(trace);
  printf("Boolean fragment: %u shape, search, bounded failure and lifetime checks; raw kernel replay passed.\n",checks);
  return 0;
}
