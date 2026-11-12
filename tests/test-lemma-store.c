#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include "prover/core/load-axioms.h"
#include "prover/core/lemma-store.h"
#include "prover/core/setup.h"
#include "prover/logic/bool.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"

static bool may_build;
static Theorem library_associative(Symbol a,Symbol b,Symbol c) {
  return bool_or_associative(a,b,c);
}
static Theorem checked_recipe(Symbol a, Symbol b, Symbol c) {
  (void)c;
  theory_require(may_build,"persisted recipe callback must not run");
  return bool_or_commutative(a,b);
}
static Theorem fill_cache(Symbol a, Symbol b, Symbol c) {
  (void)b; (void)c; return proof_refl(a);
}
static Theorem dependency(void *data) {
  (void)data;
  theory_require(may_build,"persisted named lemma callback must not run");
  return proof_refl(boolean.True);
}
static Theorem named(void *data) {
  (void)data;
  theory_require(may_build,"persisted named lemma callback must not run");
  return lemma_require("test.dependency.v1",(ThmBody){boolean.True,boolean.True,X,Y},dependency,NULL);
}
static Theorem cycle(void *data) {
  return lemma_require("test.cycle.v1",(ThmBody){X,X,X,Y},cycle,data);
}
static Theorem shared_dependency(void *data) {
  (void)data;
  theory_require(may_build,"saved dependency must bypass callback");
  return lemma_require("test.dependency.v1",(ThmBody){boolean.True,boolean.True,X,Y},dependency,NULL);
}
static Theorem many_dependencies(void *data) {
  (void)data;
  theory_require(may_build,"saved dependency family must bypass callback");
  Theorem t=0;
  /* Grow the hash table while the outer recipe is still being built. */
  for (unsigned i=0;i<4096;++i) {
    char key[80]; snprintf(key,sizeof(key),"test.family.%u",i);
    t=lemma_require(key,(ThmBody){boolean.True,boolean.True,X,Y},shared_dependency,NULL);
  }
  return t;
}
/* Two separate processes exercise persistent lookup, not a surviving C cache.
 * Recorded import only copies slot zero when it is explicitly referenced. */
int main(int argc, char **argv) {
  if (argc!=4) return 1;
  bool saving=!strcmp(argv[1],"save");
  may_build=saving;
  FILE *in=fopen(argv[2],"rb"); TheoremMetadata metadata={0};
  theory_require(in && load_theorem_snapshot(in,&metadata) && !fclose(in),"load test state");
  FILE *trace=tmpfile(); theory_require(trace && record_proof_begin(trace),"record state reuse");
  bool universe=!strncmp(argv[1],"universe:",9);
  prover_load_axioms(&metadata,universe ? AXIOMS_FINITARY : AXIOMS_BOOL);
  if (universe) prover_load_universes(argv[1]+9);
  uint64_t import_steps=record_proof_input_steps();
  theory_require(import_steps==0 || import_steps==4 || import_steps==8,
                 "axiom lookup only relocates theorem zero (or a constant pair)");
  if (universe) {
    theory_require(rule_refl(X,theory_scratch_reserve(1)),"finish zero-operation import test");
    theory_require(record_proof_end() && !fclose(trace),"finish universe test");
    lemma_store_end(); free_theorem_metadata(&metadata); return 0;
  }
  lemma_store_begin(&metadata,saving);
  axioms_prove_bool_metadata();
  uint64_t preparation=record_proof_input_steps()-import_steps;
  if (!saving) theory_require(preparation==0,"saved Boolean metadata needs no rederivation");
  if (!strcmp(argv[1],"bad-statement")) {
    ThmBody wrong={boolean.False,boolean.Not,X,X};
    lemma_store_lookup("lemma.bool.not_unary.v1",&wrong);
    theory_require(false,"expected statement mismatch rejection");
  }
  if (!strcmp(argv[1],"cycle")) cycle(NULL);
  size_t metadata_count=metadata.theorem_id_count;
  Theorem named_result=lemma_require("test.named.v1",(ThmBody){boolean.True,boolean.True,X,Y},named,NULL);
  uint64_t after_named=record_proof_input_steps();
  theory_require(lemma_require("test.named.v1",(ThmBody){boolean.True,boolean.True,X,Y},named,NULL)==named_result &&
                 record_proof_input_steps()==after_named,"named theorem memory hit");
  lemma_require("test.family.v1",(ThmBody){boolean.True,boolean.True,X,Y},many_dependencies,NULL);
  for (unsigned i=4096;i--;) {
    char key[80]; snprintf(key,sizeof(key),"test.family.%u",i);
    theory_require(lemma_require(key,(ThmBody){boolean.True,boolean.True,X,Y},shared_dependency,NULL)==named_result,
                   "shared dependency after hash growth or reload");
  }
  theory_require(record_proof_input_steps()==after_named,"family lookup executes no kernel operations");
  theory_require(lemma_find("test.named.v1",NULL)==named_result &&
                 !lemma_find("test.missing.v1",NULL),"available and missing named lemmas");
  if (saving) {
    lemma_store_begin(&metadata,false);
    size_t before=metadata.theorem_id_count;
    ThmBody expected={boolean.True,boolean.True,X,Y};
    Theorem memory=lemma_require("test.memory-only.v1",expected,dependency,NULL);
    uint64_t calls=record_proof_input_steps();
    theory_require(!lemma_store_lookup("test.memory-only.v1",NULL) &&
                   lemma_find("test.memory-only.v1",&expected)==memory &&
                   record_proof_input_steps()==calls && metadata.theorem_id_count==before,
                   "read-only lookup includes unsaved named lemmas");
    lemma_store_begin(&metadata,true);
  }
  bool disabled=!strcmp(argv[1],"disabled"), full=!strcmp(argv[1],"full");
  if (!disabled) proof_recipes_begin_boolean(full ? 1 : 32);
  if (full) {
    const ProofRecipe filler={.name="test.filler",.arity=1,.equation=true,.derive=fill_cache};
    proof_recipe_template(&filler);
  }
  const ProofRecipe probe={.library=true,.name="test.loaded",.arity=2,.equation=true,.derive=checked_recipe};
  Theorem loaded=proof_recipe_apply(&probe,boolean.Not,boolean.And,Y);
  Symbol lhs=term(boolean.Or,boolean.Not,boolean.And), rhs=term(boolean.Or,boolean.And,boolean.Not);
  ThmBody expected={lhs,rhs,X,Y};
  theory_require(!memcmp(get_thm(loaded),&expected,sizeof(expected)),"persisted recipe normalization");
  const ProofRecipe associativity={.library=true,.name="test.saved-associativity",.arity=3,.equation=true,.derive=library_associative};
  Theorem a=proof_recipe_apply(&associativity,X,Y,boolean.And);
  ThmBody first=*get_thm(a);
  Theorem b=proof_recipe_apply(&associativity,X,Y,boolean.And);
  theory_require(!memcmp(&first,get_thm(b),sizeof(first)),"repeated recipe result");
  Theorem temporary_slot=0;
  if(saving) {
    size_t named_count=metadata.theorem_id_count;
    const ProofRecipe temporary={.name="test.temporary",.arity=1,.equation=true,.derive=fill_cache};
    proof_recipe_apply(&temporary,X,Y,Y);
    temporary_slot=proof_recipe_find(&temporary);
    theory_require(temporary_slot && metadata.theorem_id_count==named_count,
      "ordinary recipe not published while saving");
  }
  ProofRecipeStats stats=proof_recipes_stats();
  theory_require(saving ? stats.builds>0 : stats.builds==(full ? 1u : 0u),"saved recipes bypass derivation");
  if (!saving) theory_require(metadata.theorem_id_count==metadata_count,"lookup does not publish temporary theorems");
  if (!disabled) proof_recipes_end();
  if(temporary_slot)theory_require(!theory_is_reserved(temporary_slot),"temporary recipe slot released");
  /* A persisted template survives cache end and definition collection. */
  theory_collect_definitions(true);
  theory_require(record_proof_end() && !fclose(trace),"finish test recording");
  if (saving) {
    FILE *out=fopen(argv[3],"wb");
    theory_require(out && dump_theorem_snapshot_metadata(out,&metadata) && !fclose(out),"save named library");
  }
  printf("%s: preparation %" PRIu64 ", recipe builds %" PRIu64 ", total %" PRIu64 " kernel steps\n",
         argv[1],preparation,stats.builds,record_proof_input_steps());
  lemma_store_end(); free_theorem_metadata(&metadata);
  return 0;
}
