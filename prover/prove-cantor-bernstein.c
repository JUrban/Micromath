#include "cli-file.h"
#include "proof-file.h"
#include <inttypes.h>
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include "prover/core/state.h"
#include "prover/core/setup.h"
#include "prover/core/load-axioms.h"
#include "prover/core/definition-state.h"
#include "prover/cantor-bernstein/theorem.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/core/record.h"
#include "theorem-dump.h"
#include "prover/core/cache.h"
#include "prover/core/profile.h"
#include "prover/core/recipes.h"
#include "prover/core/constants.h"

/* This executable is untrusted. Its only output accepted by the checker is
 * a sequence of successful kernel operations, starting at the loaded dump. */

static bool same_file(const char *a, const char *b) {
  if (!strcmp(a,b)) return true;
  struct stat x,y;
  return !stat(a,&x) && !stat(b,&y) && x.st_dev==y.st_dev && x.st_ino==y.st_ino;
}
static void usage(FILE *out) {
  fputs("Usage: prover/prove-cantor-bernstein CHALLENGE.umd SOLUTION.ump[.zst] [--save-state THEORY.umd] [--raw] [--inverse-proof] [--ite-rewriting | --eq-rewriting] [--no-cache] [--no-recipes] [--no-math-recipes] [--no-constants] [--profile] [--profile-step=N]\n"
        "THEORY.umd retains the library for later proofs and can be used as CHALLENGE.umd.\n",out);
}
int main(int argc, char **argv) {
  if (argc==2 && (!strcmp(argv[1],"-h") || !strcmp(argv[1],"--help"))) { usage(stdout); return 0; }
  const char *save_state=NULL;
  uint64_t sample=0;
  bool raw=false, cached=true, recipes=true, constants=true, mathematical=true, profile=false, inverse=false, ite_rewriting=true, valid=argc>=3;
  for (int i=3;i<argc;++i) {
    if (!strcmp(argv[i],"--save-state")) {
      if (save_state || i+1==argc) { valid=false; break; }
      save_state=argv[++i];
    }
    else if (!strcmp(argv[i],"--raw")) raw=true;
    else if (!strcmp(argv[i],"--inverse-proof")) inverse=true;
    else if (!strcmp(argv[i],"--ite-rewriting")) ite_rewriting=true;
    else if (!strcmp(argv[i],"--eq-rewriting")) ite_rewriting=false;
    else if (!strcmp(argv[i],"--no-cache")) cached=false;
    else if (!strcmp(argv[i],"--profile")) profile=true;
    else if (!strncmp(argv[i],"--profile-step=",15)) {
      char *end; errno=0;
      sample=strtoull(argv[i]+15,&end,10);
      if (errno || !sample || *end || argv[i][15]<'0' || argv[i][15]>'9') valid=false;
      profile=true;
    }
    else if (!strcmp(argv[i],"--no-recipes")) recipes=false;
    else if (!strcmp(argv[i],"--no-constants")) constants=false;
    else if (!strcmp(argv[i],"--no-math-recipes")) mathematical=false;
    else valid=false;
  }
  if (!valid) {
    usage(stderr);
    return EXIT_FAILURE;
  }
  if (save_state && (same_file(save_state,argv[1]) || same_file(save_state,argv[2]))) {
    fputs("Theory state output must differ from the input dump and proof output\n",stderr);
    return EXIT_FAILURE;
  }
  FILE *input = cli_fopen(argv[1],"rb");
  Symbol challenge;
  TheoremMetadata metadata = {0};
  if (!input) return EXIT_FAILURE;
  theory_require(prover_state_load(input,&metadata,AXIOMS_FINITARY), "load challenge/state");
  theory_require(fclose(input) == 0, "close challenge/state");
  if (save_state) lemma_store_begin(&metadata,true);
  theory_require(theorem_metadata_symbol(&metadata,"challenge",&challenge), "challenge role");
  theory_require(!prover_foundation_symbol(challenge) && challenge<=get_last_const(),"challenge symbol");
  DefinitionState *definitions=prover_definitions_begin(&metadata);

  ProofFile proof_file;
  FILE *out = proof_file_open(&proof_file,argv[2],true);
  if (!out) return EXIT_FAILURE;
  if (profile) proof_profile_begin();
  if (sample) proof_profile_sample(sample);
  setvbuf(out,NULL,_IOFBF,1024*1024);
  theory_require(raw ? record_proof_begin_raw(out) : record_proof_begin(out), "begin proof export");
  for (size_t i=0;i<metadata.name_count;++i) record_proof_preserve_symbol(metadata.names[i].symbol);
  for (size_t i=0;i<metadata.infix_count;++i) record_proof_preserve_symbol(metadata.infix[i].symbol);
  ScratchMark mark = theory_scratch_mark();
  if (cached) proof_cache_begin(4096);
  if (constants) proof_constants_begin(64);
  conditional_equations_use_ite(ite_rewriting);
  if (recipes) proof_recipes_begin_standard(96,mathematical);
  Theorem result=require_cantor_bernstein_theorem(definitions,inverse);
  theory_require(get_thm(result)->f==challenge,"Cantor-Bernstein challenge identifier");

  /* Explicitly make the required fact the last emitted kernel step, even if
   * a proof combinator returned an already available theorem. */
  Theorem final = theory_scratch_reserve(4);
  theory_require(rule_proj1(X,Y,final) && rule_proj2(X,Y,final+1) &&
                 rule_refl(boolean.True,final+2) &&
                 rule_substitute1(result,final,final+1,final+2,final+3), "final proof step");
  ThmBody h = *get_thm(final+3);
  theory_require(h.out == boolean.True && h.f == challenge && h.x == X && h.y == Y, "final challenge fact");
  bool finished = record_proof_end();
  bool closed = proof_file_close(&proof_file);
  theory_require(finished && closed, "finish proof export");
  fprintf(stderr,"Exported %" PRIu64 " of %" PRIu64 " kernel steps%s\n",
    record_proof_steps(),record_proof_input_steps(),raw ? " (raw)" : "");
  if (recipes) {
    ProofRecipeStats stats=proof_recipes_stats();
    fprintf(stderr,"Proof recipes: %" PRIu64 " applications, %" PRIu64 " shared derivations\n",stats.applications,stats.builds);
    proof_recipes_end();
  }
  if (constants) {
    ProofConstantStats stats=proof_constants_stats();
    fprintf(stderr,"Compound constants: %" PRIu64 " requests, %" PRIu64 " hits, %" PRIu64 " derived pairs\n",
            stats.requests,stats.hits,stats.builds);
    proof_constants_end();
  }
  if (cached) {
    ProofCacheStats stats=proof_cache_stats();
    fprintf(stderr,"Proof cache: %" PRIu64 " hits / %" PRIu64 " requests, %" PRIu64 " stores\n",
            stats.hits,stats.requests,stats.stores);
    proof_cache_end();
  }
  theory_scratch_reset(mark);
  proof_profile_report(stderr);
  if (save_state) {
    if (same_file(save_state,argv[1]) || same_file(save_state,argv[2])) {
      fputs("Theory state output must differ from the input dump and proof output\n",stderr);
      return EXIT_FAILURE;
    }
    FILE *saved=cli_fopen(save_state,"wb");
    if (!saved) return EXIT_FAILURE;
    ProverStateStats stats;
    bool written=prover_state_save(saved,&metadata,&stats);
    int saved_error=errno;
    bool saved_closed=fclose(saved)==0;
    if (!saved_closed) saved_error=errno;
    if (!written || !saved_closed) {
      cli_file_error("write theory state",save_state,saved_error ? saved_error : EIO);
      return EXIT_FAILURE;
    }
    fprintf(stderr,"Saved theory state '%s': %zu retained slots, %" PRIu64 " discarded facts cleared, %" PRIu64 " slots on disk\n",
            save_state,stats.retained,stats.cleared,stats.slots);
  }
  definitions_end(definitions);
  lemma_store_end();
  free_theorem_metadata(&metadata);
  return 0;
}
