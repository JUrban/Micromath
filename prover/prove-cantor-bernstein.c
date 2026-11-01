#include "cli-file.h"
#include "proof-file.h"
#include <inttypes.h>
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include "setup.h"
#include "axiom-declarations.h"
#include "definitions.h"
#include "proving-cantor-bernstein.h"
#include "proving-functions.h"
#include "proving-preimage.h"
#include "proving-ite-rewrite.h"
#include "record-proof.h"
#include "theorem-dump.h"
#include "proof-cache.h"
#include "proof-profile.h"
#include "proof-recipes.h"
#include "proof-constants.h"

/* This executable is untrusted. Its only output accepted by the checker is
 * a sequence of successful kernel operations, starting at the loaded dump. */
static size_t base_nodes;

/* The minimal challenge builder does not know the prover's constant/unary
 * normalization conventions. Expand its new named operations recursively,
 * proving normalized(s(x,y)) = s(x,y) solely by kernel substitution. */
static Theorem normalize_at(Symbol s, Symbol x, Symbol y) {
  if (s < base_nodes) return proof_substitute(s,x,y);
  ScratchMark mark = theory_scratch_mark();
  Theorem definition = theory_node(s).definition;
  theory_require(definition != 0, "challenge definition");
  ThmBody h = *get_thm(definition);
  Theorem first = normalize_at(h.x,x,y), second = h.x == h.y ? first : normalize_at(h.y,x,y);
  Symbol u=get_thm(first)->out, v=get_thm(second)->out;
  Theorem applied=h.f < base_nodes ? proof_app(h.f,u,v) : normalize_at(h.f,u,v);
  Theorem result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(definition,first,second,applied,result),"challenge normalization");
  return theory_scratch_return(mark,result);
}

int main(int argc, char **argv) {
  uint64_t sample=0;
  bool raw=false, cached=true, recipes=true, constants=true, mathematical=true, profile=false, inverse=false, ite_rewriting=true, valid=argc>=3;
  for (int i=3;i<argc;++i) {
    if (!strcmp(argv[i],"--raw")) raw=true;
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
    fputs("Usage: prove-cantor-bernstein CHALLENGE.umd SOLUTION.ump[.zst] [--raw] [--inverse-proof] [--ite-rewriting | --eq-rewriting] [--no-cache] [--no-recipes] [--no-math-recipes] [--no-constants] [--profile] [--profile-step=N]\n",stderr);
    return EXIT_FAILURE;
  }
  /* Obtain this prover's expected axiom handles, then replace the kernel
   * state with the actual challenge. No locally declared fact is retained. */
  theory_require(init(), "initialize axiom layout");
  axioms_declare();
  base_nodes = get_last_const() + 1;
  Theorem prefix = axioms_theorem_limit();
  ThmBody *expected = malloc(prefix * sizeof(*expected));
  theory_require(expected != NULL, "remember axiom layout");
  for (Theorem t = 0; t < prefix; ++t) expected[t] = *get_thm(t);

  FILE *input = cli_fopen(argv[1],"rb");
  Symbol last_symbol, challenge;
  TheoremMetadata metadata = {0};
  if (!input) return EXIT_FAILURE;
  theory_require(load_theorem_snapshot(input,&metadata), "load challenge");
  last_symbol = get_last_const();
  theory_require(fgetc(input) == EOF && !ferror(input) && fclose(input) == 0, "end of challenge");
  Theorem loaded = get_thm_used_space();
  theory_require(loaded >= prefix && last_symbol >= base_nodes && last_symbol < SIZE_MAX,
                 "challenge layout");
  for (Theorem t = 0; t < prefix; ++t)
    theory_require(!memcmp(&expected[t],get_thm(t),sizeof(*expected)), "matching axiom layout");
  free(expected);
  theory_require(theorem_metadata_symbol(&metadata,"challenge",&challenge), "challenge name");
  theory_require(challenge >= base_nodes && challenge <= last_symbol, "challenge symbol");

  /* Rebuild the untrusted term registry from definitions already in the
   * kernel. The snapshot's entire theorem prefix is reserved. */
  Theorem *definitions = calloc((size_t)last_symbol+1,sizeof(*definitions));
  theory_require(definitions != NULL, "definition index");
  for (Theorem t = 1; t < loaded; ++t) {
    ThmBody h = *get_thm(t);
    if (h.out <= last_symbol && definition_candidate(h) && !definitions[h.out])
      definitions[h.out] = t;
  }
  theory_import_begin(loaded);
  for (Symbol s = 2; s <= last_symbol; ++s) {
    Theorem definition = s < base_nodes ? axioms_definition(s) : definitions[s];
    /* Additional axiom modules may introduce opaque symbols. Their facts
     * remain in the loaded snapshot, but this proof uses only its fixed
     * foundational prefix and the challenge's actual definitions. */
    const char *name = NULL;
    for (size_t i = 0; i < metadata.name_count; ++i)
      if (metadata.names[i].symbol == s) name = metadata.names[i].name;
    theory_import_node(s,name,definition);
  }
  free(definitions);

  ProofFile proof_file;
  FILE *out = proof_file_open(&proof_file,argv[2],true);
  if (!out) return EXIT_FAILURE;
  if (profile) proof_profile_begin();
  if (sample) proof_profile_sample(sample);
  setvbuf(out,NULL,_IOFBF,1024*1024);
  theory_require(raw ? record_proof_begin_raw(out) : record_proof_begin(out), "begin proof export");
  for (size_t i=0;i<metadata.name_count;++i) record_proof_preserve_symbol(metadata.names[i].symbol);
  for (size_t i=0;i<metadata.infix_count;++i) record_proof_preserve_symbol(metadata.infix[i].symbol);
  axioms_prove_metadata();
  ScratchMark mark = theory_scratch_mark();
  if (cached) proof_cache_begin(4096);
  if (constants) proof_constants_begin(64);
  conditional_equations_use_ite(ite_rewriting);
  if (recipes) proof_recipes_begin_standard(96,mathematical);
  Theorem normalized = proof_symm(normalize_at(challenge,X,Y));
  theory_require(get_thm(normalized)->f == cb_function_statement(X,Y), "matching Cantor-Bernstein statement");
  Theorem proven = inverse ? cb_function_theorem(X,Y) : cb_function_preimage(X,Y);
  Theorem result = proof_trans(proven,proof_symm(normalized));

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
  free_theorem_metadata(&metadata);
  return 0;
}
