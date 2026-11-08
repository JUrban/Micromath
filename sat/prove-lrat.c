#define _POSIX_C_SOURCE 200809L
#include "cli-file.h"
#include "proof-file.h"
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include "prover/core/setup.h"
#include "prover.h"
#include "encoding.h"
#include "proving-clauses.h"
#include "equality.h"
#include "prover/logic/signed.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "lrat.h"

static void usage(FILE *out) {
  fputs("Usage: sat/prove-lrat CHALLENGE.umd INPUT.lrat SOLUTION.ump[.zst] [--raw] [--zstd-level N]\n"
        "  --raw           Stream steps without certificate slicing.\n"
        "  --zstd-level N  Compression level 1 (fast) to 19 (default); .zst output only.\n"
        "  Default: CNF-carrying filters with automatic small-clause selection.\n"
        "  MICROMATH_SAT_FILTERS=0 selects the original signed backend.\n"
        "  MICROMATH_FILTER_SMALL=auto|generic|light|heavy selects preparation.\n", out);
}

int main(int argc, char **argv) {
  if (argc==2 && (!strcmp(argv[1],"-h") || !strcmp(argv[1],"--help"))) {
    usage(stdout); return 0;
  }
  bool raw; int level;
  if (argc<4 || !proof_file_export_options(argc,argv,4,&raw,&level)) {
    usage(stderr); return EXIT_FAILURE;
  }
  SatClauses s; sat_prover_load(argv[1],&s); Symbol cnf=s.cnf;
  theory_report_slots("input",0);
  SatEncoding encoding;
  const char *error;
  bool decoded = sat_encoding_read(&s, &encoding, &error);
  theory_require(decoded, error);
  FILE *lrat=cli_fopen(argv[2],"rb"); if (!lrat) return EXIT_FAILURE;
  sat_lrat_begin(cnf,encoding.nvars,encoding.variables);
  ProofFile proof_file;
  FILE *output=proof_file_open_write(&proof_file,argv[3],level); if (!output) return EXIT_FAILURE;
  theory_require(raw ? record_proof_begin_raw(output) : record_proof_begin(output),"record RUP proof");
  axioms_prove_bool_metadata();
  bool filter_cache=sat_lrat_filters_enabled();
  if (filter_cache) proof_cache_begin(4096);
  proof_recipes_begin_boolean(128);
  signed_begin(); signed_prepare();
  theory_report_slots("library",0);
  uint64_t prepared=record_proof_input_steps();
  for (size_t i=0;i<s.count;++i)
    sat_lrat_declare(i+1,encoding.clauses[i].literals,encoding.clauses[i].count);
  sat_lrat_plan(lrat,argv[2]);
  bool *needed=calloc(s.count ? s.count : 1,sizeof(*needed));
  theory_require(needed!=NULL,"input clause selection");
  for(size_t i=0;i<s.count;++i) needed[i]=sat_lrat_needed(i+1);
  Theorem *initial=calloc(s.count ? s.count : 1,sizeof(*initial));
  theory_require(initial!=NULL,"initial clause proofs"); sat_prove_needed_clauses(&s,initial,needed);
  uint64_t initial_steps=record_proof_input_steps()-prepared;
  for (size_t i=0;i<s.count;++i) if(needed[i])
    sat_lrat_add(i+1,encoding.clauses[i].literals,encoding.clauses[i].count,s.clauses[i],initial[i],false);
  free(needed);
  uint64_t setup_end=record_proof_input_steps();
  theory_report_slots("sat-input",0);
  Theorem cnf_false=sat_lrat_replay(lrat,argv[2]);
  theory_report_slots("sat-end",0);
  uint64_t rup_steps=record_proof_input_steps()-setup_end;
  Symbol challenge; theory_require(theorem_metadata_symbol(&s.metadata,"challenge",&challenge),"challenge name");
  Theorem conclusion=proof_rewrite_arguments(sat_not(boolean.False),cnf_false,cnf_false);
  Theorem result=theory_scratch_reserve(1), c=proof_refl(cnf);
  theory_require(rule_substitute2(s.definitions[challenge],c,c,conclusion,result),"final SAT challenge equality");
  theory_require(get_thm(result)->out==boolean.True && get_thm(result)->f==challenge &&
    get_thm(result)->x==X && get_thm(result)->y==Y,"SAT final theorem");
  proof_recipes_end();
  bool finished = record_proof_end();
  bool closed = proof_file_close(&proof_file);
  theory_require(finished && closed,"finish solution proof");
  SatLratStats stats=sat_lrat_stats();
  fprintf(stderr,"RUP additions %" PRIu64 ", unused additions skipped %" PRIu64 ", deletions %" PRIu64 ", unit hints %" PRIu64 ", conflicts %" PRIu64 ", redundant hints %" PRIu64 ", global clause hints %" PRIu64 "\n",stats.additions,stats.unused_additions,stats.deletions,stats.unit_hints,stats.conflicts,stats.redundant_hints,stats.global_clause_hints);
  fprintf(stderr,"RUP %" PRIu64 " kernel calls; Fused OR nodes %" PRIu64 ": %" PRIu64 " calls\n",stats.kernel_steps,stats.or_nodes,stats.or_steps);
  fprintf(stderr,"Preparation %" PRIu64 ", initial clause proofs %" PRIu64 ", initial clause import/global facts %" PRIu64 ", RUP %" PRIu64 " kernel calls\n",prepared,initial_steps,setup_end-prepared-initial_steps,rup_steps);
  fprintf(stderr,"exported %" PRIu64 " of %" PRIu64 " kernel steps\n",record_proof_steps(),record_proof_input_steps());
  fclose(lrat); sat_lrat_end();
  if (filter_cache) proof_cache_end();
  theory_collect_definitions(true);
  theory_report_slots("released",0);
  sat_encoding_free(&encoding); free(initial);
  sat_clauses_free(&s); return 0;
}
