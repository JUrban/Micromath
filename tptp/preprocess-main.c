#include "preprocess.h"
#include "cli-file.h"
#include "prover/core/state.h"
#include "prover/core/setup.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/core/profile.h"
#include <stdlib.h>
#include <inttypes.h>
#include <string.h>

int main(int argc,char **argv) {
  if (argc==2 && (!strcmp(argv[1],"-h") || !strcmp(argv[1],"--help"))) {
    puts("Usage: tptp/preprocess CHALLENGE.umd STATE.umd PROOF.ump [--costs]"); return 0;
  }
  if (argc!=4 && !(argc==5 && !strcmp(argv[4],"--costs"))) { fputs("Usage: tptp/preprocess CHALLENGE.umd STATE.umd PROOF.ump [--costs]\n",stderr); return 1; }
  FILE *in=cli_fopen(argv[1],"rb"); if (!in) return 1;
  TheoremMetadata metadata={0};
  theory_require(prover_state_load(in,&metadata,AXIOMS_QUANTIFIERS) && !fclose(in),"load TPTP challenge");
  FILE *proof=cli_fopen(argv[3],"wb"); if (!proof) return 1;
  theory_require(record_proof_begin_raw(proof),"record preprocessing");
  ScratchMark frame=theory_scratch_mark();
  axioms_prove_quantifier_metadata(); uint64_t setup=record_proof_input_steps();
  uint64_t declarations;theory_require(theorem_metadata_property(&metadata,"tptp.declaration_count",&declarations) &&
    declarations<=(SIZE_MAX-512)/16,"TPTP signature size");
  proof_cache_begin(4096); proof_recipes_begin_standard(512+16*(size_t)declarations,true);
  setup=record_proof_input_steps();
  if(getenv("MICROMATH_PROFILE"))proof_profile_begin();
  TptpPreprocessOptions options={.individual_costs=argc==5};
  TptpPreprocessStats costs={0};
  tptp_preprocess(&metadata,&options,&costs);
  proof_recipes_end(); proof_cache_end(); theory_scratch_reset(frame);
  theory_require(record_proof_end() && !fclose(proof),"finish preprocessing proof");
  FILE *out=cli_fopen(argv[2],"wb"); if (!out) return 1;
  ProverStateStats stats;
  theory_require(prover_state_save(out,&metadata,&stats) && !fclose(out),"save preprocessing state");
  uint64_t total=record_proof_input_steps();
  theory_require(total==setup+costs.library+costs.symbols+costs.model+costs.formulas+costs.cnf,"preprocessing cost partition");
  fprintf(stderr,"Library preparation: %" PRIu64 " steps; symbol lemmas: %" PRIu64 " steps\n"
    "Model preparation: %" PRIu64 " steps; %zu statements: %" PRIu64 " steps\n"
    "CNF preparation: %" PRIu64 " steps; %zu clauses, %zu unconditional positive units\n"
    "Total: %" PRIu64 " kernel steps\n",setup+costs.library,costs.symbols,costs.model,costs.statements,costs.formulas,costs.cnf,costs.clauses,costs.units,total);
  if(getenv("MICROMATH_PROFILE"))proof_profile_report(stderr);
  free_theorem_metadata(&metadata); return 0;
}
