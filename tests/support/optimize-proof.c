#include "cli-file.h"
#include "proof-file.h"
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include "prover/core/record.h"
#include "theorem-dump.h"

/* An optional untrusted postprocessor for already exported proofs. It uses
 * the same recording adapter as the prover and admits no additional facts. */
int main(int argc, char **argv) {
  if (argc!=4 || !strcmp(argv[1],argv[3]) || !strcmp(argv[2],argv[3])) {
    fputs("Usage: optimize-proof CHALLENGE.dump INPUT.proof[.zst] OUTPUT.proof[.zst] (distinct output)\n",stderr);
    return EXIT_FAILURE;
  }
  ProofFile proof_file = {0}, output_file = {0};
  FILE *input=cli_fopen(argv[1],"rb"), *proof=NULL, *out=NULL;
  TheoremMetadata metadata={0};
  bool ok=input && load_theorem_snapshot(input,&metadata) && fgetc(input)==EOF && !ferror(input);
  if (input && fclose(input)) ok=false;
  if (ok) { proof=proof_file_open(&proof_file,argv[2],false); if (proof) out=proof_file_open(&output_file,argv[3],true); }
  ok=ok && proof && out && (getenv("MICROMATH_PROOF_WINDOW_STEPS")?
      record_proof_begin_raw(out):record_proof_begin(out));
  if (ok) {
    for (size_t i=0;i<metadata.name_count;++i) record_proof_preserve_symbol(metadata.names[i].symbol);
    for (size_t i=0;i<metadata.infix_count;++i) record_proof_preserve_symbol(metadata.infix[i].symbol);
    ThmBody last;
    ok=proof_stream_replay(proof,&last) && record_proof_end();
  }
  if (proof && !proof_file_close(&proof_file)) ok=false;
  if (out && !proof_file_close(&output_file)) ok=false;
  free_theorem_metadata(&metadata);
  if (!ok) { fputs("Could not optimize proof\n",stderr); return EXIT_FAILURE; }
  fprintf(stderr,"Exported %" PRIu64 " of %" PRIu64 " kernel steps\n",
          record_proof_steps(),record_proof_input_steps());
  return 0;
}
