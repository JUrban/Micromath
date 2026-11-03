#include "cli-file.h"
#include "proof-file.h"
#include <stdlib.h>
#include "theorem-dump.h"
#include "proof-stream.h"

int main(int argc, char **argv) {
  if (argc != 3) {
    fputs("Usage: check-solution TRUSTED-CHALLENGE.umd SOLUTION.ump[.zst]\n", stderr);
    puts("invalid solution");
    return EXIT_FAILURE;
  }
  ProofFile proof_file;
  FILE *challenge_file = cli_fopen(argv[1], "rb");
  FILE *proof = challenge_file ? proof_file_open(&proof_file, argv[2], false) : NULL;
  TheoremMetadata metadata = {0};
  Symbol truth, falsity, challenge;
  ThmBody last;
  bool ok = challenge_file && proof && load_theorem_snapshot(challenge_file, &metadata) &&
    fgetc(challenge_file) == EOF && !ferror(challenge_file);
  bool named = ok &&
    theorem_metadata_symbol(&metadata, "true", &truth) &&
    theorem_metadata_symbol(&metadata, "false", &falsity) &&
    theorem_metadata_symbol(&metadata, "challenge", &challenge) &&
    truth > Y && falsity > Y && challenge > Y && truth != falsity &&
    challenge != truth && challenge != falsity &&
    /* Check before replay: a proof may allocate further symbols, but must
     * not get to define any of the challenge's three semantic roles. */
    truth <= get_last_const() && falsity <= get_last_const() && challenge <= get_last_const();
  /* The trusted challenge must actually contain a definition for its goal. */
  bool defined = false;
  if (named) for (Theorem t = 0; t < get_thm_used_space(); ++t) {
    ThmBody h = *get_thm(t);
    if (h.out == challenge && h.f < challenge && h.x < challenge && h.y < challenge) defined = true;
  }
  ok = ok && proof_stream_replay(proof, &last);
  if (challenge_file && fclose(challenge_file) != 0) ok = false;
  if (proof && !proof_file_close(&proof_file)) ok = false;
  free_theorem_metadata(&metadata);
  if (ok && last.out == X && last.f == Y && last.x == X && last.y == Y) {
    puts("Inconsistency proven!");
    return 0;
  }
  if (ok && defined && last.f == challenge) {
    if (last.out == truth && last.x == X && last.y == Y) { puts("challenge proven"); return 0; }
    if (last.out == falsity) { puts("challenge disproven"); return 0; }
  }
  puts("invalid solution");
  return EXIT_FAILURE;
}
