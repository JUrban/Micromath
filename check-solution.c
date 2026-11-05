#include "cli-file.h"
#include "proof-file.h"
#include <stdlib.h>
#include "snapshot.h"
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
  SnapshotRoles roles = {0};
  unsigned version; uint64_t bytes;
  ThmBody last;
  bool ok = challenge_file && proof && snapshot_load_prefix(challenge_file, &version, &roles, &bytes) &&
    version == 4 && snapshot_skip_metadata(challenge_file, bytes) &&
    fgetc(challenge_file) == EOF && !ferror(challenge_file);
  Symbol truth=roles.truth, falsity=roles.falsity, challenge=roles.challenge;
  bool named = ok && truth && falsity && challenge;
  /* The trusted challenge must actually contain a definition for its goal. */
  bool defined = false;
  if (named) for (Theorem t = 0; t < get_thm_used_space(); ++t) {
    ThmBody h = *get_thm(t);
    if (h.out == challenge && h.f < challenge && h.x < challenge && h.y < challenge) defined = true;
  }
  ok = ok && proof_stream_replay(proof, &last);
  if (challenge_file && fclose(challenge_file) != 0) ok = false;
  if (proof && !proof_file_close(&proof_file)) ok = false;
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
