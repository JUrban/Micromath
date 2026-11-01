#include "proof-file.h"
#include <stdlib.h>
#include "clauses.h"
#include "proof-stream.h"

/* Batch-goal checker. No axiom setup, theory, or proving tools are linked. */
int main(int argc, char **argv) {
  if (argc != 3) {
    fputs("Usage: sat/check-clauses CHALLENGE.dump CLAUSES.proof[.zst]\n", stderr);
    return EXIT_FAILURE;
  }
  SatClauses s;
  if (!sat_clauses_load(argv[1], &s)) return EXIT_FAILURE;
  ProofFile proof_file;
  FILE *in = proof_file_open(&proof_file, argv[2], false);
  if (!in) { sat_clauses_free(&s); return EXIT_FAILURE; }
  ThmBody last;
  bool ok = in && proof_stream_replay(in, &last);
  if (in && !proof_file_close(&proof_file)) ok = false;
  size_t *index = calloc((size_t)s.last_symbol + 1, sizeof(*index));
  bool *seen = calloc(s.count ? s.count : 1, sizeof(*seen));
  if (!index || !seen) ok = false;
  size_t found = 0;
  if (ok) {
    for (size_t i = 0; i < s.count; ++i) index[s.clauses[i]] = i + 1;
    for (Theorem t = 0, end = get_thm_used_space(); t < end; ++t) {
      ThmBody h = *get_thm(t);
      if (h.out != s.cnf || h.f != s.conjunction || h.x != s.cnf || h.y > s.last_symbol) continue;
      size_t id = index[h.y];
      if (id && !seen[id - 1]) { seen[id - 1] = true; ++found; }
    }
    ok = found == s.count;
  }
  if (ok) printf("All %zu clause absorptions proven\n", s.count);
  else fputs("Invalid or incomplete clause proof\n", stderr);
  free(index); free(seen); sat_clauses_free(&s);
  return ok ? 0 : EXIT_FAILURE;
}
