#include "proof-file.h"
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include "prover/core/setup.h"
#include "proving-clauses.h"
#include "prover.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"

static uint64_t library_steps,library_start;
static size_t library_depth;
static void library_build(const ProofRecipe *recipe,bool entering) {
  (void)recipe;
  if (entering) {
    if (!library_depth++) library_start=record_proof_input_steps();
  } else {
    theory_require(library_depth!=0,"clause library accounting scope");
    if (!--library_depth) library_steps+=record_proof_input_steps()-library_start;
  }
}

int main(int argc, char **argv) {
  if (argc != 3) {
    fputs("Usage: sat/prove-clauses CHALLENGE.dump CLAUSES.proof[.zst]\n", stderr);
    return EXIT_FAILURE;
  }
  SatClauses s;
  sat_prover_load(argv[1], &s);
  Theorem *results = calloc(s.count ? s.count : 1, sizeof(*results));
  theory_require(results != NULL, "SAT clause theorem handles");
  ProofFile proof_file;
  FILE *out = proof_file_open(&proof_file, argv[2], true);
  if (!out) return EXIT_FAILURE;
  theory_require(record_proof_begin_raw(out), "record all preliminary theorems");
  axioms_prove_bool_metadata();
  uint64_t setup = record_proof_input_steps(); /* Includes input-slot relocation. */
  uint64_t start;
  library_steps=setup;
  proof_recipes_begin_boolean(16);
  proof_recipes_observe_builds(library_build);
  start = record_proof_input_steps();
  sat_prove_clauses(&s, results);
  if (!s.count) {
    Theorem slot = theory_scratch_reserve(1);
    theory_require(rule_refl(s.cnf, slot), "empty batch reflexivity");
  }
  uint64_t clauses = record_proof_input_steps() - start;
  proof_recipes_observe_builds(NULL);
  proof_recipes_end();
  /* Retained results must survive both traversal and recipe scratch resets. */
  for (size_t i = 0; i < s.count; ++i) {
    ThmBody h = *get_thm(results[i]);
    theory_require(h.out == s.cnf && h.f == s.conjunction && h.x == s.cnf && h.y == s.clauses[i],
                   "retained clause absorption theorem");
  }
  bool finished = record_proof_end();
  bool closed = proof_file_close(&proof_file);
  theory_require(finished && closed, "finish preliminary proof");
  theory_require(!library_depth && library_steps<=setup+clauses,"clause cost accounting");
  fprintf(stderr, "Proved %zu clause absorptions; library %" PRIu64
          " kernel steps, clause instances %" PRIu64 " kernel steps; %" PRIu64 " exported steps.\n",
          s.count, library_steps, setup+clauses-library_steps, record_proof_steps());
  free(results); sat_clauses_free(&s);
  return 0;
}
