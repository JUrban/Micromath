#include "prover/core/theory-cli.h"
#include "prover/lists/theorems.h"
int main(int argc, char **argv) {
  return theory_prover_main(argc, argv, list_challenges, list_proof_available,
                            require_list_theorem);
}
