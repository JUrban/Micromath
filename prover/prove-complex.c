#include "prover/core/theory-cli.h"
#include "prover/complex/theorems.h"
int main(int argc,char **argv) {
  return theory_prover_main(argc,argv,complex_challenges,complex_proof_available,require_complex_theorem);
}
