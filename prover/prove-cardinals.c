#include "prover/core/theory-cli.h"
#include "prover/sets/cardinals.h"
int main(int argc,char **argv) {
  return theory_prover_main(argc,argv,cardinal_challenges,cardinal_proof_available,require_cardinal_theorem);
}
