#include "prover/core/theory-cli.h"
#include "prover/sets/ranks.h"
int main(int argc,char **argv) {
  return theory_prover_main(argc,argv,rank_challenges,rank_proof_available,require_rank_theorem);
}
