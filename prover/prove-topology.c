#include "prover/core/theory-cli.h"
#include "prover/topology/theorems.h"
int main(int argc,char **argv) {
  return theory_prover_main(argc,argv,jordan_challenges,topology_proof_available,require_topology_theorem);
}
