#include "prover/core/theory-cli.h"
#include "prover/reals/theorems.h"
int main(int argc,char **argv) { return theory_prover_main(argc,argv,real_challenges,real_proof_available,require_real_theorem); }
