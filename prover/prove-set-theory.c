#include "prover/core/theory-cli.h"
#include "prover/sets/theorems.h"
int main(int argc,char **argv) { return theory_prover_main(argc,argv,set_theory_challenges,set_theory_proof_available,require_set_theory_theorem); }
