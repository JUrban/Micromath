#include "prover/core/theory-cli.h"
#include "prover/arithmetic/theorems.h"
int main(int argc,char **argv) { return theory_prover_main(argc,argv,arithmetic_challenges,arithmetic_proof_available,require_arithmetic_theorem); }
