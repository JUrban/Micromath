#include "prover/core/theory-cli.h"
#include "prover/rationals/theorems.h"
int main(int argc,char **argv) { return theory_prover_main(argc,argv,rational_challenges,rational_proof_available,require_rational_theorem); }
