#include "prover/core/theory-cli.h"
#include "prover/sets/universe-index.h"
int main(int argc,char **argv){return theory_prover_main(argc,argv,universe_challenges,universe_proof_available,require_universe_theorem);}
