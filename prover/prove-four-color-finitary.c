#include "prover/core/theory-cli.h"
#include "prover/four-color/theorems.h"
int main(int argc,char **argv){return theory_prover_main(argc,argv,four_color_finitary_challenges,four_color_finitary_proof_available,require_four_color_finitary_theorem);}
