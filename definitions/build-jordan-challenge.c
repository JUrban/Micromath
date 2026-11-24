#include "arithmetic-notation.h"
#include "challenge-cli.h"
#include "jordan.h"
int main(int argc,char **argv) {
  return definition_challenge_main_presented(argc,argv,"Jordan curve",jordan_challenges,definition_real_notation);
}
