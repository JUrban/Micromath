#include "challenge-cli.h"
#include "cardinals.h"
int main(int argc,char **argv) {
  return definition_challenge_main(argc,argv,"cardinals",cardinal_challenges);
}
