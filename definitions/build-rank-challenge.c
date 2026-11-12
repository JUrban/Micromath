#include "challenge-cli.h"
#include "ranks.h"
int main(int argc,char **argv) {
  return definition_challenge_main(argc,argv,"ranks",rank_challenges);
}
