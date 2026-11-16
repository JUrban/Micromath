#include "challenge-cli.h"
#include "lists.h"
int main(int argc, char **argv) {
  return definition_challenge_main(argc, argv, "lists", list_challenges);
}
