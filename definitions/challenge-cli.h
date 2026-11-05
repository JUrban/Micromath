#ifndef MICROMATH_CHALLENGE_CLI_H
#define MICROMATH_CHALLENGE_CLI_H
#include "definition.h"
int definition_challenge_main(int argc,char **argv,const char *topic,
  const DefinitionChallenge *(*catalog)(size_t *));
#endif
