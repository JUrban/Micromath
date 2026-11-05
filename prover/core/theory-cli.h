#ifndef MICROMATH_THEORY_CLI_H
#define MICROMATH_THEORY_CLI_H
#include "definitions/definition.h"
int theory_prover_main(int argc,char **argv,
  const DefinitionChallenge *(*catalog)(size_t *),
  bool (*available)(const DefinitionChallenge *),
  Theorem (*prove)(DefinitionState *,const DefinitionChallenge *));
#endif
