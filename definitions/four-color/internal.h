#ifndef MICROMATH_FOUR_COLOR_DEFINITION_INTERNAL_H
#define MICROMATH_FOUR_COLOR_DEFINITION_INTERNAL_H
#include "finitary.h"
#include "definitions/graphs.h"
#include "definitions/functions.h"
#include "definitions/lists.h"
#include "definitions/cardinals.h"
#include "definitions/arithmetic.h"
#include "definitions/set-theory.h"
#include "definitions/auxiliary.h"
#include "definitions/number-expressions.h"
#define GET(fn,name,arity,body) \
Symbol fn(DefinitionState *s) { \
  static const DefinitionRecipe r={"definition.fourcolor.finite." name ".v1",name,arity,0,body,NULL}; \
  return definition_require(s,&r); \
}
#endif
