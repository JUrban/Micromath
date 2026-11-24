/* Private statement construction vocabulary. No prover dependency. */
#ifndef MICROMATH_JORDAN_STATEMENTS_INTERNAL_H
#define MICROMATH_JORDAN_STATEMENTS_INTERNAL_H
#include "definitions/jordan.h"
#include "definitions/arithmetic.h"
#include "definitions/plane-topology.h"
#include "definitions/rectilinear.h"
#include "definitions/grid.h"
#include "definitions/auxiliary.h"
#include "definitions/complex.h"
#include "definitions/reals.h"
#include "definitions/set-theory.h"
#include "definitions/functions.h"
#include "definitions/universes.h"
#include "definitions/cardinals.h"
#include "definitions/number-expressions.h"
#define WP(n,f) A(require_slice_walk(s),f,PAIR(ZERO,n))
#define WC(w) U(require_walk_count(s),w)
#define GET(fn,name,arity,body) \
Symbol fn(DefinitionState *s) { \
  definition_require_universe(s); \
  static const DefinitionRecipe r={"definition.jordan." name ".v2",name,arity,0,body,NULL}; \
  return definition_require(s,&r); \
}

/* Descriptors are exported to the registry; builders remain module-local. */
#define JORDAN_BINDER_LAW(name,description,arity,bind,body) \
  const DefinitionChallenge jordan_decl_##body = \
    {name,description,{"challenge.jordan." name ".v2",NULL,arity,bind,body,NULL}}
#define JORDAN_LAW(name,description,body) JORDAN_BINDER_LAW(name,description,2,0,body)
#endif
