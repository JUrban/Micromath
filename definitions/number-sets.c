#include "number-sets.h"
#include "universes.h"
#include "set-theory.h"
#include "auxiliary.h"
#include "arithmetic.h"
#include "rationals.h"

static Symbol select_numbers(DefinitionState *s,Symbol predicate) {
  Symbol universe=definition_universe_zero(s),select=require_select(s);
  Symbol bound=definition_symbol(s,"context.Bvar0");
  Symbol body=definition_unary(s,predicate,bound);
  return definition_term(s,select,universe,body);
}
static Symbol natural_set(DefinitionState *s){return select_numbers(s,require_natural(s));}
static Symbol integer_set(DefinitionState *s){return select_numbers(s,require_integer(s));}
static Symbol rational_set(DefinitionState *s){return select_numbers(s,require_rational(s));}
#define SET(getter,name,build) \
Symbol getter(DefinitionState *s) { \
  (void)definition_universe_zero(s); \
  static const DefinitionRecipe r={"definition.number-sets." name ".v1",name,0,0,build,NULL}; \
  return definition_require(s,&r); \
}
SET(require_natural_set,"omega",natural_set)
SET(require_integer_set,"integers",integer_set)
SET(require_rational_set,"rationals",rational_set)
