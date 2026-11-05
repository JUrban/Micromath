#include "cantor-bernstein.h"
#include "functions.h"

static Symbol op(DefinitionState *s, const char *key, Symbol a, Symbol b) {
  return definition_term(s,definition_symbol(s,key),a,b);
}
static Symbol lift(DefinitionState *s, Symbol a) { return op(s,"context.Lift",a,a); }
static Symbol build(DefinitionState *s) {
  Symbol injective=require_injective_function(s);
  Symbol domain=require_function_domain(s);
  Symbol image=require_function_image(s);
  Symbol bvar=definition_symbol(s,"context.Bvar0");
  /* X=f, Y=g. Cross-inclusions allow restricted inverse injections. */
  Symbol a=definition_unary(s,domain,X);
  Symbol b=definition_unary(s,domain,Y);
  Symbol b_in_range=op(s,"set.Subset",b,definition_unary(s,image,X));
  Symbol a_in_range=op(s,"set.Subset",a,definition_unary(s,image,Y));
  Symbol inclusions=op(s,"bool.And",a_in_range,b_in_range);
  Symbol injective_y=definition_unary(s,injective,Y);
  Symbol injective_x=definition_unary(s,injective,X);
  Symbol injections=op(s,"bool.And",injective_x,injective_y);
  Symbol hypothesis=op(s,"bool.And",injections,inclusions);
  Symbol lifted_b=lift(s,b);
  Symbol witness_range=definition_unary(s,image,bvar);
  Symbol range_matches=op(s,"eq.Eq",witness_range,lifted_b);
  Symbol lifted_a=lift(s,a);
  Symbol witness_domain=definition_unary(s,domain,bvar);
  Symbol domain_matches=op(s,"eq.Eq",witness_domain,lifted_a);
  Symbol endpoints=op(s,"bool.And",domain_matches,range_matches);
  Symbol witness_injective=definition_unary(s,injective,bvar);
  Symbol body=op(s,"bool.And",witness_injective,endpoints);
  Symbol conclusion=op(s,"quant.Exists",body,body);
  return op(s,"bool.Impl",hypothesis,conclusion);
}
Symbol require_cantor_bernstein(DefinitionState *s) {
  static const DefinitionRecipe r={"challenge.cantor-bernstein.v1",NULL,2,0,build,NULL};
  return definition_require(s,&r);
}
