#include "functions.h"

/* Sequence allocating calls explicitly, in expression order, so the standalone
 * Python challenge builder can reproduce symbol and theorem indices. */
static Symbol op(DefinitionState *s, const char *key, Symbol a, Symbol b) {
  return definition_term(s,definition_symbol(s,key),a,b);
}
static Symbol unary(DefinitionState *s, const char *key, Symbol a) { return definition_unary(s,definition_symbol(s,key),a); }
static Symbol lift(DefinitionState *s, Symbol a) { return unary(s,"context.Lift",a); }
static Symbol unique(DefinitionState *s, Symbol graph, Symbol key, Symbol value) {
  Symbol bvar=definition_symbol(s,"context.Bvar0");
  Symbol first=unary(s,"bool.P0",bvar);
  Symbol second=unary(s,"bool.P1",bvar);
  Symbol lifted_graph=lift(s,graph);
  Symbol first_member=op(s,"set.In",first,lifted_graph);
  Symbol second_member=op(s,"set.In",second,lifted_graph);
  Symbol members=op(s,"bool.And",first_member,second_member);
  Symbol first_key=definition_unary(s,key,first);
  Symbol second_key=definition_unary(s,key,second);
  Symbol agrees=op(s,"eq.Eq",first_key,second_key);
  Symbol first_value=definition_unary(s,value,first);
  Symbol second_value=definition_unary(s,value,second);
  Symbol result=op(s,"eq.Eq",first_value,second_value);
  return op(s,"quant.AllImpl",members,op(s,"bool.Impl",agrees,result));
}
static Symbol build_relation(DefinitionState *s) {
  Symbol bvar=definition_symbol(s,"context.Bvar0");
  Symbol membership=op(s,"set.In",bvar,lift(s,X));
  Symbol first=unary(s,"bool.P0",bvar);
  Symbol second=unary(s,"bool.P1",bvar);
  Symbol shaped=op(s,"eq.Eq",bvar,op(s,"bool.Pair",first,second));
  return op(s,"quant.AllImpl",membership,shaped);
}
static Symbol build_function(DefinitionState *s) {
  Symbol relation=require_relation(s);
  Symbol values=unique(s,X,definition_symbol(s,"bool.P0"),definition_symbol(s,"bool.P1"));
  Symbol is_relation=definition_unary(s,relation,X);
  return op(s,"bool.And",is_relation,values);
}
static Symbol build_inverse(DefinitionState *s) {
  Symbol bvar=definition_symbol(s,"context.Bvar0");
  Symbol first=unary(s,"bool.P0",bvar);
  Symbol second=unary(s,"bool.P1",bvar);
  return op(s,"set.Image",X,op(s,"bool.Pair",second,first));
}
static Symbol build_injective(DefinitionState *s) {
  Symbol function=require_function(s);
  Symbol inverse=require_inverse(s);
  Symbol inverse_function=definition_unary(s,function,definition_unary(s,inverse,X));
  Symbol is_function=definition_unary(s,function,X);
  return op(s,"bool.And",is_function,inverse_function);
}
static Symbol build_domain(DefinitionState *s) {
  Symbol first=unary(s,"bool.P0",definition_symbol(s,"context.Bvar0"));
  return op(s,"set.Image",X,first);
}
static Symbol build_image(DefinitionState *s) {
  Symbol second=unary(s,"bool.P1",definition_symbol(s,"context.Bvar0"));
  return op(s,"set.Image",X,second);
}
#define GETTER(function, key, display, constructor) \
  Symbol function(DefinitionState *s) { \
    static const DefinitionRecipe r={key,display,1,0,constructor,NULL}; \
    return definition_require(s,&r); \
  }
GETTER(require_relation,"definition.relation.v1","relation",build_relation)
GETTER(require_function,"definition.function.v1","function",build_function)
GETTER(require_inverse,"definition.inverse.v1","inverse",build_inverse)
GETTER(require_injective_function,"definition.injectiveFun.v1","injectiveFun",build_injective)
GETTER(require_function_domain,"definition.domain.v1","domain",build_domain)
GETTER(require_function_image,"definition.funImage.v1","funImage",build_image)

static Symbol build_function_graph(DefinitionState *s) {
  Symbol bvar=definition_symbol(s,"context.Bvar0");
  Symbol edge=op(s,"bool.Pair",bvar,Y);
  return op(s,"set.Image",X,edge);
}
Symbol require_function_graph(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.functionGraph.v1","functionGraph",2,2,build_function_graph,NULL};
  return definition_require(s,&r);
}
