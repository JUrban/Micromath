#include "boolean-support.h"
#define R(x) (&(DefinitionExpr){(x),NULL,NULL})
#define A(f,x,y) (&(DefinitionExpr){(f),(x),(y)})
#define U(f,x) A(f,x,NULL)
static Symbol support(DefinitionState*s){
 Symbol and=definition_symbol(s,"bool.And"),eq=definition_symbol(s,"eq.Eq"),not=definition_symbol(s,"bool.Not"),or=definition_symbol(s,"bool.Or"),zero=definition_symbol(s,"bool.False"),in=definition_symbol(s,"set.In"),all=definition_symbol(s,"quant.AllImpl"),lift=definition_symbol(s,"context.Lift"),b=definition_symbol(s,"context.Bvar0");
 const DefinitionExpr*mask=U(lift,R(Y)),*part=A(and,mask,R(b));
 return definition_expression(s,A(and,U(not,A(eq,R(Y),R(zero))),A(all,A(in,R(b),U(lift,R(X))),A(or,A(eq,part,R(zero)),A(eq,part,mask)))));
}
Symbol require_boolean_support(DefinitionState*s){static const DefinitionRecipe r={"definition.boolean.booleanSupport.v1","booleanSupport",2,0,support,NULL};return definition_require(s,&r);}
