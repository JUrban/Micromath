/* Private expression notation shared by real/complex definition catalogs.
 * L crosses exactly one binder. Quantified tuples use the logical pair. */
#ifndef MICROMATH_NUMBER_EXPRESSIONS_H
#define MICROMATH_NUMBER_EXPRESSIONS_H
#include "definition.h"
#define R(x) (&(DefinitionExpr){(x),NULL,NULL})
#define A(f,x,y) (&(DefinitionExpr){(f),(x),(y)})
#define U(f,x) (&(DefinitionExpr){(f),(x),NULL})
#define E(x) definition_expression(s,(x))
#define B R(o.bvar)
#define L(x) U(o.lift,x)
#define ZERO R(o.zero)
#define ONE R(o.one)
#define AND(x,y) A(o.and,x,y)
#define OR(x,y) A(o.or,x,y)
#define NOT(x) U(o.not,x)
#define IMP(x,y) A(o.impl,x,y)
#define EQ(x,y) A(o.eq,x,y)
#define IN(x,y) A(o.in,x,y)
#define SUBSET(x,y) A(o.subset,x,y)
#define PAIR(x,y) A(o.pair,x,y)
#define P0(x) U(o.p0,x)
#define P1(x) U(o.p1,x)
#define ITE(c,a,b) A(o.ite,c,PAIR(a,b))
#define EX(x) U(o.exists,x)
#define AI(x,y) A(o.all_impl,x,y)
#define EA(x,y) A(o.exists_and,x,y)
#define CHOOSE(x) U(o.choice,x)
#define SELECT(x,y) A(select,x,y)
#define V0 P0(R(X))
#define V1 P1(R(X))
typedef struct {
  Symbol and,or,not,impl,eq,in,subset,pair,p0,p1,zero,one,bvar,lift,ite,
         choice,exists,all_impl,exists_and;
} Operations;
static Operations operations(DefinitionState *s) {
#define S(k) definition_symbol(s,k)
  return (Operations){S("bool.And"),S("bool.Or"),S("bool.Not"),S("bool.Impl"),
    S("eq.Eq"),S("set.In"),S("set.Subset"),S("bool.Pair"),S("bool.P0"),S("bool.P1"),
    S("bool.False"),S("bool.True"),S("context.Bvar0"),S("context.Lift"),S("ite.Ite"),
    S("quant.Choice"),S("quant.Exists"),S("quant.AllImpl"),S("quant.ExistsAnd")};
#undef S
}
#endif
