#include <string.h>
#include "rationals.h"
/* Finitary definitions only. Quantified coordinates are packed in the logical
 * pair; represented fractions use the set-theoretic pair from pairs.c. */
#define R(x) (&(DefinitionExpr){(x),NULL,NULL})
#define A(f,x,y) (&(DefinitionExpr){(f),(x),(y)})
#define U(f,x) (&(DefinitionExpr){(f),(x),NULL})
#define E(x) definition_expression(s,(x))
#define B R(o.bvar)
#define L(x) U(o.lift,x)
#define ZERO R(o.zero)
#define ONE R(o.one)
#define AND(x,y) A(o.and,x,y)
#define NOT(x) U(o.not,x)
#define IMP(x,y) A(o.impl,x,y)
#define EQ(x,y) A(o.eq,x,y)
#define IN(x,y) A(o.in,x,y)
#define PAIR(x,y) A(o.pair,x,y)
#define P0(x) U(o.p0,x)
#define P1(x) U(o.p1,x)
#define ITE(c,a,b) A(o.ite,c,PAIR(a,b))
#define CHOOSE(x) U(o.choice,x)
#define EX(x) U(o.exists,x)
#define AI(x,y) A(o.all_impl,x,y)
#define NUM(x) U(num,x)
#define DEN(x) U(den,x)
#define INT(x) U(integer,x)
#define POS(x) U(positive,x)
#define MUL(x,y) A(mul,x,y)
#define CODE(x,y) A(code,x,y)
#define VALID(x) U(valid,x)
#define EQUIV(x,y) A(equiv,x,y)
#define NORM(x) U(normal,x)
#define RAT(x) U(rational,x)
#define T(x) U(to,x)
#define ADD(x,y) A(add,x,y)
#define SUB(x,y) A(sub,x,y)
#define NEG(x) U(neg,x)
#define INV(x) U(inv,x)
#define PART(x) U(part,x)
#define MIN(x,y) A(min,x,y)
#define MAX(x,y) A(max,x,y)
typedef struct { Symbol and,not,impl,eq,in,pair,p0,p1,zero,one,bvar,lift,ite,choice,exists,all_impl; } Operations;
static Operations operations(DefinitionState *s) {
#define S(k) definition_symbol(s,k)
  return (Operations){S("bool.And"),S("bool.Not"),S("bool.Impl"),S("eq.Eq"),S("set.In"),
    S("bool.Pair"),S("bool.P0"),S("bool.P1"),S("bool.False"),S("bool.True"),S("context.Bvar0"),
    S("context.Lift"),S("ite.Ite"),S("quant.Choice"),S("quant.Exists"),S("quant.AllImpl")};
#undef S
}
#define GETTER(function,key,name,arity,body) \
  Symbol function(DefinitionState *s) { \
    static const DefinitionRecipe r={key,name,arity,0,body,NULL}; \
    return definition_require(s,&r); \
  }
static Symbol positive_natural(DefinitionState *s) {
  Operations o=operations(s);Symbol natural=require_natural(s);
  return E(AND(U(natural,R(X)),NOT(EQ(R(X),ZERO))));
}
GETTER(require_positive_natural,"definition.positiveNatural.v1","positiveNatural",1,positive_natural)
static Symbol rational_pair(DefinitionState *s) {
  Operations o=operations(s);Symbol k=require_kuratowski_pair(s);
  return E(ITE(EQ(R(Y),ONE),R(X),A(k,R(X),R(Y))));
}
GETTER(require_rational_pair,"definition.rational.ratPair.v1","ratPair",2,rational_pair)
static Symbol rational_unpair(DefinitionState *s) {
  Operations o=operations(s);Symbol integer=require_integer(s),unpair=require_kuratowski_unpair(s);
  return E(ITE(INT(R(X)),PAIR(R(X),ONE),U(unpair,R(X))));
}
GETTER(require_rational_unpair,"definition.rational.ratUnpair.v1","ratUnpair",1,rational_unpair)
static Symbol rational_numerator(DefinitionState *s) {
  Operations o=operations(s);Symbol unpair=require_rational_unpair(s);
  return E(P0(U(unpair,R(X))));
}
GETTER(require_rational_numerator,"definition.rational.ratNumerator.v1","ratNumerator",1,rational_numerator)
static Symbol rational_denominator(DefinitionState *s) {
  Operations o=operations(s);Symbol unpair=require_rational_unpair(s);
  return E(P1(U(unpair,R(X))));
}
GETTER(require_rational_denominator,"definition.rational.ratDenominator.v1","ratDenominator",1,rational_denominator)
static Symbol rational_pair_valid(DefinitionState *s) {
  Operations o=operations(s);Symbol integer=require_integer(s),positive=require_positive_natural(s);
  Symbol code=require_rational_pair(s),num=require_rational_numerator(s),den=require_rational_denominator(s);
  return E(AND(INT(NUM(R(X))),AND(POS(DEN(R(X))),EQ(R(X),CODE(NUM(R(X)),DEN(R(X)))))));
}
GETTER(require_rational_pair_valid,"definition.rational.ratPairValid.v1","ratPairValid",1,rational_pair_valid)
static Symbol rational_equivalent(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rational_pair_valid(s),mul=require_integer_mul(s);
  Symbol num=require_rational_numerator(s),den=require_rational_denominator(s);
  return E(AND(AND(VALID(R(X)),VALID(R(Y))),EQ(MUL(NUM(R(X)),DEN(R(Y))),MUL(NUM(R(Y)),DEN(R(X))))));
}
GETTER(require_rational_equivalent,"definition.rational.ratEquivalent.v1","ratEquivalent",2,rational_equivalent)
/* Raw operations deliberately do not call toRat: equivalence proofs can
 * calculate on any valid representation and normalize only their result. */
static Symbol rational_pair_add(DefinitionState *s) {
  Symbol num=require_rational_numerator(s),den=require_rational_denominator(s);
  Symbol add=require_integer_add(s),mul=require_integer_mul(s),code=require_rational_pair(s);
  return E(CODE(ADD(MUL(NUM(R(X)),DEN(R(Y))),MUL(NUM(R(Y)),DEN(R(X)))),MUL(DEN(R(X)),DEN(R(Y)))));
}
GETTER(require_rational_pair_add,"definition.rational.ratPairAdd.v1","ratPairAdd",2,rational_pair_add)
static Symbol rational_pair_mul(DefinitionState *s) {
  Symbol num=require_rational_numerator(s),den=require_rational_denominator(s);
  Symbol mul=require_integer_mul(s),code=require_rational_pair(s);
  return E(CODE(MUL(NUM(R(X)),NUM(R(Y))),MUL(DEN(R(X)),DEN(R(Y)))));
}
GETTER(require_rational_pair_mul,"definition.rational.ratPairMul.v1","ratPairMul",2,rational_pair_mul)
static Symbol rational_pair_neg(DefinitionState *s) {
  Symbol num=require_rational_numerator(s),den=require_rational_denominator(s);
  Symbol neg=require_integer_neg(s),code=require_rational_pair(s);
  return E(CODE(NEG(NUM(R(X))),DEN(R(X))));
}
GETTER(require_rational_pair_neg,"definition.rational.ratPairNeg.v1","ratPairNeg",1,rational_pair_neg)
static Symbol rational_pair_inv(DefinitionState *s) {
  Operations o=operations(s);Symbol num=require_rational_numerator(s),den=require_rational_denominator(s);
  Symbol natural=require_natural(s),neg=require_integer_neg(s),abs=require_integer_abs(s),code=require_rational_pair(s);
  /* Zero must be handled before forming a fraction: its inverse cannot
   * have a zero denominator. Nonzero numerators move their sign upstairs. */
  return E(ITE(EQ(NUM(R(X)),ZERO),ZERO,
    CODE(ITE(U(natural,NUM(R(X))),DEN(R(X)),NEG(DEN(R(X)))),U(abs,NUM(R(X))))));
}
GETTER(require_rational_pair_inv,"definition.rational.ratPairInv.v1","ratPairInv",1,rational_pair_inv)
static Symbol rational_pair_pos(DefinitionState *s) {
  Symbol num=require_rational_numerator(s),den=require_rational_denominator(s);
  Symbol natural_part=require_to_nat(s),code=require_rational_pair(s);
  return E(CODE(U(natural_part,NUM(R(X))),DEN(R(X))));
}
GETTER(require_rational_pair_pos,"definition.rational.ratPairPos.v1","ratPairPos",1,rational_pair_pos)
static Symbol rational_least_denominator(DefinitionState *s) {
  Operations o=operations(s);Symbol minimum=require_membership_minimum(s),positive=require_positive_natural(s),integer=require_integer(s);
  Symbol num=require_rational_numerator(s),den=require_rational_denominator(s),mul=require_integer_mul(s);
  /* d>0 and exists n integer: n*den(X)=num(X)*d. Under n, lift both
   * the original input X and the outer denominator d across the new binder. */
  return E(U(minimum,AND(POS(B),EX(AND(INT(B),EQ(MUL(B,DEN(L(L(R(X))))),MUL(NUM(L(L(R(X)))),L(B))))))));
}
GETTER(require_rational_least_denominator,"definition.rational.ratLeastDenominator.v1","ratLeastDenominator",1,rational_least_denominator)
static Symbol rational_normalize(DefinitionState *s) {
  Operations o=operations(s);Symbol least=require_rational_least_denominator(s),integer=require_integer(s);
  Symbol num=require_rational_numerator(s),den=require_rational_denominator(s),mul=require_integer_mul(s),code=require_rational_pair(s);
  /* The numerator at a fixed positive denominator is unique. Choice here is
   * just a projection of that unique witness, not an arbitrary representative. */
  return E(CODE(CHOOSE(AND(INT(B),EQ(MUL(B,DEN(L(R(X)))),MUL(NUM(L(R(X))),U(least,L(R(X))))))),U(least,R(X))));
}
GETTER(require_rational_normalize,"definition.rational.ratNormalize.v1","ratNormalize",1,rational_normalize)
static Symbol rational(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rational_pair_valid(s),normal=require_rational_normalize(s);
  return E(AND(VALID(R(X)),EQ(R(X),NORM(R(X)))));
}
GETTER(require_rational,"definition.rational.rational.v1","rational",1,rational)
static Symbol to_rat(DefinitionState *s) {
  Operations o=operations(s);Symbol rational=require_rational(s);
  return E(ITE(RAT(R(X)),R(X),ZERO));
}
GETTER(require_to_rat,"definition.rational.toRat.v1","toRat",1,to_rat)
static Symbol rational_neg(DefinitionState *s) {
  Symbol to=require_to_rat(s),normal=require_rational_normalize(s),raw=require_rational_pair_neg(s);
  return E(NORM(U(raw,T(R(X)))));
}
GETTER(require_rational_neg,"definition.rational.ratNeg.v2","ratNeg",1,rational_neg)
static Symbol rational_add(DefinitionState *s) {
  Symbol to=require_to_rat(s),normal=require_rational_normalize(s),raw=require_rational_pair_add(s);
  return E(NORM(A(raw,T(R(X)),T(R(Y)))));
}
GETTER(require_rational_add,"definition.rational.ratAdd.v2","ratAdd",2,rational_add)
static Symbol rational_sub(DefinitionState *s) {
  Symbol add=require_rational_add(s),neg=require_rational_neg(s);
  return E(ADD(R(X),NEG(R(Y))));
}
GETTER(require_rational_sub,"definition.rational.ratSub.v3","ratSub",2,rational_sub)
static Symbol rational_mul(DefinitionState *s) {
  Symbol to=require_to_rat(s),normal=require_rational_normalize(s),raw=require_rational_pair_mul(s);
  return E(NORM(A(raw,T(R(X)),T(R(Y)))));
}
GETTER(require_rational_mul,"definition.rational.ratMul.v2","ratMul",2,rational_mul)
static Symbol rational_inv(DefinitionState *s) {
  Symbol to=require_to_rat(s),normal=require_rational_normalize(s),raw=require_rational_pair_inv(s);
  return E(NORM(U(raw,T(R(X)))));
}
GETTER(require_rational_inv,"definition.rational.ratInv.v2","ratInv",1,rational_inv)
static Symbol rational_div(DefinitionState *s) {
  Symbol mul=require_rational_mul(s),inv=require_rational_inv(s);
  return E(MUL(R(X),INV(R(Y))));
}
GETTER(require_rational_div,"definition.rational.ratDiv.v3","ratDiv",2,rational_div)
static Symbol rational_pos(DefinitionState *s) {
  Symbol to=require_to_rat(s),normal=require_rational_normalize(s),raw=require_rational_pair_pos(s);
  return E(NORM(U(raw,T(R(X)))));
}
GETTER(require_rational_pos,"definition.rational.ratPos.v2","ratPos",1,rational_pos)
static Symbol rational_min(DefinitionState *s) {
  Symbol to=require_to_rat(s),sub=require_rational_sub(s),part=require_rational_pos(s);
  return E(SUB(T(R(X)),PART(SUB(T(R(X)),T(R(Y))))));
}
GETTER(require_rational_min,"definition.rational.ratMin.v3","ratMin",2,rational_min)
static Symbol rational_max(DefinitionState *s) {
  Symbol neg=require_rational_neg(s),min=require_rational_min(s);
  return E(NEG(MIN(NEG(R(X)),NEG(R(Y)))));
}
GETTER(require_rational_max,"definition.rational.ratMax.v3","ratMax",2,rational_max)

static Symbol rational_le(DefinitionState *s) {
  Operations o=operations(s);Symbol min=require_rational_min(s),to=require_to_rat(s);
  return E(EQ(MIN(R(X),R(Y)),T(R(X))));
}
GETTER(require_rational_le,"definition.rational.ratLe.v1","ratLe",2,rational_le)
static Symbol rational_less(DefinitionState *s) {
  Operations o=operations(s);Symbol le=require_rational_le(s);
  return E(NOT(A(le,R(Y),R(X))));
}
GETTER(require_rational_less,"definition.rational.ratLess.v1","ratLess",2,rational_less)

/* A symmetric density witness, using only rational operations. */
static Symbol rational_midpoint(DefinitionState *s) {
  Operations o=operations(s);Symbol add=require_rational_add(s),mul=require_rational_mul(s);
  Symbol div=require_rational_div(s),two=definition_symbol(s,"set.Two");
  return E(MUL(ADD(R(X),R(Y)),A(div,ONE,R(two))));
}
GETTER(require_rational_midpoint,"definition.rational.ratMidpoint.v1","ratMidpoint",2,rational_midpoint)

#include "rational-challenges.inc"
