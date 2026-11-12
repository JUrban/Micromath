#include <string.h>
#include "complex.h"
#include "reals.h"
#include "pairs.h"
#include "universes.h"
#include "number-expressions.h"
#define GET(fn,name,arity,body) \
Symbol fn(DefinitionState *s) { \
  definition_require_universe(s); \
  static const DefinitionRecipe r={"definition.complex." name ".v1",name,arity,0,body,NULL}; \
  return definition_require(s,&r); \
}
static Symbol complex_pair(DefinitionState *s) {
  Operations o=operations(s);Symbol to=require_to_real(s),k=require_kuratowski_pair(s),reals=require_real_set(s);
  const DefinitionExpr *a=U(to,R(X)),*b=U(to,R(Y));
  return E(ITE(EQ(b,ZERO),a,A(k,R(reals),A(k,a,b))));
}
GET(require_complex_pair,"cpxPair",2,complex_pair)
/* Raw payload is only observed behind the validity/real tests below. */
static Symbol complex_payload(DefinitionState *s) {
  Operations o=operations(s);Symbol unpair=require_kuratowski_unpair(s);
  return E(U(unpair,P1(U(unpair,R(X)))));
}
GET(require_complex_payload,"cpxPayload",1,complex_payload)
static Symbol complex_predicate(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s),payload=require_complex_payload(s),k=require_kuratowski_pair(s),reals=require_real_set(s);
  const DefinitionExpr *a=P0(U(payload,R(X))),*b=P1(U(payload,R(X)));
  return E(OR(U(real,R(X)),AND(AND(U(real,a),U(real,b)),AND(NOT(EQ(b,ZERO)),EQ(R(X),A(k,R(reals),A(k,a,b)))))));
}
GET(require_complex,"complex",1,complex_predicate)
static Symbol to_complex(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_complex(s);
  return E(ITE(U(valid,R(X)),R(X),ZERO));
}
GET(require_to_cpx,"toCpx",1,to_complex)
static Symbol real_part(DefinitionState *s) {
  Operations o=operations(s);Symbol to=require_to_cpx(s),real=require_real(s),payload=require_complex_payload(s);
  const DefinitionExpr *x=U(to,R(X));
  return E(ITE(U(real,x),x,P0(U(payload,x))));
}
GET(require_complex_real_part,"realPart",1,real_part)
static Symbol imaginary_part(DefinitionState *s) {
  Operations o=operations(s);Symbol to=require_to_cpx(s),real=require_real(s),payload=require_complex_payload(s);
  const DefinitionExpr *x=U(to,R(X));
  return E(ITE(U(real,x),ZERO,P1(U(payload,x))));
}
GET(require_complex_imag_part,"imagPart",1,imaginary_part)
static Symbol complex_set(DefinitionState *s) {
  Operations o=operations(s);Symbol reals=require_real_set(s),pair=require_complex_pair(s);
  Symbol product=definition_symbol(s,"set.CartProd"),image=definition_symbol(s,"set.Image");
  return E(A(image,A(product,R(reals),R(reals)),A(pair,P0(B),P1(B))));
}
GET(require_complex_set,"complexes",0,complex_set)
static Symbol imaginary_unit(DefinitionState *s) {
  Operations o=operations(s);Symbol pair=require_complex_pair(s);
  return E(A(pair,ZERO,ONE));
}
GET(require_imaginary_unit,"imaginaryUnit",0,imaginary_unit)
#define COORDS Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),pair=require_complex_pair(s)
#define RE(x) U(re,x)
#define IM(x) U(im,x)
#define CP(x,y) A(pair,x,y)
static Symbol complex_add(DefinitionState *s) {
  COORDS;Symbol add=require_real_add(s);
  return E(CP(A(add,RE(R(X)),RE(R(Y))),A(add,IM(R(X)),IM(R(Y)))));
}
GET(require_complex_add,"cpxAdd",2,complex_add)
static Symbol complex_neg(DefinitionState *s) {
  COORDS;Symbol neg=require_real_neg(s);
  return E(CP(U(neg,RE(R(X))),U(neg,IM(R(X)))));
}
GET(require_complex_neg,"cpxNeg",1,complex_neg)
static Symbol complex_sub(DefinitionState *s) {
  Symbol add=require_complex_add(s),neg=require_complex_neg(s);
  return E(A(add,R(X),U(neg,R(Y))));
}
GET(require_complex_sub,"cpxSub",2,complex_sub)
static Symbol complex_mul(DefinitionState *s) {
  COORDS;Symbol add=require_real_add(s),sub=require_real_sub(s),mul=require_real_mul(s);
  return E(CP(A(sub,A(mul,RE(R(X)),RE(R(Y))),A(mul,IM(R(X)),IM(R(Y)))),A(add,A(mul,RE(R(X)),IM(R(Y))),A(mul,IM(R(X)),RE(R(Y))))));
}
GET(require_complex_mul,"cpxMul",2,complex_mul)
static Symbol complex_conj(DefinitionState *s) {
  COORDS;Symbol neg=require_real_neg(s);
  return E(CP(RE(R(X)),U(neg,IM(R(X)))));
}
GET(require_complex_conj,"cpxConj",1,complex_conj)
static Symbol complex_norm_squared(DefinitionState *s) {
  Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),add=require_real_add(s),mul=require_real_mul(s);
  return E(A(add,A(mul,RE(R(X)),RE(R(X))),A(mul,IM(R(X)),IM(R(X)))));
}
GET(require_complex_norm_squared,"cpxNormSquared",1,complex_norm_squared)
static Symbol complex_inv(DefinitionState *s) {
  COORDS;Symbol norm=require_complex_norm_squared(s),div=require_real_div(s),neg=require_real_neg(s);
  return E(CP(A(div,RE(R(X)),U(norm,R(X))),U(neg,A(div,IM(R(X)),U(norm,R(X))))));
}
GET(require_complex_inv,"cpxInv",1,complex_inv)
static Symbol complex_div(DefinitionState *s) {
  Symbol mul=require_complex_mul(s),inv=require_complex_inv(s);
  return E(A(mul,R(X),U(inv,R(Y))));
}
GET(require_complex_div,"cpxDiv",2,complex_div)
#include "complex-challenges.inc"
