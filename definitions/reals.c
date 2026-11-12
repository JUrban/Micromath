#include <string.h>
#include "reals.h"
#include "rationals.h"
#include "number-sets.h"
#include "universes.h"
#include "auxiliary.h"
#include "number-expressions.h"

/* Every entry checks the foundation, including metadata cache hits. */
#define GET(fn,name,arity,body) \
Symbol fn(DefinitionState *s) { \
  definition_require_universe(s); \
  static const DefinitionRecipe r={"definition.real." name ".v1",name,arity,0,body,NULL}; \
  return definition_require(s,&r); \
}
static Symbol rational_cut(DefinitionState *s) {
  Operations o=operations(s);Symbol q=require_rational_set(s),select=require_select(s);
  Symbol less=require_rational_less(s);
  return E(SELECT(R(q),A(less,B,L(R(X)))));
}
GET(require_rational_cut,"rationalCut",1,rational_cut)
static Symbol dedekind_cut(DefinitionState *s) {
  Operations o=operations(s);Symbol q=require_rational_set(s),less=require_rational_less(s);
  /* Lower closure uses a single paired universal quantifier. */
  const DefinitionExpr *lower=AI(AND(IN(P0(B),L(R(X))),AND(IN(P1(B),R(q)),A(less,P1(B),P0(B)))),IN(P1(B),L(R(X))));
  const DefinitionExpr *open=AI(IN(B,L(R(X))),EA(IN(B,L(L(R(X)))),A(less,L(B),B)));
  return E(AND(SUBSET(R(X),R(q)),AND(NOT(EQ(R(X),ZERO)),AND(NOT(EQ(R(X),R(q))),AND(lower,open)))));
}
GET(require_dedekind_cut,"dedekindCut",1,dedekind_cut)
static Symbol dedekind_cuts(DefinitionState *s) {
  Operations o=operations(s);Symbol q=require_rational_set(s),select=require_select(s);
  Symbol power=definition_symbol(s,"set.Powerset"),cut=require_dedekind_cut(s);
  return E(SELECT(U(power,R(q)),U(cut,B)));
}
GET(require_dedekind_cuts,"dedekindCuts",0,dedekind_cuts)
static Symbol cut_rational(DefinitionState *s) {
  Operations o=operations(s);Symbol q=require_rational_set(s),cut=require_rational_cut(s);
  return E(EA(IN(B,R(q)),EQ(U(cut,B),L(R(X)))));
}
GET(require_cut_rational,"cutRational",1,cut_rational)
static Symbol real_encode(DefinitionState *s) {
  Operations o=operations(s);Symbol q=require_rational_set(s),cut=require_rational_cut(s);
  Symbol valid=require_dedekind_cut(s),is_rat=require_cut_rational(s),k=require_kuratowski_pair(s);
  const DefinitionExpr *witness=CHOOSE(AND(IN(B,R(q)),EQ(U(cut,B),L(R(X)))));
  return E(ITE(U(valid,R(X)),ITE(U(is_rat,R(X)),witness,A(k,R(q),R(X))),ZERO));
}
GET(require_real_encode,"realEncode",1,real_encode)
static Symbol real_predicate(DefinitionState *s) {
  Operations o=operations(s);Symbol q=require_rational_set(s),rat=require_rational(s);
  Symbol unpair=require_kuratowski_unpair(s),k=require_kuratowski_pair(s);
  Symbol valid=require_dedekind_cut(s),is_rat=require_cut_rational(s);
  const DefinitionExpr *d=P1(U(unpair,R(X)));
  return E(OR(U(rat,R(X)),AND(EQ(R(X),A(k,R(q),d)),AND(U(valid,d),NOT(U(is_rat,d))))));
}
GET(require_real,"real",1,real_predicate)
static Symbol to_real(DefinitionState *s) {
  Operations o=operations(s);Symbol real=require_real(s);
  return E(ITE(U(real,R(X)),R(X),ZERO));
}
GET(require_to_real,"toReal",1,to_real)
static Symbol real_cut(DefinitionState *s) {
  Operations o=operations(s);Symbol to=require_to_real(s),rat=require_rational(s);
  Symbol cut=require_rational_cut(s),unpair=require_kuratowski_unpair(s);
  const DefinitionExpr *x=U(to,R(X));
  return E(ITE(U(rat,x),U(cut,x),P1(U(unpair,x))));
}
GET(require_real_cut,"realCut",1,real_cut)
static Symbol real_set(DefinitionState *s) {
  Operations o=operations(s);Symbol cuts=require_dedekind_cuts(s),encode=require_real_encode(s);
  Symbol image=definition_symbol(s,"set.Image");
  return E(A(image,R(cuts),U(encode,B)));
}
GET(require_real_set,"reals",0,real_set)

/* Raw cut arithmetic. Witnesses in binary operations are paired, not nested. */
static Symbol real_sum_lower_set(DefinitionState *s) {
  Operations o=operations(s);Symbol add=require_rational_add(s),cut=require_real_cut(s);
  Symbol product=definition_symbol(s,"set.CartProd"),image=definition_symbol(s,"set.Image"),bigunion=definition_symbol(s,"set.Bigunion");
  return E(U(bigunion,A(image,A(image,A(product,R(X),R(Y)),A(add,P0(B),P1(B))),U(cut,B))));
}
GET(require_real_sum_lower_set,"realSumLowerSet",2,real_sum_lower_set)
static Symbol real_neg_family(DefinitionState *s) {
  Operations o=operations(s);Symbol q=require_rational_set(s),select=require_select(s),neg=require_rational_neg(s);
  Symbol image=definition_symbol(s,"set.Image");
  return E(A(image,SELECT(R(q),NOT(IN(B,L(R(X))))),U(neg,B)));
}
GET(require_real_neg_family,"realNegFamily",1,real_neg_family)
static Symbol real_neg_lower_set(DefinitionState *s) {
  Operations o=operations(s);Symbol family=require_real_neg_family(s),cut=require_real_cut(s);
  Symbol image=definition_symbol(s,"set.Image"),bigunion=definition_symbol(s,"set.Bigunion");
  return E(U(bigunion,A(image,U(family,R(X)),U(cut,B))));
}
GET(require_real_neg_lower_set,"realNegLowerSet",1,real_neg_lower_set)
/* The lower set of the supremum's rational approximation family. This is
 * the very union used by realSup, not a second selection-based product. */
static Symbol real_product_lower_set(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s);
  Symbol mul=require_rational_mul(s),less=require_rational_less(s),cut=require_real_cut(s);
  Symbol product=definition_symbol(s,"set.CartProd"),image=definition_symbol(s,"set.Image");
  Symbol singleton=definition_symbol(s,"set.Singleton"),join=definition_symbol(s,"set.Union2");
  Symbol bigunion=definition_symbol(s,"set.Bigunion");
  const DefinitionExpr *positive=AND(A(less,ZERO,P0(B)),A(less,ZERO,P1(B)));
  const DefinitionExpr *values=A(image,SELECT(A(product,R(X),R(Y)),positive),A(mul,P0(B),P1(B)));
  return E(U(bigunion,A(image,A(join,U(singleton,ZERO),values),U(cut,B))));
}
GET(require_real_product_lower_set,"realProductLowerSet",2,real_product_lower_set)
static Symbol real_inverse_family(DefinitionState *s) {
  Operations o=operations(s);Symbol q=require_rational_set(s),select=require_select(s);
  Symbol inv=require_rational_inv(s),less=require_rational_less(s);
  Symbol image=definition_symbol(s,"set.Image"),join=definition_symbol(s,"set.Union2"),singleton=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *domain=SELECT(R(q),AND(A(less,ZERO,B),NOT(IN(B,L(R(X))))));
  return E(A(join,U(singleton,ZERO),A(image,domain,U(inv,B))));
}
GET(require_real_inverse_family,"realInverseFamily",1,real_inverse_family)
static Symbol real_inverse_lower_set(DefinitionState *s) {
  Operations o=operations(s);Symbol family=require_real_inverse_family(s),cut=require_real_cut(s);
  Symbol image=definition_symbol(s,"set.Image"),bigunion=definition_symbol(s,"set.Bigunion");
  return E(U(bigunion,A(image,U(family,R(X)),U(cut,B))));
}
GET(require_real_inverse_lower_set,"realInverseLowerSet",1,real_inverse_lower_set)
static Symbol real_add(DefinitionState *s) {
  Operations o=operations(s);Symbol sup=require_real_sup_over(s),cut=require_real_cut(s);
  Symbol product=definition_symbol(s,"set.CartProd"),add=require_rational_add(s);
  return E(A(sup,A(product,U(cut,R(X)),U(cut,R(Y))),A(add,P0(B),P1(B))));
}
Symbol require_real_add(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.real.realAdd.v2","realAdd",2,0,real_add,NULL};
  return definition_require(s,&r);
}
static Symbol real_min(DefinitionState *s) {
  Symbol neg=require_real_neg(s),max=require_real_max(s);
  return E(U(neg,A(max,U(neg,R(X)),U(neg,R(Y)))));
}
Symbol require_real_min(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.real.realMin.v2","realMin",2,0,real_min,NULL};
  return definition_require(s,&r);
}
static Symbol real_max(DefinitionState *s) {
  Symbol sup=require_real_sup(s),to=require_to_real(s),upair=definition_symbol(s,"set.Upair");
  return E(U(sup,A(upair,U(to,R(X)),U(to,R(Y)))));
}
Symbol require_real_max(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.real.realMax.v3","realMax",2,0,real_max,NULL};
  return definition_require(s,&r);
}
static Symbol real_neg(DefinitionState *s) {
  Symbol cut=require_real_cut(s),sup=require_real_sup(s),family=require_real_neg_family(s);
  return E(U(sup,U(family,U(cut,R(X)))));
}
Symbol require_real_neg(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.real.realNeg.v2","realNeg",1,0,real_neg,NULL};
  return definition_require(s,&r);
}
static Symbol real_sub(DefinitionState *s) {
  Symbol add=require_real_add(s),neg=require_real_neg(s);
  return E(A(add,R(X),U(neg,R(Y))));
}
GET(require_real_sub,"realSub",2,real_sub)
static Symbol real_pos(DefinitionState *s) {
  Operations o=operations(s);Symbol max=require_real_max(s);
  return E(A(max,R(X),ZERO));
}
GET(require_real_pos,"realPos",1,real_pos)
static Symbol real_positive_mul(DefinitionState *s) {
  Operations o=operations(s);
  Symbol pos=require_real_pos(s),cut=require_real_cut(s),sup=require_real_sup(s);
  Symbol mul=require_rational_mul(s),less=require_rational_less(s),select=require_select(s);
  Symbol product=definition_symbol(s,"set.CartProd"),image=definition_symbol(s,"set.Image");
  Symbol singleton=definition_symbol(s,"set.Singleton"),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *domain=A(product,U(cut,U(pos,R(X))),U(cut,U(pos,R(Y))));
  const DefinitionExpr *positive=AND(A(less,ZERO,P0(B)),A(less,ZERO,P1(B)));
  const DefinitionExpr *values=A(image,SELECT(domain,positive),A(mul,P0(B),P1(B)));
  return E(U(sup,A(join,U(singleton,ZERO),values)));
}
Symbol require_real_positive_mul(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.real.realPositiveMul.v2","realPositiveMul",2,0,real_positive_mul,NULL};
  return definition_require(s,&r);
}
static Symbol real_mul(DefinitionState *s) {
  Symbol mul=require_real_positive_mul(s),neg=require_real_neg(s),add=require_real_add(s),sub=require_real_sub(s);
  const DefinitionExpr *nx=U(neg,R(X)),*ny=U(neg,R(Y));
  return E(A(sub,A(add,A(mul,R(X),R(Y)),A(mul,nx,ny)),A(add,A(mul,R(X),ny),A(mul,nx,R(Y)))));
}
GET(require_real_mul,"realMul",2,real_mul)
static Symbol real_le(DefinitionState *s) {
  Operations o=operations(s);Symbol max=require_real_max(s),to=require_to_real(s);
  return E(EQ(A(max,R(X),R(Y)),U(to,R(Y))));
}
Symbol require_real_le(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.real.realLe.v2","realLe",2,0,real_le,NULL};
  return definition_require(s,&r);
}
static Symbol real_less(DefinitionState *s) {
  Operations o=operations(s);Symbol le=require_real_le(s);
  return E(NOT(A(le,R(Y),R(X))));
}
GET(require_real_less,"realLess",2,real_less)
static Symbol real_inv(DefinitionState *s) {
  Operations o=operations(s);Symbol to=require_to_real(s),cut=require_real_cut(s),sup=require_real_sup(s);
  Symbol inv=require_real_inverse_family(s),neg=require_real_neg(s),less=require_real_less(s);
  const DefinitionExpr *positive=U(sup,U(inv,U(cut,R(X))));
  const DefinitionExpr *negative=U(neg,U(sup,U(inv,U(cut,U(neg,R(X))))));
  return E(ITE(EQ(U(to,R(X)),ZERO),ZERO,ITE(A(less,ZERO,R(X)),positive,negative)));
}
Symbol require_real_inv(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.real.realInv.v2","realInv",1,0,real_inv,NULL};
  return definition_require(s,&r);
}
static Symbol real_div(DefinitionState *s) {
  Symbol mul=require_real_mul(s),inv=require_real_inv(s);
  return E(A(mul,R(X),U(inv,R(Y))));
}
GET(require_real_div,"realDiv",2,real_div)
/* realUpperBound(S,y) also verifies that S consists of reals. */
static Symbol real_upper_bound(DefinitionState *s) {
  Operations o=operations(s);Symbol reals=require_real_set(s),le=require_real_le(s);
  return E(AND(SUBSET(R(X),R(reals)),AI(IN(B,L(R(X))),A(le,B,L(R(Y))))));
}
GET(require_real_upper_bound,"realUpperBound",2,real_upper_bound)
static Symbol real_sup_defined(DefinitionState *s) {
  Operations o=operations(s);Symbol upper=require_real_upper_bound(s);
  return E(AND(NOT(EQ(R(X),ZERO)),EX(A(upper,L(R(X)),B))));
}
GET(require_real_sup_defined,"realSupDefined",1,real_sup_defined)
static Symbol real_sup(DefinitionState *s) {
  Operations o=operations(s);Symbol cut=require_real_cut(s),enc=require_real_encode(s);
  Symbol image=definition_symbol(s,"set.Image"),bigunion=definition_symbol(s,"set.Bigunion");
  return E(U(enc,U(bigunion,A(image,R(X),U(cut,B)))));
}
Symbol require_real_sup(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.real.realSup.v2","realSup",1,0,real_sup,NULL};
  return definition_require(s,&r);
}
/* Indexed supremum shares the set interface; only its body binds. */
static Symbol real_sup_over(DefinitionState *s) {
  Symbol sup=require_real_sup(s);
  Symbol image=definition_symbol(s,"set.Image");
  return E(U(sup,A(image,R(X),R(Y))));
}
Symbol require_real_sup_over(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.real.realSupOver.v1","realSupOver",2,2,real_sup_over,NULL};
  return definition_require(s,&r);
}
#include "real-challenges.inc"
