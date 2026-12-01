#include <string.h>
#include "arithmetic.h"
#include "auxiliary.h"
#include "functions.h"
#include "set-theory.h"
/* Negative integers are singleton(n), n a positive natural. No infinity,
 * universe, literal, or arithmetic axioms are used. All operation inputs are
 * normalized; bodies of naturalRecursion receive (index,previous value). */
#define R(s) (&(DefinitionExpr){(s),NULL,NULL})
#define A(f,x,y) (&(DefinitionExpr){(f),(x),(y)})
#define U(f,x) (&(DefinitionExpr){(f),(x),NULL})
#define B R(o.bvar)
#define L(x) U(o.lift,x)
#define P0(x) U(o.p0,x)
#define P1(x) U(o.p1,x)
#define AND(x,y) A(o.and,x,y)
#define OR(x,y) A(o.or,x,y)
#define NOT(x) U(o.not,x)
#define IMP(x,y) A(o.impl,x,y)
#define EQ(x,y) A(o.eq,x,y)
#define IN(x,y) A(o.in,x,y)
#define PAIR(x,y) A(o.pair,x,y)
#define ITE(c,a,b) A(o.ite,c,PAIR(a,b))
#define ZERO R(o.empty)
typedef struct { Symbol and,or,not,impl,eq,in,pair,p0,p1,empty,truth,bvar,lift,singleton,bigunion,ite; } Operations;
static Operations operations(DefinitionState *s) {
#define S(k) definition_symbol(s,k)
  return (Operations){S("bool.And"),S("bool.Or"),S("bool.Not"),S("bool.Impl"),S("eq.Eq"),S("set.In"),
    S("bool.Pair"),S("bool.P0"),S("bool.P1"),S("bool.False"),S("bool.True"),S("context.Bvar0"),
    S("context.Lift"),S("set.Singleton"),S("set.Bigunion"),S("ite.Ite")};
#undef S
}
#define Nat(x) U(sNat,x)
#define Succ(x) U(sSucc,x)
#define Rec(x,y) A(sRec,x,y)
#define ToNat(x) U(sToNat,x)
#define Int(x) U(sInt,x)
#define ToInt(x) U(sToInt,x)
#define Negative(x) U(sNegative,x)
#define Abs(x) U(sAbs,x)
#define Neg(x) U(sNeg,x)
#define Next(x) U(sNext,x)
#define Prev(x) U(sPrev,x)
#define AddNat(x,y) A(sAddNat,x,y)
#define Add(x,y) A(sAdd,x,y)
#define Sub(x,y) A(sSub,x,y)
#define MulNat(x,y) A(sMulNat,x,y)
#define Mul(x,y) A(sMul,x,y)
#define Pow(x,y) A(sPow,x,y)
#define Less(x,y) A(sLess,x,y)
#define Min(x,y) A(sMin,x,y)
#define Max(x,y) A(sMax,x,y)
/* Rounded parity of the normalized natural input. The outer rounding makes
 * the Boolean interface unconditional without a separate induction theorem. */
static Symbol build_NatParity(DefinitionState *s) {
  Operations o=operations(s);Symbol rec=require_natural_recursion(s),normalize=require_to_nat(s),round=definition_symbol(s,"ite.RoundBool");
  return definition_expression(s,U(round,A(rec,PAIR(ZERO,U(normalize,R(X))),NOT(P1(B)))));
}
Symbol require_natural_parity(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.natParity.v1","natParity",1,0,build_NatParity,NULL};
  return definition_require(s,&r);
}
static Symbol challenge_nat_parity_zero(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_natural_parity(s);
  return definition_expression(s,EQ(U(parity,ZERO),ZERO));
}
static Symbol challenge_nat_parity_normalize(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_natural_parity(s),normalize=require_to_nat(s);
  return definition_expression(s,EQ(U(parity,U(normalize,R(X))),U(parity,R(X))));
}
static Symbol challenge_nat_parity_step(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_natural_parity(s),next=require_natural_successor(s);
  return definition_expression(s,EQ(U(parity,U(next,R(X))),NOT(U(parity,R(X)))));
}
static Symbol challenge_nat_parity_two_steps(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_natural_parity(s),next=require_natural_successor(s);
  return definition_expression(s,EQ(U(parity,U(next,U(next,R(X)))),U(parity,R(X))));
}
static Symbol challenge_nat_parity_add(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_natural_parity(s),add=require_integer_add(s),normalize=require_to_nat(s),xor=require_xor(s);
  return definition_expression(s,EQ(U(parity,A(add,U(normalize,R(X)),U(normalize,R(Y)))),A(xor,U(parity,R(X)),U(parity,R(Y)))));
}
static Symbol challenge_nat_parity_rounded(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_natural_parity(s),round=definition_symbol(s,"ite.RoundBool");
  return definition_expression(s,EQ(U(round,U(parity,R(X))),U(parity,R(X))));
}
static Symbol build_Int(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s);
  return definition_expression(s,OR(Nat(R(X)),AND(Nat(U(o.bigunion,R(X))),AND(NOT(EQ(U(o.bigunion,R(X)),ZERO)),EQ(R(X),U(o.singleton,U(o.bigunion,R(X))))))));
}
Symbol require_integer(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.integer.v1","integer",1,0,build_Int,NULL};
  return definition_require(s,&r);
}
static Symbol build_ToInt(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sInt=require_integer(s);
  return definition_expression(s,ITE(Int(R(X)),R(X),ZERO));
}
Symbol require_to_int(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.toInt.v1","toInt",1,0,build_ToInt,NULL};
  return definition_require(s,&r);
}
static Symbol build_Negative(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sToNat=require_to_nat(s);
  return definition_expression(s,ITE(EQ(ToNat(R(X)),ZERO),ZERO,U(o.singleton,ToNat(R(X)))));
}
Symbol require_negative_natural(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.negativeNat.v1","negativeNat",1,0,build_Negative,NULL};
  return definition_require(s,&r);
}
static Symbol build_Abs(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s);
  Symbol sToInt=require_to_int(s);
  return definition_expression(s,ITE(Nat(ToInt(R(X))),ToInt(R(X)),U(o.bigunion,ToInt(R(X)))));
}
Symbol require_integer_abs(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.intAbs.v1","intAbs",1,0,build_Abs,NULL};
  return definition_require(s,&r);
}
static Symbol build_Neg(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s);
  Symbol sToInt=require_to_int(s);
  Symbol sNegative=require_negative_natural(s);
  return definition_expression(s,ITE(Nat(ToInt(R(X))),Negative(ToInt(R(X))),U(o.bigunion,ToInt(R(X)))));
}
Symbol require_integer_neg(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.intNeg.v1","intNeg",1,0,build_Neg,NULL};
  return definition_require(s,&r);
}
static Symbol build_Next(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s);
  Symbol sSucc=require_successor(s);
  Symbol sToInt=require_to_int(s);
  Symbol sNegative=require_negative_natural(s);
  return definition_expression(s,ITE(Nat(ToInt(R(X))),Succ(ToInt(R(X))),Negative(U(o.bigunion,U(o.bigunion,ToInt(R(X)))))));
}
Symbol require_integer_successor(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.intSucc.v1","intSucc",1,0,build_Next,NULL};
  return definition_require(s,&r);
}
static Symbol build_Prev(DefinitionState *s) {
  Symbol sNeg=require_integer_neg(s);
  Symbol sNext=require_integer_successor(s);
  return definition_expression(s,Neg(Next(Neg(R(X)))));
}
Symbol require_integer_predecessor(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.intPrev.v1","intPrev",1,0,build_Prev,NULL};
  return definition_require(s,&r);
}
static Symbol build_AddNat(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sRec=require_natural_recursion(s);
  Symbol sToNat=require_to_nat(s);
  Symbol sToInt=require_to_int(s);
  Symbol sNext=require_integer_successor(s);
  return definition_expression(s,Rec(PAIR(ToInt(R(X)),ToNat(R(Y))),Next(U(o.p1,B))));
}
Symbol require_integer_nat_add(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.intNatAdd.v1","intNatAdd",2,0,build_AddNat,NULL};
  return definition_require(s,&r);
}
static Symbol build_Add(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s);
  Symbol sToInt=require_to_int(s);
  Symbol sAbs=require_integer_abs(s);
  Symbol sNeg=require_integer_neg(s);
  Symbol sAddNat=require_integer_nat_add(s);
  return definition_expression(s,ITE(Nat(ToInt(R(Y))),AddNat(ToInt(R(X)),ToInt(R(Y))),Neg(AddNat(Neg(ToInt(R(X))),Abs(ToInt(R(Y)))))));
}
Symbol require_integer_add(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.intAdd.v1","intAdd",2,0,build_Add,NULL};
  return definition_require(s,&r);
}
static Symbol build_natural_shift(DefinitionState *s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),sToNat=require_to_nat(s),sAdd=require_integer_add(s);
  return definition_expression(s,A(graph,ToNat(R(X)),Add(L(ToNat(R(Y))),B)));
}
Symbol require_natural_shift(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.naturalShift.v1","naturalShift",2,0,build_natural_shift,NULL};
  return definition_require(s,&r);
}
static Symbol build_Sub(DefinitionState *s) {
  Symbol sToInt=require_to_int(s);
  Symbol sNeg=require_integer_neg(s);
  Symbol sAdd=require_integer_add(s);
  return definition_expression(s,Add(ToInt(R(X)),Neg(ToInt(R(Y)))));
}
Symbol require_integer_sub(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.intSub.v1","intSub",2,0,build_Sub,NULL};
  return definition_require(s,&r);
}
static Symbol build_MulNat(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sRec=require_natural_recursion(s);
  Symbol sToNat=require_to_nat(s);
  Symbol sToInt=require_to_int(s);
  Symbol sAdd=require_integer_add(s);
  return definition_expression(s,Rec(PAIR(ZERO,ToNat(R(Y))),Add(U(o.p1,B),L(ToInt(R(X))))));
}
Symbol require_integer_nat_mul(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.intNatMul.v1","intNatMul",2,0,build_MulNat,NULL};
  return definition_require(s,&r);
}
static Symbol build_Mul(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s);
  Symbol sToInt=require_to_int(s);
  Symbol sAbs=require_integer_abs(s);
  Symbol sNeg=require_integer_neg(s);
  Symbol sMulNat=require_integer_nat_mul(s);
  return definition_expression(s,ITE(Nat(ToInt(R(Y))),MulNat(ToInt(R(X)),ToInt(R(Y))),Neg(MulNat(ToInt(R(X)),Abs(ToInt(R(Y)))))));
}
Symbol require_integer_mul(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.intMul.v1","intMul",2,0,build_Mul,NULL};
  return definition_require(s,&r);
}
static Symbol build_Square(DefinitionState *s) {
  Symbol mul=require_integer_mul(s);
  return definition_term(s,mul,X,X);
}
Symbol require_integer_square(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.intSquare.v1","intSquare",1,0,build_Square,NULL};
  return definition_require(s,&r);
}
static Symbol build_Pow(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sSucc=require_successor(s);
  Symbol sRec=require_natural_recursion(s);
  Symbol sToNat=require_to_nat(s);
  Symbol sToInt=require_to_int(s);
  Symbol sMul=require_integer_mul(s);
  return definition_expression(s,Rec(PAIR(Succ(ZERO),ToNat(R(Y))),Mul(U(o.p1,B),L(ToInt(R(X))))));
}
Symbol require_integer_pow(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.intPow.v1","intPow",2,0,build_Pow,NULL};
  return definition_require(s,&r);
}
static Symbol build_Less(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sMin=require_integer_min(s),sToInt=require_to_int(s);
  return definition_expression(s,NOT(EQ(Min(R(X),R(Y)),ToInt(R(Y)))));
}
Symbol require_integer_less(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.intLess.v2","intLess",2,0,build_Less,NULL};
  return definition_require(s,&r);
}
static Symbol build_Le(DefinitionState *s) {
  Operations o=operations(s);Symbol less=require_integer_less(s);
  return definition_expression(s,NOT(A(less,R(Y),R(X))));
}
Symbol require_integer_le(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.intLe.v1","intLe",2,0,build_Le,NULL};
  return definition_require(s,&r);
}
static Symbol build_Min(DefinitionState *s) {
  Symbol sSub=require_integer_sub(s),sToNat=require_to_nat(s),sToInt=require_to_int(s);
  return definition_expression(s,Sub(ToInt(R(X)),ToNat(Sub(ToInt(R(X)),ToInt(R(Y))))));
}
Symbol require_integer_min(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.intMin.v2","intMin",2,0,build_Min,NULL};
  return definition_require(s,&r);
}
static Symbol build_Max(DefinitionState *s) {
  Symbol sNeg=require_integer_neg(s),sMin=require_integer_min(s);
  return definition_expression(s,Neg(Min(Neg(R(X)),Neg(R(Y)))));
}
Symbol require_integer_max(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.arithmetic.intMax.v3","intMax",2,0,build_Max,NULL};
  return definition_require(s,&r);
}
static Symbol challenge_to_nat_closed(DefinitionState *s) {
  Symbol sNat=require_natural(s);
  Symbol sToNat=require_to_nat(s);
  return definition_expression(s,Nat(ToNat(R(X))));
}
static Symbol challenge_to_nat_identity(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s);
  Symbol sToNat=require_to_nat(s);
  return definition_expression(s,IMP(Nat(R(X)),EQ(ToNat(R(X)),R(X))));
}
static Symbol challenge_to_nat_default(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s);
  Symbol sToNat=require_to_nat(s);
  return definition_expression(s,IMP(NOT(Nat(R(X))),EQ(ToNat(R(X)),ZERO)));
}
static Symbol challenge_to_nat_member_natural(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s),sToNat=require_to_nat(s);
  return definition_expression(s,IMP(IN(R(Y),ToNat(R(X))),Nat(R(X))));
}
static Symbol challenge_to_nat_idempotent(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sToNat=require_to_nat(s);
  return definition_expression(s,EQ(ToNat(ToNat(R(X))),ToNat(R(X))));
}
static Symbol challenge_int_zero(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sInt=require_integer(s);
  return definition_expression(s,Int(ZERO));
}
static Symbol challenge_int_natural(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s);
  Symbol sInt=require_integer(s);
  return definition_expression(s,IMP(Nat(R(X)),Int(R(X))));
}
static Symbol challenge_negative_nat_closed(DefinitionState *s) {
  Symbol sInt=require_integer(s);
  Symbol sNegative=require_negative_natural(s);
  return definition_expression(s,Int(Negative(R(X))));
}
static Symbol challenge_negative_nat_disjoint(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s);
  return definition_expression(s,IMP(AND(Nat(R(X)),NOT(EQ(R(X),ZERO))),NOT(Nat(U(o.singleton,R(X))))));
}
static Symbol challenge_to_int_closed(DefinitionState *s) {
  Symbol sInt=require_integer(s);
  Symbol sToInt=require_to_int(s);
  return definition_expression(s,Int(ToInt(R(X))));
}
static Symbol challenge_to_int_identity(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sInt=require_integer(s);
  Symbol sToInt=require_to_int(s);
  return definition_expression(s,IMP(Int(R(X)),EQ(ToInt(R(X)),R(X))));
}
static Symbol challenge_to_int_default(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sInt=require_integer(s);
  Symbol sToInt=require_to_int(s);
  return definition_expression(s,IMP(NOT(Int(R(X))),EQ(ToInt(R(X)),ZERO)));
}
static Symbol challenge_to_int_idempotent(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sToInt=require_to_int(s);
  return definition_expression(s,EQ(ToInt(ToInt(R(X))),ToInt(R(X))));
}
static Symbol challenge_int_neg_closed(DefinitionState *s) {
  Symbol sInt=require_integer(s);
  Symbol sNeg=require_integer_neg(s);
  return definition_expression(s,Int(Neg(R(X))));
}
static Symbol challenge_int_neg_involution(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sToInt=require_to_int(s);
  Symbol sNeg=require_integer_neg(s);
  return definition_expression(s,EQ(Neg(Neg(R(X))),ToInt(R(X))));
}
static Symbol challenge_int_neg_zero(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNeg=require_integer_neg(s);
  return definition_expression(s,EQ(Neg(ZERO),ZERO));
}
static Symbol challenge_int_abs_natural(DefinitionState *s) {
  Symbol sNat=require_natural(s);
  Symbol sAbs=require_integer_abs(s);
  return definition_expression(s,Nat(Abs(R(X))));
}
static Symbol challenge_int_succ_closed(DefinitionState *s) {
  Symbol sInt=require_integer(s);
  Symbol sNext=require_integer_successor(s);
  return definition_expression(s,Int(Next(R(X))));
}
static Symbol challenge_int_succ_negative(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s),sNext=require_integer_successor(s),sSucc=require_successor(s),sNegative=require_negative_natural(s);
  return definition_expression(s,IMP(Nat(R(X)),EQ(Next(Negative(Succ(R(X)))),Negative(R(X)))));
}
static Symbol challenge_int_succ_natural(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s),sNext=require_integer_successor(s),sSucc=require_successor(s);
  return definition_expression(s,IMP(Nat(R(X)),EQ(Next(R(X)),Succ(R(X)))));
}
static Symbol challenge_int_neg_natural(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s),sNeg=require_integer_neg(s),sNegative=require_negative_natural(s);
  return definition_expression(s,IMP(Nat(R(X)),EQ(Neg(R(X)),Negative(R(X)))));
}
static Symbol challenge_int_prev_closed(DefinitionState *s) {
  Symbol sInt=require_integer(s);
  Symbol sPrev=require_integer_predecessor(s);
  return definition_expression(s,Int(Prev(R(X))));
}
static Symbol challenge_int_prev_succ(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sToInt=require_to_int(s);
  Symbol sNext=require_integer_successor(s);
  Symbol sPrev=require_integer_predecessor(s);
  return definition_expression(s,EQ(Prev(Next(R(X))),ToInt(R(X))));
}
static Symbol challenge_int_succ_prev(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sToInt=require_to_int(s);
  Symbol sNext=require_integer_successor(s);
  Symbol sPrev=require_integer_predecessor(s);
  return definition_expression(s,EQ(Next(Prev(R(X))),ToInt(R(X))));
}
static Symbol challenge_int_nat_add_zero(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sToInt=require_to_int(s);
  Symbol sAddNat=require_integer_nat_add(s);
  return definition_expression(s,EQ(AddNat(R(X),ZERO),ToInt(R(X))));
}
static Symbol challenge_int_nat_add_zero_left(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s),sAddNat=require_integer_nat_add(s);
  return definition_expression(s,IMP(Nat(R(X)),EQ(AddNat(ZERO,R(X)),R(X))));
}
static Symbol challenge_int_nat_add_succ_left(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sAddNat=require_integer_nat_add(s),sNext=require_integer_successor(s);
  return definition_expression(s,EQ(AddNat(Next(R(X)),R(Y)),Next(AddNat(R(X),R(Y)))));
}
static Symbol challenge_int_add_natural(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s),sAdd=require_integer_add(s),sAddNat=require_integer_nat_add(s);
  return definition_expression(s,IMP(Nat(R(Y)),EQ(Add(R(X),R(Y)),AddNat(R(X),R(Y)))));
}
static Symbol challenge_int_add_negative(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNat=require_natural(s),sAdd=require_integer_add(s),sAddNat=require_integer_nat_add(s);
  Symbol sNeg=require_integer_neg(s),sNegative=require_negative_natural(s);
  return definition_expression(s,IMP(Nat(R(Y)),EQ(Add(R(X),Negative(R(Y))),Neg(AddNat(Neg(R(X)),R(Y))))));
}
static Symbol challenge_int_add_succ_right(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sAdd=require_integer_add(s),sNext=require_integer_successor(s);
  return definition_expression(s,EQ(Add(R(X),Next(R(Y))),Next(Add(R(X),R(Y)))));
}
static Symbol challenge_int_add_prev_left(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sAdd=require_integer_add(s),sPrev=require_integer_predecessor(s);
  return definition_expression(s,EQ(Add(Prev(R(X)),R(Y)),Prev(Add(R(X),R(Y)))));
}
static Symbol challenge_int_add_prev_right(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sAdd=require_integer_add(s),sPrev=require_integer_predecessor(s);
  return definition_expression(s,EQ(Add(R(X),Prev(R(Y))),Prev(Add(R(X),R(Y)))));
}
static Symbol challenge_int_add_succ_left(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sAdd=require_integer_add(s),sNext=require_integer_successor(s);
  return definition_expression(s,EQ(Add(Next(R(X)),R(Y)),Next(Add(R(X),R(Y)))));
}
static Symbol challenge_int_neg_succ(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNeg=require_integer_neg(s),sNext=require_integer_successor(s),sPrev=require_integer_predecessor(s);
  return definition_expression(s,EQ(Neg(Next(R(X))),Prev(Neg(R(X)))));
}
static Symbol challenge_int_neg_prev(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNeg=require_integer_neg(s),sNext=require_integer_successor(s),sPrev=require_integer_predecessor(s);
  return definition_expression(s,EQ(Neg(Prev(R(X))),Next(Neg(R(X)))));
}
static Symbol challenge_int_nat_add_prev_left(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sAddNat=require_integer_nat_add(s),sPrev=require_integer_predecessor(s);
  return definition_expression(s,EQ(AddNat(Prev(R(X)),R(Y)),Prev(AddNat(R(X),R(Y)))));
}
static Symbol challenge_int_nat_add_step(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sSucc=require_successor(s);
  Symbol sToNat=require_to_nat(s);
  Symbol sNext=require_integer_successor(s);
  Symbol sAddNat=require_integer_nat_add(s);
  return definition_expression(s,EQ(AddNat(R(X),Succ(ToNat(R(Y)))),Next(AddNat(R(X),R(Y)))));
}
static Symbol challenge_int_nat_add_closed(DefinitionState *s) {
  Symbol sInt=require_integer(s);
  Symbol sAddNat=require_integer_nat_add(s);
  return definition_expression(s,Int(AddNat(R(X),R(Y))));
}
static Symbol challenge_int_add_closed(DefinitionState *s) {
  Symbol sInt=require_integer(s);
  Symbol sAdd=require_integer_add(s);
  return definition_expression(s,Int(Add(R(X),R(Y))));
}
static Symbol challenge_int_add_cancel_left(DefinitionState *s) {
  Operations o=operations(s);Symbol sAdd=require_integer_add(s),sToInt=require_to_int(s);
  return definition_expression(s,IMP(EQ(Add(R(Y),P0(R(X))),Add(R(Y),P1(R(X)))),EQ(ToInt(P0(R(X))),ToInt(P1(R(X))))));
}
static Symbol challenge_natural_shift_properties(DefinitionState *s) {
  Operations o=operations(s);Symbol shift=require_natural_shift(s),inj=require_injective_function(s),dom=require_function_domain(s),im=require_function_image(s),at=require_graph_apply(s),sel=require_select(s),sToNat=require_to_nat(s),sAdd=require_integer_add(s);
  const DefinitionExpr *f=A(shift,R(X),R(Y)),*n=ToNat(R(X)),*k=ToNat(R(Y)),*a=P0(B),*b=P1(B);
  const DefinitionExpr *range=A(sel,Add(k,n),NOT(IN(B,L(k))));
  Symbol order=definition_expression(s,A(definition_symbol(s,"quant.AllImpl"),AND(IN(a,L(n)),IN(b,L(n))),EQ(IN(a,b),IN(A(at,L(f),a),A(at,L(f),b)))));
  return definition_expression(s,AND(U(inj,f),AND(EQ(U(dom,f),n),AND(EQ(U(im,f),range),R(order)))));
}
static Symbol challenge_natural_add_interval(DefinitionState *s) {
  Operations o=operations(s);Symbol sNat=require_natural(s),sAdd=require_integer_add(s);
  Symbol image=definition_symbol(s,"set.Image"),un=definition_symbol(s,"set.Union2"),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *shift=A(image,R(Y),Add(L(R(X)),B)),*sum=Add(R(X),R(Y));
  return definition_expression(s,IMP(AND(Nat(R(X)),Nat(R(Y))),AND(Nat(sum),AND(EQ(A(un,R(X),shift),sum),A(disjoint,R(X),shift)))));
}
/* X=(two natural endpoints), Y=the common natural prefix. */
static Symbol challenge_natural_add_membership(DefinitionState*s) {
  Operations o=operations(s);Symbol sNat=require_natural(s),sAdd=require_integer_add(s);
  const DefinitionExpr *a=P0(R(X)),*b=P1(R(X));
  return definition_expression(s,IMP(AND(AND(Nat(a),Nat(b)),Nat(R(Y))),
      EQ(IN(Add(R(Y),a),Add(R(Y),b)),IN(a,b))));
}
/* X is the endpoint, Y the prefix; the remainder is bounded by succ(X). */
static Symbol challenge_natural_add_remainder(DefinitionState*s) {
  Operations o=operations(s);Symbol sNat=require_natural(s),sAdd=require_integer_add(s);
  Symbol succ=require_successor(s),exists=definition_symbol(s,"quant.ExistsAnd");
  return definition_expression(s,IMP(AND(AND(Nat(R(X)),Nat(R(Y))),NOT(IN(R(X),R(Y)))),
      A(exists,IN(B,L(U(succ,R(X)))),EQ(L(R(X)),Add(L(R(Y)),B)))));
}
static Symbol challenge_int_add_zero_right(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sToInt=require_to_int(s);
  Symbol sAdd=require_integer_add(s);
  return definition_expression(s,EQ(Add(R(X),ZERO),ToInt(R(X))));
}
static Symbol challenge_int_add_zero_left(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sToInt=require_to_int(s);
  Symbol sAdd=require_integer_add(s);
  return definition_expression(s,EQ(Add(ZERO,R(X)),ToInt(R(X))));
}
static Symbol challenge_int_add_neg(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNeg=require_integer_neg(s);
  Symbol sAdd=require_integer_add(s);
  return definition_expression(s,EQ(Add(R(X),Neg(R(X))),ZERO));
}
static Symbol challenge_int_add_comm(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sAdd=require_integer_add(s);
  return definition_expression(s,EQ(Add(R(X),R(Y)),Add(R(Y),R(X))));
}
static Symbol challenge_int_add_assoc(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sAdd=require_integer_add(s);
  return definition_expression(s,EQ(Add(Add(P0(R(X)),P1(R(X))),R(Y)),Add(P0(R(X)),Add(P1(R(X)),R(Y)))));
}
static Symbol challenge_int_sub_closed(DefinitionState *s) {
  Symbol sInt=require_integer(s);
  Symbol sSub=require_integer_sub(s);
  return definition_expression(s,Int(Sub(R(X),R(Y))));
}
static Symbol challenge_int_nat_mul_closed(DefinitionState *s) {
  Symbol sInt=require_integer(s),sMulNat=require_integer_nat_mul(s);
  return definition_expression(s,Int(MulNat(R(X),R(Y))));
}
#include "arithmetic-finite-sum.inc"
/* X=(block width, number of blocks), Y is a flattened index. */
static Symbol challenge_natural_product_position(DefinitionState *s){
  Operations o=operations(s);
  Symbol sNat=require_natural(s),sMulNat=require_integer_nat_mul(s),sAdd=require_integer_add(s),
    exists=definition_symbol(s,"quant.ExistsAnd");
  const DefinitionExpr *width=P0(R(X)),*count=P1(R(X));
  const DefinitionExpr *guard=AND(AND(Nat(width),Nat(count)),IN(R(Y),MulNat(width,count)));
  const DefinitionExpr *where=AND(IN(P0(B),L(count)),IN(P1(B),L(width)));
  const DefinitionExpr *flat=EQ(L(R(Y)),Add(MulNat(L(width),P0(B)),P1(B)));
  return definition_expression(s,IMP(guard,A(exists,where,flat)));
}
static Symbol challenge_int_nat_mul_zero(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sMulNat=require_integer_nat_mul(s);
  return definition_expression(s,EQ(MulNat(R(X),ZERO),ZERO));
}
static Symbol challenge_int_nat_mul_step(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sSucc=require_successor(s);
  Symbol sToNat=require_to_nat(s);
  Symbol sAdd=require_integer_add(s);
  Symbol sMulNat=require_integer_nat_mul(s);
  return definition_expression(s,EQ(MulNat(R(X),Succ(ToNat(R(Y)))),Add(MulNat(R(X),R(Y)),R(X))));
}
static Symbol challenge_int_mul_closed(DefinitionState *s) {
  Symbol sInt=require_integer(s);
  Symbol sMul=require_integer_mul(s);
  return definition_expression(s,Int(Mul(R(X),R(Y))));
}
static Symbol challenge_int_mul_zero(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sMul=require_integer_mul(s);
  return definition_expression(s,EQ(Mul(R(X),ZERO),ZERO));
}
static Symbol challenge_int_nat_mul_neg_left(DefinitionState *s) {
  Operations o=operations(s); Symbol sMulNat=require_integer_nat_mul(s),sNeg=require_integer_neg(s);
  return definition_expression(s,EQ(MulNat(Neg(R(X)),R(Y)),Neg(MulNat(R(X),R(Y)))));
}
static Symbol challenge_int_nat_mul_add_left(DefinitionState *s) {
  Operations o=operations(s); Symbol sMulNat=require_integer_nat_mul(s),sAdd=require_integer_add(s);
  return definition_expression(s,EQ(MulNat(Add(P0(R(X)),P1(R(X))),R(Y)),Add(MulNat(P0(R(X)),R(Y)),MulNat(P1(R(X)),R(Y)))));
}
static Symbol challenge_int_mul_neg_left(DefinitionState *s) {
  Operations o=operations(s); Symbol sMul=require_integer_mul(s),sNeg=require_integer_neg(s);
  return definition_expression(s,EQ(Mul(Neg(R(X)),R(Y)),Neg(Mul(R(X),R(Y)))));
}
static Symbol challenge_int_mul_add_left(DefinitionState *s) {
  Operations o=operations(s); Symbol sMul=require_integer_mul(s),sAdd=require_integer_add(s);
  return definition_expression(s,EQ(Mul(Add(P0(R(X)),P1(R(X))),R(Y)),Add(Mul(P0(R(X)),R(Y)),Mul(P1(R(X)),R(Y)))));
}
static Symbol challenge_int_mul_one_left(DefinitionState *s) {
  Operations o=operations(s); Symbol sMul=require_integer_mul(s),sSucc=require_successor(s),sToInt=require_to_int(s);
  return definition_expression(s,EQ(Mul(Succ(ZERO),R(X)),ToInt(R(X))));
}
static Symbol challenge_int_nat_mul_one_left(DefinitionState *s) {
  Operations o=operations(s); Symbol sMulNat=require_integer_nat_mul(s),sSucc=require_successor(s),sToNat=require_to_nat(s);
  return definition_expression(s,EQ(MulNat(Succ(ZERO),R(X)),ToNat(R(X))));
}
static Symbol challenge_int_mul_natural(DefinitionState *s) {
  Operations o=operations(s); Symbol sMul=require_integer_mul(s),sMulNat=require_integer_nat_mul(s),sNat=require_natural(s);
  return definition_expression(s,IMP(Nat(R(Y)),EQ(Mul(R(X),R(Y)),MulNat(R(X),R(Y)))));
}
static Symbol challenge_int_mul_negative(DefinitionState *s) {
  Operations o=operations(s); Symbol sMul=require_integer_mul(s),sMulNat=require_integer_nat_mul(s),sNat=require_natural(s);
  Symbol sNeg=require_integer_neg(s),sNegative=require_negative_natural(s);
  return definition_expression(s,IMP(Nat(R(Y)),EQ(Mul(R(X),Negative(R(Y))),Neg(MulNat(R(X),R(Y))))));
}
/* X=(initial,(prefix,suffix)), Y=step body. The shifted step receives
 * (local index,previous value); Y keeps its binder while free data is lifted. */
/* The two step functions need agree only below the requested count. */
static Symbol challenge_nat_recursion_congruence(DefinitionState *s) {
  Operations o=operations(s);Symbol rec=require_natural_recursion(s),normal=require_to_nat(s),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),
    tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s),all=definition_symbol(s,"quant.AllImpl");
  const DefinitionExpr *seed=P0(R(X)),*n=U(normal,P1(R(X))),*f=P0(R(Y)),*g=P1(R(Y)),
    *shift=U(keep,R(tail)),*arg=PAIR(P0(B),P1(B));
  const DefinitionExpr *rows=A(all,IN(P0(B),L(n)),
    EQ(A(let,arg,A(comp,f,shift)),A(let,arg,A(comp,g,shift))));
  return definition_expression(s,IMP(rows,EQ(A(rec,PAIR(seed,n),f),A(rec,PAIR(seed,n),g))));
}
static Symbol challenge_nat_recursion_constant(DefinitionState *s) {
  Operations o=operations(s);Symbol rec=require_natural_recursion(s),normal=require_to_nat(s);
  return definition_expression(s,EQ(A(rec,PAIR(R(X),U(normal,R(Y))),L(R(X))),R(X)));
}
static Symbol challenge_nat_recursion_fixed_point(DefinitionState *s) {
  Operations o=operations(s);Symbol rec=require_natural_recursion(s),normal=require_to_nat(s),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),
    tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s),all=definition_symbol(s,"quant.All");
  const DefinitionExpr*seed=P0(R(X)),*body=A(comp,R(Y),U(keep,R(tail)));
  return definition_expression(s,IMP(U(all,EQ(A(let,PAIR(B,L(seed)),body),L(seed))),
    EQ(A(rec,PAIR(seed,U(normal,P1(R(X)))),R(Y)),seed)));
}
static Symbol challenge_nat_recursion_split(DefinitionState *s) {
  Operations o=operations(s);
  Symbol rec=require_natural_recursion(s),normal=require_to_nat(s),add=require_integer_add(s),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),
    tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s);
  const DefinitionExpr *initial=P0(R(X)),*m=U(normal,P0(P1(R(X)))),*n=U(normal,P1(P1(R(X)))),
    *body=A(comp,R(Y),U(keep,R(tail)));
  Symbol shifted=definition_expression(s,A(let,PAIR(A(add,L(m),P0(B)),P1(B)),body));
  return definition_expression(s,EQ(A(rec,PAIR(initial,A(add,m,n)),R(Y)),
    A(rec,PAIR(A(rec,PAIR(initial,m),R(Y)),n),R(shifted))));
}
static Symbol challenge_nat_recursion_head(DefinitionState *s) {
  Operations o=operations(s);Symbol rec=require_natural_recursion(s),normal=require_to_nat(s),succ=require_successor(s),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),
    tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s);
  const DefinitionExpr *seed=P0(R(X)),*n=U(normal,P1(R(X))),*body=A(comp,R(Y),U(keep,R(tail)));
  Symbol shifted=definition_expression(s,A(let,PAIR(U(succ,P0(B)),P1(B)),body));
  return definition_expression(s,EQ(A(rec,PAIR(seed,U(succ,n)),R(Y)),
    A(rec,PAIR(A(let,PAIR(ZERO,seed),R(Y)),n),R(shifted))));
}
static Symbol challenge_nat_recursion_normalized_step(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sRec=require_natural_recursion(s),sToNat=require_to_nat(s),next=require_natural_successor(s);
  Symbol let=definition_symbol(s,"context.Let");
  const DefinitionExpr *initial=P0(R(X)),*count=P1(R(X));
  return definition_expression(s,EQ(Rec(PAIR(initial,U(next,count)),R(Y)),
    A(let,PAIR(ToNat(count),Rec(PAIR(initial,ToNat(count)),R(Y))),R(Y))));
}
static Symbol challenge_int_mul_zero_left(DefinitionState *s) {
  Operations o=operations(s); Symbol sMul=require_integer_mul(s);
  return definition_expression(s,EQ(Mul(ZERO,R(X)),ZERO));
}
static Symbol challenge_int_mul_succ_left(DefinitionState *s) {
  Operations o=operations(s); Symbol sMul=require_integer_mul(s),sAdd=require_integer_add(s),sNext=require_integer_successor(s);
  return definition_expression(s,EQ(Mul(Next(R(X)),R(Y)),Add(Mul(R(X),R(Y)),R(Y))));
}
static Symbol challenge_int_mul_succ_right(DefinitionState *s) {
  Operations o=operations(s); Symbol sMul=require_integer_mul(s),sAdd=require_integer_add(s),sNext=require_integer_successor(s);
  return definition_expression(s,EQ(Mul(R(X),Next(R(Y))),Add(Mul(R(X),R(Y)),R(X))));
}
static Symbol challenge_int_mul_prev_left(DefinitionState *s) {
  Operations o=operations(s); Symbol sMul=require_integer_mul(s),sAdd=require_integer_add(s),sPrev=require_integer_predecessor(s);
  Symbol sNeg=require_integer_neg(s);
  return definition_expression(s,EQ(Mul(Prev(R(X)),R(Y)),Add(Mul(R(X),R(Y)),Neg(R(Y)))));
}
static Symbol challenge_int_mul_prev_right(DefinitionState *s) {
  Operations o=operations(s); Symbol sMul=require_integer_mul(s),sAdd=require_integer_add(s),sPrev=require_integer_predecessor(s);
  Symbol sNeg=require_integer_neg(s);
  return definition_expression(s,EQ(Mul(R(X),Prev(R(Y))),Add(Mul(R(X),R(Y)),Neg(R(X)))));
}
static Symbol challenge_int_neg_add(DefinitionState *s) {
  Operations o=operations(s); Symbol sAdd=require_integer_add(s),sNeg=require_integer_neg(s);
  return definition_expression(s,EQ(Neg(Add(R(X),R(Y))),Add(Neg(R(X)),Neg(R(Y)))));
}
static Symbol challenge_int_mul_one(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sSucc=require_successor(s);
  Symbol sToInt=require_to_int(s);
  Symbol sMul=require_integer_mul(s);
  return definition_expression(s,EQ(Mul(R(X),Succ(ZERO)),ToInt(R(X))));
}
static Symbol challenge_int_mul_comm(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sMul=require_integer_mul(s);
  return definition_expression(s,EQ(Mul(R(X),R(Y)),Mul(R(Y),R(X))));
}
static Symbol challenge_int_mul_assoc(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sMul=require_integer_mul(s);
  return definition_expression(s,EQ(Mul(Mul(P0(R(X)),P1(R(X))),R(Y)),Mul(P0(R(X)),Mul(P1(R(X)),R(Y)))));
}
static Symbol challenge_int_distributive(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sAdd=require_integer_add(s);
  Symbol sMul=require_integer_mul(s);
  return definition_expression(s,EQ(Mul(P0(R(X)),Add(P1(R(X)),R(Y))),Add(Mul(P0(R(X)),P1(R(X))),Mul(P0(R(X)),R(Y)))));
}
static Symbol challenge_int_pow_zero(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sSucc=require_successor(s);
  Symbol sPow=require_integer_pow(s);
  return definition_expression(s,EQ(Pow(R(X),ZERO),Succ(ZERO)));
}
static Symbol challenge_int_pow_step(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sSucc=require_successor(s);
  Symbol sToNat=require_to_nat(s);
  Symbol sMul=require_integer_mul(s);
  Symbol sPow=require_integer_pow(s);
  return definition_expression(s,EQ(Pow(R(X),Succ(ToNat(R(Y)))),Mul(Pow(R(X),R(Y)),R(X))));
}
static Symbol challenge_int_pow_closed(DefinitionState *s) {
  Symbol sInt=require_integer(s);
  Symbol sPow=require_integer_pow(s);
  return definition_expression(s,Int(Pow(R(X),R(Y))));
}
static Symbol challenge_int_min_closed(DefinitionState *s) {
  Symbol sInt=require_integer(s);
  Symbol sMin=require_integer_min(s);
  return definition_expression(s,Int(Min(R(X),R(Y))));
}
static Symbol challenge_int_min_idempotent(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sToInt=require_to_int(s);
  Symbol sMin=require_integer_min(s);
  return definition_expression(s,EQ(Min(R(X),R(X)),ToInt(R(X))));
}
static Symbol challenge_int_min_comm(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sMin=require_integer_min(s);
  return definition_expression(s,EQ(Min(R(X),R(Y)),Min(R(Y),R(X))));
}
static Symbol challenge_int_min_assoc(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sMin=require_integer_min(s);
  return definition_expression(s,EQ(Min(Min(P0(R(X)),P1(R(X))),R(Y)),Min(P0(R(X)),Min(P1(R(X)),R(Y)))));
}
static Symbol challenge_int_min_absorption(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sToInt=require_to_int(s);
  Symbol sMin=require_integer_min(s);
  Symbol sMax=require_integer_max(s);
  return definition_expression(s,EQ(Min(R(X),Max(R(X),R(Y))),ToInt(R(X))));
}
static Symbol challenge_int_min_translate(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sAdd=require_integer_add(s);
  Symbol sMin=require_integer_min(s);
  return definition_expression(s,EQ(Min(Add(P0(R(X)),R(Y)),Add(P1(R(X)),R(Y))),Add(Min(P0(R(X)),P1(R(X))),R(Y))));
}
static Symbol challenge_int_min_negate(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNeg=require_integer_neg(s);
  Symbol sMin=require_integer_min(s);
  Symbol sMax=require_integer_max(s);
  return definition_expression(s,EQ(Neg(Min(R(X),R(Y))),Max(Neg(R(X)),Neg(R(Y)))));
}
static Symbol challenge_int_max_closed(DefinitionState *s) {
  Symbol sInt=require_integer(s);
  Symbol sMax=require_integer_max(s);
  return definition_expression(s,Int(Max(R(X),R(Y))));
}
static Symbol challenge_int_max_idempotent(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sToInt=require_to_int(s);
  Symbol sMax=require_integer_max(s);
  return definition_expression(s,EQ(Max(R(X),R(X)),ToInt(R(X))));
}
static Symbol challenge_int_max_comm(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sMax=require_integer_max(s);
  return definition_expression(s,EQ(Max(R(X),R(Y)),Max(R(Y),R(X))));
}
static Symbol challenge_int_max_assoc(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sMax=require_integer_max(s);
  return definition_expression(s,EQ(Max(Max(P0(R(X)),P1(R(X))),R(Y)),Max(P0(R(X)),Max(P1(R(X)),R(Y)))));
}
static Symbol challenge_int_max_absorption(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sToInt=require_to_int(s);
  Symbol sMin=require_integer_min(s);
  Symbol sMax=require_integer_max(s);
  return definition_expression(s,EQ(Max(R(X),Min(R(X),R(Y))),ToInt(R(X))));
}
static Symbol challenge_int_max_translate(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sAdd=require_integer_add(s);
  Symbol sMax=require_integer_max(s);
  return definition_expression(s,EQ(Max(Add(P0(R(X)),R(Y)),Add(P1(R(X)),R(Y))),Add(Max(P0(R(X)),P1(R(X))),R(Y))));
}
static Symbol challenge_int_max_negate(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sNeg=require_integer_neg(s);
  Symbol sMin=require_integer_min(s);
  Symbol sMax=require_integer_max(s);
  return definition_expression(s,EQ(Neg(Max(R(X),R(Y))),Min(Neg(R(X)),Neg(R(Y)))));
}
static Symbol challenge_int_less_irreflexive(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s);
  return definition_expression(s,NOT(Less(R(X),R(X))));
}
static Symbol challenge_int_less_asymmetric(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s);
  return definition_expression(s,NOT(AND(Less(R(X),R(Y)),Less(R(Y),R(X)))));
}
static Symbol challenge_int_less_comparison(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s),sToInt=require_to_int(s);
  return definition_expression(s,OR(Less(R(X),R(Y)),OR(EQ(ToInt(R(X)),ToInt(R(Y))),Less(R(Y),R(X)))));
}
static Symbol challenge_int_less_transitive(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s);
  return definition_expression(s,IMP(AND(Less(P0(R(X)),P1(R(X))),Less(P1(R(X)),R(Y))),Less(P0(R(X)),R(Y))));
}
static Symbol challenge_int_not_less_transitive(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s);
  return definition_expression(s,IMP(AND(NOT(Less(P0(R(X)),P1(R(X)))),NOT(Less(P1(R(X)),R(Y)))),NOT(Less(P0(R(X)),R(Y)))));
}
static Symbol challenge_int_less_zero_one(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s),sSucc=require_successor(s);
  return definition_expression(s,Less(ZERO,Succ(ZERO)));
}
static Symbol challenge_int_less_successor(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s),sNext=require_integer_successor(s);
  return definition_expression(s,EQ(Less(Next(R(X)),Next(R(Y))),Less(R(X),R(Y))));
}
static Symbol challenge_int_less_translate(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s),sAdd=require_integer_add(s);
  return definition_expression(s,EQ(Less(Add(P0(R(X)),R(Y)),Add(P1(R(X)),R(Y))),Less(P0(R(X)),P1(R(X)))));
}
static Symbol challenge_int_less_negate(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s),sNeg=require_integer_neg(s);
  return definition_expression(s,EQ(Less(Neg(R(X)),Neg(R(Y))),Less(R(Y),R(X))));
}
static Symbol challenge_int_min_mul_nonnegative(DefinitionState *s) {
  Operations o=operations(s); Symbol sMin=require_integer_min(s),sMax=require_integer_max(s),sMul=require_integer_mul(s);
  return definition_expression(s,EQ(Min(Mul(P0(R(X)),Max(ZERO,R(Y))),Mul(P1(R(X)),Max(ZERO,R(Y)))),Mul(Min(P0(R(X)),P1(R(X))),Max(ZERO,R(Y)))));
}
static Symbol challenge_int_positive_mul(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s),sMul=require_integer_mul(s);
  return definition_expression(s,IMP(AND(Less(ZERO,R(X)),Less(ZERO,R(Y))),Less(ZERO,Mul(R(X),R(Y)))));
}
static Symbol challenge_int_less_natural(DefinitionState *s) {
  Operations o=operations(s); Symbol sNat=require_natural(s),sLess=require_integer_less(s);
  return definition_expression(s,IMP(AND(Nat(R(X)),Nat(R(Y))),EQ(Less(R(X),R(Y)),IN(R(X),R(Y)))));
}
static Symbol challenge_int_less_negative_negative(DefinitionState *s) {
  Operations o=operations(s); Symbol sNat=require_natural(s),sLess=require_integer_less(s);
  Symbol sNegative=require_negative_natural(s);
  return definition_expression(s,IMP(AND(Nat(R(X)),Nat(R(Y))),EQ(Less(Negative(R(X)),Negative(R(Y))),IN(R(Y),R(X)))));
}
static Symbol challenge_int_less_natural_negative(DefinitionState *s) {
  Operations o=operations(s); Symbol sNat=require_natural(s),sLess=require_integer_less(s);
  Symbol sNegative=require_negative_natural(s);
  return definition_expression(s,IMP(AND(Nat(R(X)),Nat(R(Y))),EQ(Less(R(X),Negative(R(Y))),ZERO)));
}
static Symbol challenge_int_less_negative_natural(DefinitionState *s) {
  Operations o=operations(s); Symbol sNat=require_natural(s),sLess=require_integer_less(s);
  Symbol sNegative=require_negative_natural(s);
  return definition_expression(s,IMP(AND(Nat(R(X)),Nat(R(Y))),EQ(Less(Negative(R(X)),R(Y)),NOT(AND(EQ(R(X),ZERO),EQ(R(Y),ZERO))))));
}
static Symbol challenge_int_positive_natural(DefinitionState *s) {
  Operations o=operations(s); Symbol sNat=require_natural(s),sToInt=require_to_int(s),sLess=require_integer_less(s);
  return definition_expression(s,IMP(Less(ZERO,R(X)),AND(Nat(ToInt(R(X))),NOT(EQ(ToInt(R(X)),ZERO)))));
}
static Symbol challenge_int_max_zero_natural(DefinitionState *s) {
  Operations o=operations(s); Symbol sNat=require_natural(s),sMax=require_integer_max(s);
  return definition_expression(s,Nat(Max(ZERO,R(X))));
}
static Symbol challenge_int_mul_natural_monotone(DefinitionState *s) {
  Operations o=operations(s); Symbol sNat=require_natural(s),sLess=require_integer_less(s),sMul=require_integer_mul(s);
  return definition_expression(s,IMP(AND(Nat(R(Y)),NOT(Less(P1(R(X)),P0(R(X))))),NOT(Less(Mul(P1(R(X)),R(Y)),Mul(P0(R(X)),R(Y))))));
}
static Symbol challenge_int_positive_natural_mul_successor(DefinitionState *s) {
  Operations o=operations(s); Symbol sNat=require_natural(s),sLess=require_integer_less(s),sMul=require_integer_mul(s),sSucc=require_successor(s);
  return definition_expression(s,IMP(AND(Nat(R(Y)),Less(ZERO,R(X))),Less(ZERO,Mul(R(X),Succ(R(Y))))));
}
static Symbol challenge_int_nonnegative_natural(DefinitionState *s) {
  Operations o=operations(s); Symbol sNat=require_natural(s),sToInt=require_to_int(s),sLess=require_integer_less(s);
  return definition_expression(s,IMP(NOT(Less(R(X),ZERO)),Nat(ToInt(R(X)))));
}
static Symbol challenge_int_not_less_mul_nonnegative(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s),sMul=require_integer_mul(s);
  return definition_expression(s,IMP(AND(NOT(Less(P1(R(X)),P0(R(X)))),NOT(Less(R(Y),ZERO))),NOT(Less(Mul(P1(R(X)),R(Y)),Mul(P0(R(X)),R(Y))))));
}
static Symbol challenge_int_not_less_mul_nonnegative_left(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s),sMul=require_integer_mul(s);
  return definition_expression(s,IMP(AND(NOT(Less(P1(R(X)),P0(R(X)))),NOT(Less(R(Y),ZERO))),NOT(Less(Mul(R(Y),P1(R(X))),Mul(R(Y),P0(R(X)))))));
}
static Symbol challenge_int_less_mul_positive(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s),sMul=require_integer_mul(s);
  return definition_expression(s,IMP(AND(Less(P0(R(X)),P1(R(X))),Less(ZERO,R(Y))),Less(Mul(P0(R(X)),R(Y)),Mul(P1(R(X)),R(Y)))));
}
static Symbol challenge_int_less_mul_positive_left(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s),sMul=require_integer_mul(s);
  return definition_expression(s,IMP(AND(Less(P0(R(X)),P1(R(X))),Less(ZERO,R(Y))),Less(Mul(R(Y),P0(R(X))),Mul(R(Y),P1(R(X))))));
}
static Symbol challenge_int_mul_cancel_positive(DefinitionState *s) {
  Operations o=operations(s);Symbol sLess=require_integer_less(s),sMul=require_integer_mul(s),sToInt=require_to_int(s);
  return definition_expression(s,IMP(AND(Less(ZERO,R(Y)),EQ(Mul(P0(R(X)),R(Y)),Mul(P1(R(X)),R(Y)))),EQ(ToInt(P0(R(X))),ToInt(P1(R(X))))));
}
static Symbol challenge_int_add_neg_left(DefinitionState *s) {
  Operations o=operations(s); Symbol sAdd=require_integer_add(s),sNeg=require_integer_neg(s);
  return definition_expression(s,EQ(Add(Neg(R(X)),R(X)),ZERO));
}
static Symbol challenge_int_le_total(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s);
  return definition_expression(s,OR(NOT(Less(R(Y),R(X))),NOT(Less(R(X),R(Y)))));
}
static Symbol challenge_int_le_antisymmetric(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s),sToInt=require_to_int(s);
  return definition_expression(s,IMP(AND(NOT(Less(R(X),R(Y))),NOT(Less(R(Y),R(X)))),EQ(ToInt(R(X)),ToInt(R(Y)))));
}
static Symbol challenge_int_le_translate(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s),sAdd=require_integer_add(s);
  return definition_expression(s,IMP(NOT(Less(P1(R(X)),P0(R(X)))),NOT(Less(Add(P1(R(X)),R(Y)),Add(P0(R(X)),R(Y))))));
}
static Symbol challenge_int_le_translate_left(DefinitionState *s) {
  Operations o=operations(s); Symbol sLess=require_integer_less(s),sAdd=require_integer_add(s);
  return definition_expression(s,IMP(NOT(Less(P1(R(X)),P0(R(X)))),NOT(Less(Add(R(Y),P1(R(X))),Add(R(Y),P0(R(X)))))));
}
/* Y=(known member, selected subset) and X is the finite ordinal bound. */
static Symbol challenge_natural_bounded_greatest(DefinitionState *s) {
  Operations o=operations(s);
  Symbol all=definition_symbol(s,"quant.AllImpl"),exists=definition_symbol(s,"quant.ExistsAnd"),
    subset=definition_symbol(s,"set.Subset"),natural=require_natural(s);
  const DefinitionExpr *set=P1(R(Y)),*member=P0(R(Y));
  const DefinitionExpr *at_most=OR(IN(B,L(B)),EQ(B,L(B)));
  const DefinitionExpr *greatest=A(exists,IN(B,L(set)),A(all,IN(B,L(L(set))),at_most));
  return definition_expression(s,IMP(AND(U(natural,R(X)),AND(A(subset,set,R(X)),IN(member,set))),greatest));
}
static const char *const ordered_ring_laws[]={
  "int-add-neg-left",
  "int-le-total",
  "int-le-antisymmetric",
  "int-le-translate",
  "int-le-translate-left",

  "to-int-closed",
  "to-int-identity",
  "to-int-idempotent",
  "int-add-closed",
  "int-mul-closed",
  "int-neg-closed",
  "int-add-zero-right",
  "int-add-zero-left",
  "int-add-neg",
  "int-add-comm",
  "int-add-assoc",
  "int-mul-zero",
  "int-mul-zero-left",
  "int-mul-one",
  "int-mul-one-left",
  "int-mul-comm",
  "int-mul-assoc",
  "int-distributive",
  "int-mul-add-left",
  "int-less-irreflexive",
  "int-less-asymmetric",
  "int-less-transitive",
  "int-less-comparison",
  "int-not-less-transitive",
  "int-less-zero-one",
  "int-less-translate",
  "int-less-negate",
  "int-min-comm",
  "int-max-comm",
  "int-min-assoc",
  "int-max-assoc",
  "int-min-absorption",
  "int-max-absorption",
  "int-min-idempotent",
  "int-max-idempotent",
  "int-min-translate",
  "int-max-translate",
  "int-min-negate",
  "int-max-negate",
  "int-min-mul-nonnegative",
  "int-positive-mul",
  "int-not-less-mul-nonnegative",
  "int-not-less-mul-nonnegative-left",
  "int-less-mul-positive",
  "int-less-mul-positive-left",
};
const char *const *arithmetic_ordered_ring_laws(size_t *count) {
  *count=sizeof(ordered_ring_laws)/sizeof(*ordered_ring_laws); return ordered_ring_laws;
}
static Symbol build_ordered_ring_part(DefinitionState *s,size_t first,size_t count) {
  if (count==1) return definition_require(s,&arithmetic_challenge(ordered_ring_laws[first])->recipe);
  size_t half=count/2;
  Symbol a=build_ordered_ring_part(s,first,half);
  Symbol b=build_ordered_ring_part(s,first+half,count-half);
  Symbol conjunction=definition_symbol(s,"bool.And");
  return definition_expression(s,A(conjunction,R(a),R(b)));
}
static Symbol challenge_ordered_ring(DefinitionState *s) {
  return build_ordered_ring_part(s,0,sizeof(ordered_ring_laws)/sizeof(*ordered_ring_laws));
}
static Symbol challenge_positive_normalize(DefinitionState *s) {
  Operations o=operations(s);Symbol sToNat=require_to_nat(s),sToInt=require_to_int(s);
  return definition_expression(s,EQ(ToNat(ToInt(R(X))),ToNat(R(X))));
}
static Symbol challenge_positive_decomposition(DefinitionState *s) {
  Operations o=operations(s);Symbol sToNat=require_to_nat(s),sToInt=require_to_int(s),sNeg=require_integer_neg(s),sSub=require_integer_sub(s);
  return definition_expression(s,EQ(Sub(ToNat(R(X)),ToNat(Neg(R(X)))),ToInt(R(X))));
}
static Symbol challenge_positive_add(DefinitionState *s) {
  Operations o=operations(s);Symbol sToNat=require_to_nat(s),sNeg=require_integer_neg(s),sSub=require_integer_sub(s),sAdd=require_integer_add(s);
  return definition_expression(s,EQ(ToNat(Add(R(X),ToNat(R(Y)))),Add(ToNat(R(X)),ToNat(Sub(R(Y),ToNat(Neg(R(X))))))));
}
static Symbol challenge_positive_mul(DefinitionState *s) {
  Operations o=operations(s);Symbol sToNat=require_to_nat(s),sMul=require_integer_mul(s);
  return definition_expression(s,EQ(ToNat(Mul(R(X),ToNat(R(Y)))),Mul(ToNat(R(X)),ToNat(R(Y)))));
}
static const DefinitionChallenge challenges[]={
  {"nat-parity-zero","Zero has even parity",{"challenge.arithmetic.nat-parity-zero.v1",NULL,1,0,challenge_nat_parity_zero,NULL}},
  {"nat-parity-normalize","Parity depends only on the normalized natural input",{"challenge.arithmetic.nat-parity-normalize.v1",NULL,1,0,challenge_nat_parity_normalize,NULL}},
  {"nat-parity-step","Natural successor toggles parity",{"challenge.arithmetic.nat-parity-step.v1",NULL,1,0,challenge_nat_parity_step,NULL}},
  {"nat-parity-two-steps","Two natural successors preserve parity",{"challenge.arithmetic.nat-parity-two-steps.v1",NULL,1,0,challenge_nat_parity_two_steps,NULL}},
  {"nat-parity-add","Parity of a natural sum is exclusive-or of the parities",{"challenge.arithmetic.nat-parity-add.v1",NULL,2,0,challenge_nat_parity_add,NULL}},
  {"nat-parity-rounded","Natural parity is a rounded Boolean",{"challenge.arithmetic.nat-parity-rounded.v1",NULL,1,0,challenge_nat_parity_rounded,NULL}},
  {"int-add-cancel-left","Addition cancels on normalized arguments",{"challenge.arithmetic.int-add-cancel-left.v1",NULL,2,0,challenge_int_add_cancel_left,NULL}},
  {"natural-add-remainder","A natural endpoint outside a prefix has a bounded additive remainder",{"challenge.arithmetic.natural-add-remainder.v1",NULL,2,0,challenge_natural_add_remainder,NULL}},
  {"natural-add-membership","A common natural prefix preserves membership order",{"challenge.arithmetic.natural-add-membership.v1",NULL,2,0,challenge_natural_add_membership,NULL}},
  {"natural-shift-properties","Natural translation is an order isomorphism onto an interval",{"challenge.arithmetic.natural-shift-properties.v1",NULL,2,0,challenge_natural_shift_properties,NULL}},
  {"natural-add-interval","A translated natural interval completes an initial segment",{"challenge.arithmetic.natural-add-interval.v1",NULL,2,0,challenge_natural_add_interval,NULL}},
  {"int-positive-part-mul","Positive part commutes with natural scaling",{"challenge.arithmetic.int-positive-part-mul.v1",NULL,2,0,challenge_positive_mul,NULL}},
  {"int-positive-part-add","Positive part distributes over a clipped summand",{"challenge.arithmetic.int-positive-part-add.v1",NULL,2,0,challenge_positive_add,NULL}},
  {"int-positive-part-decomposition","An integer is its positive part minus its negative part",{"challenge.arithmetic.int-positive-part-decomposition.v1",NULL,1,0,challenge_positive_decomposition,NULL}},
  {"int-positive-part-normalize","Positive part ignores integer normalization",{"challenge.arithmetic.int-positive-part-normalize.v1",NULL,1,0,challenge_positive_normalize,NULL}},
  {"int-add-neg-left","Derived ordered-ring law",{"challenge.arithmetic.int-add-neg-left.v1",NULL,1,0,challenge_int_add_neg_left,NULL}},
  {"int-le-total","Derived ordered-ring law",{"challenge.arithmetic.int-le-total.v2",NULL,2,0,challenge_int_le_total,NULL}},
  {"int-le-antisymmetric","Derived ordered-ring law",{"challenge.arithmetic.int-le-antisymmetric.v2",NULL,2,0,challenge_int_le_antisymmetric,NULL}},
  {"int-le-translate","Derived ordered-ring law",{"challenge.arithmetic.int-le-translate.v2",NULL,2,0,challenge_int_le_translate,NULL}},
  {"int-le-translate-left","Derived ordered-ring law",{"challenge.arithmetic.int-le-translate-left.v2",NULL,2,0,challenge_int_le_translate_left,NULL}},

  {"ordered-ring","The normalized integers form an ordered commutative ring",{"challenge.arithmetic.ordered-ring.v4",NULL,2,0,challenge_ordered_ring,NULL}},
  {"int-nonnegative-natural","Nonnegative integers normalize to naturals",{"challenge.arithmetic.int-nonnegative-natural.v2",NULL,1,0,challenge_int_nonnegative_natural,NULL}},
  {"int-not-less-mul-nonnegative","Multiplication preserves integer order",{"challenge.arithmetic.int-not-less-mul-nonnegative.v2",NULL,2,0,challenge_int_not_less_mul_nonnegative,NULL}},
  {"int-not-less-mul-nonnegative-left","Multiplication preserves integer order",{"challenge.arithmetic.int-not-less-mul-nonnegative-left.v2",NULL,2,0,challenge_int_not_less_mul_nonnegative_left,NULL}},
  {"int-less-mul-positive","Multiplication preserves integer order",{"challenge.arithmetic.int-less-mul-positive.v2",NULL,2,0,challenge_int_less_mul_positive,NULL}},
  {"int-less-mul-positive-left","Multiplication preserves integer order",{"challenge.arithmetic.int-less-mul-positive-left.v2",NULL,2,0,challenge_int_less_mul_positive_left,NULL}},
  {"int-mul-cancel-positive","A positive multiplier cancels on normalized integers",{"challenge.arithmetic.int-mul-cancel-positive.v1",NULL,2,0,challenge_int_mul_cancel_positive,NULL}},

  {"int-positive-natural-mul-successor","Positive integers times nonzero naturals are positive",{"challenge.arithmetic.int-positive-natural-mul-successor.v2",NULL,2,0,challenge_int_positive_natural_mul_successor,NULL}},
  {"int-positive-natural","Positive integers normalize to nonzero naturals",{"challenge.arithmetic.int-positive-natural.v2",NULL,1,0,challenge_int_positive_natural,NULL}},
  {"int-max-zero-natural","The nonnegative part of an integer is natural",{"challenge.arithmetic.int-max-zero-natural.v3",NULL,1,0,challenge_int_max_zero_natural,NULL}},
  {"int-mul-natural-monotone","A natural multiplier preserves integer order",{"challenge.arithmetic.int-mul-natural-monotone.v2",NULL,2,0,challenge_int_mul_natural_monotone,NULL}},

  {"int-less-natural","Comparison of canonical signed naturals",{"challenge.arithmetic.int-less-natural.v2",NULL,2,0,challenge_int_less_natural,NULL}},
  {"int-less-negative-negative","Comparison of canonical signed naturals",{"challenge.arithmetic.int-less-negative-negative.v2",NULL,2,0,challenge_int_less_negative_negative,NULL}},
  {"int-less-natural-negative","Comparison of canonical signed naturals",{"challenge.arithmetic.int-less-natural-negative.v2",NULL,2,0,challenge_int_less_natural_negative,NULL}},
  {"int-less-negative-natural","Comparison of canonical signed naturals",{"challenge.arithmetic.int-less-negative-natural.v2",NULL,2,0,challenge_int_less_negative_natural,NULL}},

  {"int-less-zero-one","Zero is strictly less than one",{"challenge.arithmetic.int-less-zero-one.v2",NULL,0,0,challenge_int_less_zero_one,NULL}},
  {"int-less-successor","Integer successor preserves strict comparison",{"challenge.arithmetic.int-less-successor.v2",NULL,2,0,challenge_int_less_successor,NULL}},
  {"int-less-translate","Integer translation preserves strict comparison",{"challenge.arithmetic.int-less-translate.v2",NULL,2,0,challenge_int_less_translate,NULL}},
  {"int-less-negate","Integer negation reverses strict comparison",{"challenge.arithmetic.int-less-negate.v2",NULL,2,0,challenge_int_less_negate,NULL}},
  {"int-min-mul-nonnegative","Multiplication by a nonnegative integer preserves min",{"challenge.arithmetic.int-min-mul-nonnegative.v3",NULL,2,0,challenge_int_min_mul_nonnegative,NULL}},
  {"int-positive-mul","The product of strictly positive integers is strictly positive",{"challenge.arithmetic.int-positive-mul.v2",NULL,2,0,challenge_int_positive_mul,NULL}},

  {"int-not-less-transitive","The reverse non-strict integer order is transitive",{"challenge.arithmetic.int-not-less-transitive.v2",NULL,2,0,challenge_int_not_less_transitive,NULL}},
  {"int-less-transitive","Strict integer order is transitive",{"challenge.arithmetic.int-less-transitive.v2",NULL,2,0,challenge_int_less_transitive,NULL}},
  {"int-less-asymmetric","Strict integer order is asymmetric",{"challenge.arithmetic.int-less-asymmetric.v2",NULL,2,0,challenge_int_less_asymmetric,NULL}},
  {"int-less-comparison","Normalized integers satisfy trichotomy",{"challenge.arithmetic.int-less-comparison.v2",NULL,2,0,challenge_int_less_comparison,NULL}},
  {"int-less-irreflexive","Strict integer order is irreflexive",{"challenge.arithmetic.int-less-irreflexive.v2",NULL,1,0,challenge_int_less_irreflexive,NULL}},
  {"to-nat-closed","toNat always returns a natural",{"challenge.arithmetic.to-nat-closed.v1",NULL,1,0,challenge_to_nat_closed,NULL}},
  {"to-nat-identity","toNat is identity on naturals",{"challenge.arithmetic.to-nat-identity.v1",NULL,1,0,challenge_to_nat_identity,NULL}},
  {"to-nat-default","toNat is zero outside naturals",{"challenge.arithmetic.to-nat-default.v1",NULL,1,0,challenge_to_nat_default,NULL}},
  {"to-nat-member-natural","A normalization with a member has a natural input",{"challenge.arithmetic.to-nat-member-natural.v1",NULL,2,0,challenge_to_nat_member_natural,NULL}},
  {"natural-bounded-greatest","A nonempty subset of a finite ordinal has a greatest member",{"challenge.arithmetic.natural-bounded-greatest.v1",NULL,2,0,challenge_natural_bounded_greatest,NULL}},
  {"to-nat-idempotent","toNat is idempotent",{"challenge.arithmetic.to-nat-idempotent.v1",NULL,1,0,challenge_to_nat_idempotent,NULL}},
  {"int-zero","Zero is an integer",{"challenge.arithmetic.int-zero.v1",NULL,0,0,challenge_int_zero,NULL}},
  {"int-natural","Naturals embed into integers",{"challenge.arithmetic.int-natural.v1",NULL,1,0,challenge_int_natural,NULL}},
  {"negative-nat-closed","A normalized negative natural is an integer",{"challenge.arithmetic.negative-nat-closed.v1",NULL,1,0,challenge_negative_nat_closed,NULL}},
  {"negative-nat-disjoint","Positive natural singleton tags are not naturals",{"challenge.arithmetic.negative-nat-disjoint.v1",NULL,1,0,challenge_negative_nat_disjoint,NULL}},
  {"to-int-closed","toInt always returns an integer",{"challenge.arithmetic.to-int-closed.v1",NULL,1,0,challenge_to_int_closed,NULL}},
  {"to-int-identity","toInt is identity on integers",{"challenge.arithmetic.to-int-identity.v1",NULL,1,0,challenge_to_int_identity,NULL}},
  {"to-int-default","toInt is zero outside integers",{"challenge.arithmetic.to-int-default.v1",NULL,1,0,challenge_to_int_default,NULL}},
  {"to-int-idempotent","toInt is idempotent",{"challenge.arithmetic.to-int-idempotent.v1",NULL,1,0,challenge_to_int_idempotent,NULL}},
  {"int-neg-closed","Negation returns an integer",{"challenge.arithmetic.int-neg-closed.v1",NULL,1,0,challenge_int_neg_closed,NULL}},
  {"int-neg-involution","Double negation normalizes",{"challenge.arithmetic.int-neg-involution.v1",NULL,1,0,challenge_int_neg_involution,NULL}},
  {"int-neg-zero","Negation of zero",{"challenge.arithmetic.int-neg-zero.v1",NULL,0,0,challenge_int_neg_zero,NULL}},
  {"int-abs-natural","Absolute value returns a natural",{"challenge.arithmetic.int-abs-natural.v1",NULL,1,0,challenge_int_abs_natural,NULL}},
  {"int-succ-negative","Integer successor reduces a negative successor magnitude",{"challenge.arithmetic.int-succ-negative.v1",NULL,1,0,challenge_int_succ_negative,NULL}},
  {"int-succ-natural","Integer successor agrees with natural successor",{"challenge.arithmetic.int-succ-natural.v1",NULL,1,0,challenge_int_succ_natural,NULL}},
  {"int-neg-natural","Negation of a natural uses its signed representation",{"challenge.arithmetic.int-neg-natural.v1",NULL,1,0,challenge_int_neg_natural,NULL}},
  {"int-succ-closed","Successor returns an integer",{"challenge.arithmetic.int-succ-closed.v1",NULL,1,0,challenge_int_succ_closed,NULL}},
  {"int-prev-closed","Predecessor returns an integer",{"challenge.arithmetic.int-prev-closed.v1",NULL,1,0,challenge_int_prev_closed,NULL}},
  {"int-prev-succ","Predecessor cancels successor",{"challenge.arithmetic.int-prev-succ.v1",NULL,1,0,challenge_int_prev_succ,NULL}},
  {"int-succ-prev","Successor cancels predecessor",{"challenge.arithmetic.int-succ-prev.v1",NULL,1,0,challenge_int_succ_prev,NULL}},
  {"int-add-natural","Addition of a natural is successor iteration",{"challenge.arithmetic.int-add-natural.v1",NULL,2,0,challenge_int_add_natural,NULL}},
  {"int-add-negative","Addition of a negative natural is conjugated iteration",{"challenge.arithmetic.int-add-negative.v1",NULL,2,0,challenge_int_add_negative,NULL}},
  {"int-add-succ-right","Integer addition commutes with successor in its second argument",{"challenge.arithmetic.int-add-succ-right.v1",NULL,2,0,challenge_int_add_succ_right,NULL}},
  {"int-add-prev-left","Integer addition commutes with predecessor in its first argument",{"challenge.arithmetic.int-add-prev-left.v1",NULL,2,0,challenge_int_add_prev_left,NULL}},
  {"int-add-prev-right","Integer addition commutes with predecessor in its second argument",{"challenge.arithmetic.int-add-prev-right.v1",NULL,2,0,challenge_int_add_prev_right,NULL}},
  {"int-add-succ-left","Integer addition commutes with successor in its first argument",{"challenge.arithmetic.int-add-succ-left.v1",NULL,2,0,challenge_int_add_succ_left,NULL}},
  {"int-neg-succ","Negation exchanges successor with predecessor",{"challenge.arithmetic.int-neg-succ.v1",NULL,1,0,challenge_int_neg_succ,NULL}},
  {"int-neg-prev","Negation exchanges predecessor with successor",{"challenge.arithmetic.int-neg-prev.v1",NULL,1,0,challenge_int_neg_prev,NULL}},
  {"int-nat-add-prev-left","Predecessor commutes with natural iteration",{"challenge.arithmetic.int-nat-add-prev-left.v1",NULL,2,0,challenge_int_nat_add_prev_left,NULL}},
  {"int-nat-add-succ-left","Successor commutes with natural iteration",{"challenge.arithmetic.int-nat-add-succ-left.v1",NULL,2,0,challenge_int_nat_add_succ_left,NULL}},
  {"int-nat-add-zero-left","Adding a natural to zero returns that natural",{"challenge.arithmetic.int-nat-add-zero-left.v1",NULL,1,0,challenge_int_nat_add_zero_left,NULL}},
  {"int-nat-add-zero","Natural iteration of successor starts at toInt",{"challenge.arithmetic.int-nat-add-zero.v1",NULL,1,0,challenge_int_nat_add_zero,NULL}},
  {"int-nat-add-step","Natural successor iteration equation",{"challenge.arithmetic.int-nat-add-step.v1",NULL,2,0,challenge_int_nat_add_step,NULL}},
  {"int-nat-add-closed","Successor iteration returns an integer",{"challenge.arithmetic.int-nat-add-closed.v1",NULL,2,0,challenge_int_nat_add_closed,NULL}},
  {"int-add-closed","Addition returns an integer",{"challenge.arithmetic.int-add-closed.v1",NULL,2,0,challenge_int_add_closed,NULL}},
  {"int-add-zero-right","Adding zero normalizes",{"challenge.arithmetic.int-add-zero-right.v1",NULL,1,0,challenge_int_add_zero_right,NULL}},
  {"int-add-zero-left","Zero plus an object normalizes",{"challenge.arithmetic.int-add-zero-left.v1",NULL,1,0,challenge_int_add_zero_left,NULL}},
  {"int-add-neg","Additive inverses",{"challenge.arithmetic.int-add-neg.v1",NULL,1,0,challenge_int_add_neg,NULL}},
  {"int-add-comm","Addition is commutative",{"challenge.arithmetic.int-add-comm.v1",NULL,2,0,challenge_int_add_comm,NULL}},
  {"int-add-assoc","Addition is associative",{"challenge.arithmetic.int-add-assoc.v1",NULL,2,0,challenge_int_add_assoc,NULL}},
  {"int-sub-closed","Subtraction returns an integer",{"challenge.arithmetic.int-sub-closed.v1",NULL,2,0,challenge_int_sub_closed,NULL}},
  {"int-nat-mul-closed","Repeated addition returns an integer",{"challenge.arithmetic.int-nat-mul-closed.v1",NULL,2,0,challenge_int_nat_mul_closed,NULL}},
  {"integer-finite-sum-zero","The empty finite integer sum is zero",{"challenge.arithmetic.integer-finite-sum-zero.v1",NULL,2,2,challenge_integer_finite_sum_zero,NULL}},
  {"integer-finite-sum-step","A successor adds the value at the last index",{"challenge.arithmetic.integer-finite-sum-step.v1",NULL,2,2,challenge_integer_finite_sum_step,NULL}},
  {"integer-finite-sum-constant","A constant finite integer sum equals repeated addition",{"challenge.arithmetic.integer-finite-sum-constant.v1",NULL,2,0,challenge_integer_finite_sum_constant,NULL}},
  {"integer-finite-sum-constant-zero","A sequence of zeros has zero sum",{"challenge.arithmetic.integer-finite-sum-constant-zero.v1",NULL,2,0,challenge_integer_finite_sum_constant_zero,NULL}},
  {"integer-finite-sum-closed","A finite sum is an integer",{"challenge.arithmetic.integer-finite-sum-closed.v1",NULL,2,2,challenge_integer_finite_sum_closed,NULL}},
  {"integer-finite-sum-add","Pointwise sums preserve addition",{"challenge.arithmetic.integer-finite-sum-add.v1",NULL,2,0,challenge_integer_finite_sum_add,NULL}},
  {"integer-finite-sum-scale","A fixed integer factor commutes with a finite sum",{"challenge.arithmetic.integer-finite-sum-scale.v1",NULL,2,2,challenge_integer_finite_sum_scale,NULL}},
  {"integer-finite-sum-congruence","Pointwise agreement preserves finite sums",{"challenge.arithmetic.integer-finite-sum-congruence.v1",NULL,2,0,challenge_integer_finite_sum_congruence,NULL}},
  {"integer-finite-sum-delta","A single supported index contributes its signed value",{"challenge.arithmetic.integer-finite-sum-delta.v1",NULL,2,0,challenge_integer_finite_sum_delta,NULL}},
  {"integer-finite-sum-interchange","Finite integer matrix sums interchange their two indices",{"challenge.arithmetic.integer-finite-sum-interchange.v1",NULL,2,2,challenge_integer_finite_sum_interchange,NULL}},
  {"integer-finite-sum-reindex","A bijection between finite ordinal carriers preserves the signed sum",{"challenge.arithmetic.integer-finite-sum-reindex.v1",NULL,2,0,challenge_integer_finite_sum_reindex,NULL}},
  {"integer-finite-sum-injection","Reindex a finite sum onto an injective image with zero outside it",{"challenge.arithmetic.integer-finite-sum-injection.v1",NULL,2,0,challenge_integer_finite_sum_injection,NULL}},
  {"integer-finite-sum-groups","A finite sum equals the sum of its disjoint indexed group contributions",{"challenge.arithmetic.integer-finite-sum-groups.v1",NULL,2,0,challenge_integer_finite_sum_groups,NULL}},
  {"integer-finite-sum-transfers","Transfers across any finite permutation have signed sum zero",{"challenge.arithmetic.integer-finite-sum-transfers.v1",NULL,2,2,challenge_integer_finite_sum_transfers,NULL}},
  {"integer-finite-sum-monotone","Pointwise integer bounds preserve finite sums",{"challenge.arithmetic.integer-finite-sum-monotone.v1",NULL,2,0,challenge_integer_finite_sum_monotone,NULL}},
  {"natural-product-position","A finite product index has a block and an offset",{"challenge.arithmetic.natural-product-position.v1",NULL,2,0,challenge_natural_product_position,NULL}},
  {"int-nat-mul-zero","Repeated addition starts at zero",{"challenge.arithmetic.int-nat-mul-zero.v1",NULL,1,0,challenge_int_nat_mul_zero,NULL}},
  {"int-nat-mul-step","Repeated addition equation",{"challenge.arithmetic.int-nat-mul-step.v1",NULL,2,0,challenge_int_nat_mul_step,NULL}},
  {"int-mul-closed","Multiplication returns an integer",{"challenge.arithmetic.int-mul-closed.v1",NULL,2,0,challenge_int_mul_closed,NULL}},
  {"int-mul-zero","Multiplication by zero",{"challenge.arithmetic.int-mul-zero.v1",NULL,1,0,challenge_int_mul_zero,NULL}},
  {"int-nat-mul-neg-left","Repeated addition preserves negation",{"challenge.arithmetic.int-nat-mul-neg-left.v1",NULL,2,0,challenge_int_nat_mul_neg_left,NULL}},
  {"int-nat-mul-add-left","Repeated addition preserves sums",{"challenge.arithmetic.int-nat-mul-add-left.v1",NULL,2,0,challenge_int_nat_mul_add_left,NULL}},
  {"int-mul-neg-left","Multiplication preserves negation in its first argument",{"challenge.arithmetic.int-mul-neg-left.v1",NULL,2,0,challenge_int_mul_neg_left,NULL}},
  {"int-mul-add-left","Multiplication distributes over its first argument",{"challenge.arithmetic.int-mul-add-left.v1",NULL,2,0,challenge_int_mul_add_left,NULL}},
  {"int-mul-one-left","One is a left multiplication identity",{"challenge.arithmetic.int-mul-one-left.v1",NULL,1,0,challenge_int_mul_one_left,NULL}},
  {"int-nat-mul-one-left","Repeated addition of one counts the iterations",{"challenge.arithmetic.int-nat-mul-one-left.v1",NULL,1,0,challenge_int_nat_mul_one_left,NULL}},
  {"int-mul-natural","A natural multiplier uses repeated addition",{"challenge.arithmetic.int-mul-natural.v1",NULL,2,0,challenge_int_mul_natural,NULL}},
  {"int-mul-negative","A negative multiplier negates repeated addition",{"challenge.arithmetic.int-mul-negative.v1",NULL,2,0,challenge_int_mul_negative,NULL}},
  {"nat-recursion-congruence","Step agreement below the count implies equal natural recursions; X=(seed,n), Y=(F,G)",{"challenge.arithmetic.nat-recursion-congruence.v1",NULL,2,0,challenge_nat_recursion_congruence,NULL}},
  {"nat-recursion-constant","A recursion constantly returning its seed stays at that seed",{"challenge.arithmetic.nat-recursion-constant.v1",NULL,2,0,challenge_nat_recursion_constant,NULL}},
  {"nat-recursion-fixed-point","A seed fixed by every step is fixed by natural recursion; X=(seed,n), Y=step",{"challenge.arithmetic.nat-recursion-fixed-point.v1",NULL,2,2,challenge_nat_recursion_fixed_point,NULL}},
  {"nat-recursion-split","Split a natural recursion at an intermediate index; X=(seed,(m,n)), Y=step",{"challenge.arithmetic.nat-recursion-split.v1",NULL,2,2,challenge_nat_recursion_split,NULL}},
  {"nat-recursion-head","Perform the first transition then recurse with successor-shifted indices; X=(seed,n), Y=step",{"challenge.arithmetic.nat-recursion-head.v1",NULL,2,2,challenge_nat_recursion_head,NULL}},
  {"nat-recursion-normalized-step","Unconditional natural recursion at a normalized successor",{"challenge.arithmetic.nat-recursion-normalized-step.v1",NULL,2,2,challenge_nat_recursion_normalized_step,NULL}},
  {"int-mul-zero-left","Multiplication zero-left law",{"challenge.arithmetic.int-mul-zero-left.v1",NULL,1,0,challenge_int_mul_zero_left,NULL}},
  {"int-mul-succ-left","Multiplication succ-left law",{"challenge.arithmetic.int-mul-succ-left.v1",NULL,2,0,challenge_int_mul_succ_left,NULL}},
  {"int-mul-succ-right","Multiplication succ-right law",{"challenge.arithmetic.int-mul-succ-right.v1",NULL,2,0,challenge_int_mul_succ_right,NULL}},
  {"int-mul-prev-left","Multiplication prev-left law",{"challenge.arithmetic.int-mul-prev-left.v1",NULL,2,0,challenge_int_mul_prev_left,NULL}},
  {"int-mul-prev-right","Multiplication prev-right law",{"challenge.arithmetic.int-mul-prev-right.v1",NULL,2,0,challenge_int_mul_prev_right,NULL}},
  {"int-neg-add","Negation preserves addition",{"challenge.arithmetic.int-neg-add.v1",NULL,2,0,challenge_int_neg_add,NULL}},
  {"int-mul-one","Multiplication by one normalizes",{"challenge.arithmetic.int-mul-one.v1",NULL,1,0,challenge_int_mul_one,NULL}},
  {"int-mul-comm","Multiplication is commutative",{"challenge.arithmetic.int-mul-comm.v1",NULL,2,0,challenge_int_mul_comm,NULL}},
  {"int-mul-assoc","Multiplication is associative",{"challenge.arithmetic.int-mul-assoc.v1",NULL,2,0,challenge_int_mul_assoc,NULL}},
  {"int-distributive","Multiplication distributes over addition",{"challenge.arithmetic.int-distributive.v1",NULL,2,0,challenge_int_distributive,NULL}},
  {"int-pow-zero","Zeroth power is one",{"challenge.arithmetic.int-pow-zero.v1",NULL,1,0,challenge_int_pow_zero,NULL}},
  {"int-pow-step","Natural exponent recursion equation",{"challenge.arithmetic.int-pow-step.v1",NULL,2,0,challenge_int_pow_step,NULL}},
  {"int-pow-closed","Powers return integers",{"challenge.arithmetic.int-pow-closed.v1",NULL,2,0,challenge_int_pow_closed,NULL}},
  {"int-min-closed","Min returns an integer",{"challenge.arithmetic.int-min-closed.v2",NULL,2,0,challenge_int_min_closed,NULL}},
  {"int-min-idempotent","Min of repeated arguments normalizes",{"challenge.arithmetic.int-min-idempotent.v2",NULL,1,0,challenge_int_min_idempotent,NULL}},
  {"int-min-comm","Min is commutative",{"challenge.arithmetic.int-min-comm.v2",NULL,2,0,challenge_int_min_comm,NULL}},
  {"int-min-assoc","Min is associative",{"challenge.arithmetic.int-min-assoc.v2",NULL,2,0,challenge_int_min_assoc,NULL}},
  {"int-min-absorption","Min absorption",{"challenge.arithmetic.int-min-absorption.v3",NULL,2,0,challenge_int_min_absorption,NULL}},
  {"int-min-translate","Min commutes with integer translation",{"challenge.arithmetic.int-min-translate.v2",NULL,2,0,challenge_int_min_translate,NULL}},
  {"int-min-negate","Negation reverses min",{"challenge.arithmetic.int-min-negate.v3",NULL,2,0,challenge_int_min_negate,NULL}},
  {"int-max-closed","Max returns an integer",{"challenge.arithmetic.int-max-closed.v3",NULL,2,0,challenge_int_max_closed,NULL}},
  {"int-max-idempotent","Max of repeated arguments normalizes",{"challenge.arithmetic.int-max-idempotent.v3",NULL,1,0,challenge_int_max_idempotent,NULL}},
  {"int-max-comm","Max is commutative",{"challenge.arithmetic.int-max-comm.v3",NULL,2,0,challenge_int_max_comm,NULL}},
  {"int-max-assoc","Max is associative",{"challenge.arithmetic.int-max-assoc.v3",NULL,2,0,challenge_int_max_assoc,NULL}},
  {"int-max-absorption","Max absorption",{"challenge.arithmetic.int-max-absorption.v3",NULL,2,0,challenge_int_max_absorption,NULL}},
  {"int-max-translate","Max commutes with integer translation",{"challenge.arithmetic.int-max-translate.v3",NULL,2,0,challenge_int_max_translate,NULL}},
  {"int-max-negate","Negation reverses max",{"challenge.arithmetic.int-max-negate.v3",NULL,2,0,challenge_int_max_negate,NULL}},
};
const DefinitionChallenge *arithmetic_challenges(size_t *count) { *count=sizeof(challenges)/sizeof(*challenges); return challenges; }
const DefinitionChallenge *arithmetic_challenge(const char *name) {
  size_t count; const DefinitionChallenge *list=arithmetic_challenges(&count);
  for (size_t i=0;i<count;++i) if (!strcmp(name,list[i].name)) return list+i;
  return NULL;
}
