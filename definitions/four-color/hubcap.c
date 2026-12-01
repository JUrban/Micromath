#include "internal.h"
#include "structure.h"
#include "hubcap.h"
#define G(i) four_color_hubcap_require(s,i)
#define AT(a,b) A(at,a,b)
#define LEN(a) U(len,a)
#define NAT(a) U(nat,a)
#define ADD(a,b) A(add,a,b)
#define LT(a,b) A(lt,a,b)
#define N1 U(succ,ZERO)
#define N2 U(succ,N1)
#define COMMON Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),add=four_color_structure_require(s,SC_ADD),lt=four_color_structure_require(s,SC_LT),len=require_list_length(s),nat=require_to_nat(s),succ=require_natural_successor(s);(void)o;(void)at;(void)add;(void)lt;(void)len;(void)nat;(void)succ
/* Natural constants deliberately use the ground evaluator's successor encoding. */
static Symbol number(DefinitionState*s,unsigned n){Symbol v=definition_symbol(s,"bool.False"),su=require_natural_successor(s);while(n--)v=definition_unary(s,su,v);return v;}
/* Weight sum data=(position,rows), row indexed by X. */
static Symbol weight_row(DefinitionState*s){COMMON;
 const DefinitionExpr *r=AT(P1(R(Y)),R(X)),*sites=P0(r),*w=NAT(P0(P1(r))),*i=P0(R(Y));
 return E(ADD(ITE(EQ(AT(sites,ZERO),i),w,ZERO),ITE(AND(EQ(LEN(sites),N2),EQ(AT(sites,N1),i)),w,ZERO)));}
static Symbol cover_row(DefinitionState*s){COMMON;Symbol sum=G(HC_WEIGHT_SUM);
 return E(EQ(A(sum,LEN(P1(R(Y))),PAIR(R(X),P1(R(Y)))),N2));}
static Symbol entry_row(DefinitionState*s){COMMON;
 const DefinitionExpr *r=AT(P1(R(Y)),R(X)),*sites=P0(r),*n=NAT(P0(R(Y))),*w=NAT(P0(P1(r)));
 return E(AND(OR(EQ(LEN(sites),N1),EQ(LEN(sites),N2)),AND(OR(EQ(w,N1),EQ(w,N2)),AND(LT(AT(sites,ZERO),n),ITE(EQ(LEN(sites),N2),LT(AT(sites,N1),n),ONE)))));}
static Symbol magnitude_row(DefinitionState*s,bool negative){COMMON;
 const DefinitionExpr *r=AT(P1(R(Y)),R(X)),*signs=P1(P1(r)),*v=NAT(negative?P1(signs):P0(signs));
 return E(ITE(EQ(NAT(P0(P1(r))),N1),v,ADD(v,v)));}
static Symbol pos_row(DefinitionState*s){return magnitude_row(s,false);}
static Symbol neg_row(DefinitionState*s){return magnitude_row(s,true);}
static Symbol fold(DefinitionState*s,unsigned row,unsigned mode){COMMON;Symbol rec=require_natural_recursion(s),r=G(row);
 const DefinitionExpr *value=A(r,P0(B),L(R(Y))),*next=mode==2?ADD(P1(B),value):AND(P1(B),value);
 return E(A(rec,PAIR(mode?ZERO:ONE,R(X)),next));}
#define FOLD(fn,row,mode) static Symbol fn(DefinitionState*s){return fold(s,row,mode);}
FOLD(weight_sum,HC_WEIGHT_ROW,2) FOLD(cover_all,HC_COVER_ROW,0)
FOLD(entry_all,HC_ENTRY_ROW,0) FOLD(pos_sum,HC_POS_ROW,2) FOLD(neg_sum,HC_NEG_ROW,2)
static Symbol check(DefinitionState*s){COMMON;Symbol valid=G(HC_ENTRY_ALL),cover=G(HC_COVER_ALL),pos=G(HC_POS_SUM),neg=G(HC_NEG_SUM),c120=number(s,120);
 Symbol n=E(NAT(P0(R(X)))),twice=E(ADD(R(n),R(n))),four=E(ADD(R(twice),R(twice))),five=E(ADD(R(n),R(four))),ten=E(ADD(R(five),R(five))),twenty=E(ADD(R(ten),R(ten)));
 const DefinitionExpr *size=LEN(P1(R(X))),*lhs=ADD(A(pos,size,R(X)),R(c120)),*rhs=ADD(ADD(R(twenty),A(neg,size,R(X))),N1);
 return E(AND(A(valid,size,R(X)),AND(A(cover,R(n),R(X)),NOT(LT(rhs,lhs)))));}
/* Premise row data=(H,scores); this is interpreted, not ground-evaluated. */
static Symbol premise_row(DefinitionState*s){COMMON;Symbol zi=require_to_int(s),plus=require_integer_add(s),minus=require_integer_sub(s),le=require_integer_le(s);
 const DefinitionExpr *r=AT(P1(P0(R(Y))),R(X)),*sites=P0(r),*scores=P1(R(Y)),*a=U(zi,AT(scores,AT(sites,ZERO))),*b=U(zi,AT(scores,AT(sites,N1))),*signs=P1(P1(r));
 return E(A(le,ITE(EQ(LEN(sites),N2),A(plus,a,b),a),A(minus,NAT(P0(signs)),NAT(P1(signs)))));}
static Symbol premises(DefinitionState*s){COMMON;Symbol rec=require_natural_recursion(s),row=G(HC_PREMISE_ROW);
 return E(A(rec,PAIR(ONE,LEN(P1(R(X)))),AND(P1(B),A(row,P0(B),PAIR(L(R(X)),L(R(Y)))))));}
static Symbol total(DefinitionState*s){COMMON;Symbol rec=require_natural_recursion(s),plus=require_integer_add(s),zi=require_to_int(s);
 return E(A(rec,PAIR(ZERO,NAT(P0(R(X)))),A(plus,P1(B),U(zi,AT(L(R(Y)),P0(B))))));}
static Symbol charge(DefinitionState*s){COMMON;Symbol sum=G(HC_TOTAL),plus=require_integer_add(s),minus=require_integer_sub(s),mul=require_integer_mul(s),c10=number(s,10),c60=number(s,60);
 return E(A(plus,A(minus,R(c60),A(mul,R(c10),NAT(P0(R(X))))),A(sum,R(X),R(Y))));}
static Symbol conclusion(DefinitionState*s){Operations o=operations(s);Symbol prem=G(HC_PREMISES),ch=G(HC_CHARGE),le=require_integer_le(s);
 return E(AI(A(prem,L(R(X)),B),A(le,A(ch,L(R(X)),B),ZERO)));}
static const DefinitionRecipe recipes[]={
#define D(name,arity,body) {"definition.fourcolor.hubcap." name ".v1",name,arity,0,body,NULL}
 D("hubcapWeightRow",2,weight_row),D("hubcapWeightSum",2,weight_sum),
 D("hubcapCoverRow",2,cover_row),D("hubcapCoverAll",2,cover_all),
 D("hubcapEntryRow",2,entry_row),D("hubcapEntryAll",2,entry_all),
 D("hubcapPositiveRow",2,pos_row),D("hubcapPositiveSum",2,pos_sum),
 D("hubcapNegativeRow",2,neg_row),D("hubcapNegativeSum",2,neg_sum),
 D("hubcapCheck",1,check),D("hubcapPremiseRow",2,premise_row),
 D("hubcapPremises",2,premises),D("hubcapTotal",2,total),
 D("hubcapCharge",2,charge),D("hubcapConclusion",1,conclusion)
};
Symbol four_color_hubcap_require(DefinitionState*s,unsigned i){definitions_require(i<HC_OPS,"hubcap operation index");return definition_require(s,&recipes[i]);}
const char *four_color_hubcap_name(unsigned i){definitions_require(i<HC_OPS,"hubcap operation index");return recipes[i].name;}
bool four_color_hubcap_fold(unsigned i,unsigned *row,unsigned *mode){if(i<HC_CHECK&&(i&1)){*row=i-1;*mode=(i==HC_COVER_ALL||i==HC_ENTRY_ALL)?0:2;return true;}return false;}

static Symbol natural_sum_meaning(DefinitionState *s,unsigned operation,unsigned row){
 Operations o=operations(s);Symbol raw=G(operation),item=G(row),sum=require_integer_finite_sum(s),
  natural=require_natural(s),norm=require_to_nat(s);
 const DefinitionExpr *body=U(norm,A(item,B,L(R(Y))));
 const DefinitionExpr *value=A(raw,R(X),R(Y)),*semantic=A(sum,R(X),body);
 return E(IMP(U(natural,R(X)),AND(U(natural,value),EQ(value,semantic))));
}
Symbol four_color_hubcap_weight_sum_body(DefinitionState *s){return natural_sum_meaning(s,HC_WEIGHT_SUM,HC_WEIGHT_ROW);}
Symbol four_color_hubcap_positive_sum_body(DefinitionState *s){return natural_sum_meaning(s,HC_POS_SUM,HC_POS_ROW);}
Symbol four_color_hubcap_negative_sum_body(DefinitionState *s){return natural_sum_meaning(s,HC_NEG_SUM,HC_NEG_ROW);}
Symbol four_color_hubcap_total_sum_body(DefinitionState *s){
 Operations o=operations(s);Symbol total=G(HC_TOTAL),sum=require_integer_finite_sum(s),normal=require_to_nat(s),
  zi=require_to_int(s),at=four_color_structure_require(s,SC_AT);
 return E(EQ(R(total),A(sum,U(normal,V0),U(zi,A(at,L(R(Y)),B)))));
}

Symbol four_color_hubcap_weighted_aggregation_body(DefinitionState *s){
 Operations o=operations(s);Symbol hcheck=G(HC_CHECK),safe=G(HC_CONCLUSION);
 return E(IMP(U(hcheck,R(X)),U(safe,R(X))));
}
