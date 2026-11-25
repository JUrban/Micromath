#include "internal.h"
#include "quiz-match.h"
#define G(i) four_color_quiz_match_require(s,i)
static Symbol number(DefinitionState*s,unsigned n){Symbol v=definition_symbol(s,"bool.False"),su=require_natural_successor(s);while(n--)v=definition_unary(s,su,v);return v;}
static Symbol field(DefinitionState*s,Symbol v,unsigned i){Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");while(i--)v=definition_unary(s,p1,v);return definition_unary(s,p0,v);}
#define AT(a,b) A(at,a,b)
#define LEN(a) U(len,a)
#define LT(a,b) A(lt,a,b)
#define ADD(a,b) A(add,a,b)
#define SUB(a,b) A(sub,a,b)
#define N(i) R(nums[i])
#define COMMON Operations o=operations(s);Symbol at=G(SC_AT),lt=G(SC_LT),len=require_list_length(s),add=G(SC_ADD),sub=G(SC_SUB);Symbol nums[21];for(unsigned ni=0;ni<21;++ni)nums[ni]=number(s,ni);(void)o;(void)at;(void)lt;(void)len;(void)add;(void)sub;(void)nums
#define DATA(v) Symbol quiz=field(s,v,0),hub=field(s,v,1),box=field(s,v,2),locs=field(s,v,3);(void)quiz;(void)hub;(void)box;(void)locs
/* X=(sector,cell),Y=C. Invalid reads do not manufacture an exact degree. */
static Symbol cell(DefinitionState*s){COMMON;DATA(Y);const DefinitionExpr*i=P0(R(X)),*five=ADD(i,ADD(ADD(i,i),ADD(i,i)));return E(AT(R(box),ADD(five,P1(R(X)))));}
/* Singleton interval -> its degree, otherwise zero (never a quiz arity). */
static Symbol arity(DefinitionState*s){COMMON;Symbol su=require_natural_successor(s);return E(ITE(EQ(P1(R(X)),U(su,P0(R(X)))),P0(R(X)),ZERO));}
static Symbol next(DefinitionState*s){COMMON;DATA(Y);return E(ITE(EQ(ADD(R(X),N(1)),R(hub)),ZERO,ADD(R(X),N(1))));}
static Symbol prev(DefinitionState*s){COMMON;DATA(Y);return E(ITE(EQ(R(X),ZERO),SUB(R(hub),N(1)),SUB(R(X),N(1))));}
/* X=sector. Return fan offset 0..3, or 4 on unknown/out-of-range degree. */
static Symbol fan(DefinitionState*s){COMMON;Symbol c=G(QM_CELL),a=G(QM_ARITY);const DefinitionExpr*d=U(a,A(c,PAIR(R(X),ZERO),R(Y)));return E(ITE(AND(NOT(LT(d,N(5))),LT(d,N(9))),SUB(d,N(5)),N(4)));}
/* Inner spoke root y=F^j(N(x)), j=kind-13, x=F^sector(anchor).
 * For spoke degree d, 2<=j<=d-2. Its edge mate is fan(j-2)r, except
 * at j=d-2 where it is Zhat. R(y) is Zfan(d-j-3)l (or Zhatr).
 * L is deliberately unsupported: source quiz roots are always R. */
static Symbol inner_degree(DefinitionState*s){COMMON;Symbol pv=G(QM_PREV),cell=G(QM_CELL),arity=G(QM_ARITY);return E(U(arity,A(cell,PAIR(A(pv,P1(R(X)),R(Y)),ZERO),R(Y))));}
static Symbol inner_valid(DefinitionState*s){COMMON;Symbol deg=G(QM_INNER_DEGREE);const DefinitionExpr*k=P0(R(X)),*d=A(deg,R(X),R(Y));return E(AND(NOT(LT(k,N(15))),AND(LT(k,N(20)),AND(NOT(LT(d,N(5))),AND(LT(d,N(9)),NOT(LT(d,SUB(k,N(11)))))))));}
static Symbol root_partner(DefinitionState*s){COMMON;Symbol deg=G(QM_INNER_DEGREE);return E(PAIR(ITE(EQ(A(deg,R(X),R(Y)),SUB(P0(R(X)),N(11))),N(4),SUB(P0(R(X)),N(4))),P1(R(X))));}
static Symbol step(DefinitionState*s,bool left){COMMON;Symbol nx=G(QM_NEXT),pv=G(QM_PREV),fan=G(QM_FAN);
 const DefinitionExpr*k=P0(R(X)),*i=P1(R(X)),*pre=A(pv,i,R(Y)),*nxt=A(nx,i,R(Y)),*fl=A(fan,i,R(Y)),*fr=A(fan,pre,R(Y));
 Symbol zl=E(PAIR(ITE(LT(fl,N(4)),ADD(N(7),fl),ZERO),nxt));
 Symbol zr=E(PAIR(ITE(LT(fr,N(4)),ADD(N(11),fr),ZERO),i));
 Symbol result=E(PAIR(ZERO,i));
 for(unsigned kind=14;kind;--kind){
  Symbol v=0;
  if(left){switch(kind){case 1:v=E(PAIR(N(2),pre));break;case 2:v=E(PAIR(N(4),i));break;case 3:v=E(PAIR(N(3),nxt));break;case 4:v=E(R(zl));break;case 5:v=E(R(zr));break;case 6:v=E(PAIR(N(1),i));break;case 7:v=E(PAIR(N(6),i));break;case 8:case 9:case 10:v=E(PAIR(N(kind-1),i));break;}}
  else{switch(kind){case 1:v=E(PAIR(N(3),nxt));break;case 2:v=E(PAIR(N(2),pre));break;case 3:v=E(PAIR(N(4),i));break;case 4:v=E(R(zr));break;case 5:v=E(PAIR(N(1),i));break;case 6:v=E(R(zl));break;case 11:v=E(PAIR(N(5),pre));break;case 12:case 13:case 14:v=E(PAIR(N(kind-1),i));break;}}
  if(v)result=E(ITE(EQ(k,N(kind)),R(v),R(result)));
 }
 if(!left){Symbol valid=G(QM_INNER_VALID),deg=G(QM_INNER_DEGREE);
  result=E(ITE(LT(P0(R(X)),N(15)),R(result),ITE(A(valid,R(X),R(Y)),PAIR(SUB(ADD(A(deg,R(X),R(Y)),N(17)),P0(R(X))),P1(R(X))),PAIR(ZERO,P1(R(X))))));
 }
 return result;
}
static Symbol step_l(DefinitionState*s){return step(s,true);}
static Symbol step_r(DefinitionState*s){return step(s,false);}
static Symbol range(DefinitionState*s){COMMON;DATA(Y);Symbol pv=G(QM_PREV),cell=G(QM_CELL),arity=G(QM_ARITY),fan=G(QM_FAN);
 const DefinitionExpr*k=P0(R(X)),*i=P1(R(X)),*pre=A(pv,i,R(Y)),*f=A(fan,pre,R(Y));
 Symbol result=o.zero;
 for(unsigned kind=14;kind;--kind){
  Symbol value=o.zero;
  if(kind==1)value=hub;
  else if(kind==2||kind==5)value=E(U(arity,A(cell,PAIR(pre,ZERO),R(Y))));
  else if(kind==3||kind==6)value=E(U(arity,A(cell,PAIR(i,ZERO),R(Y))));
  else if(kind==4||kind==7)value=E(U(arity,A(cell,PAIR(i,N(1)),R(Y))));
  else if(kind==11)value=E(U(arity,A(cell,PAIR(pre,N(1)),R(Y))));
  else if(kind>=8&&kind<=10)value=E(ITE(AND(LT(N(kind-8),f),LT(f,N(4))),U(arity,A(cell,PAIR(pre,ADD(N(1),SUB(f,N(kind-8)))),R(Y))),ZERO));
  else if(kind>=12)value=E(ITE(AND(LT(N(kind-12),f),LT(f,N(4))),U(arity,A(cell,PAIR(pre,N(kind-10)),R(Y))),ZERO));
  result=E(ITE(EQ(k,N(kind)),R(value),R(result)));
 }
 Symbol valid=G(QM_INNER_VALID),deg=G(QM_INNER_DEGREE);
 return E(ITE(LT(P0(R(X)),N(15)),R(result),ITE(A(valid,R(X),R(Y)),A(deg,R(X),R(Y)),ZERO)));
}
static Symbol same(DefinitionState*s){Operations o=operations(s);return E(AND(EQ(P0(R(X)),P0(R(Y))),EQ(P1(R(X)),P1(R(Y)))));}
static Symbol row(DefinitionState*s){COMMON;DATA(Y);Symbol rows=field(s,quiz,1),r=E(AT(R(rows),R(X))),tag=field(s,r,0),degree=field(s,r,1),li=field(s,r,2),ri=field(s,r,3),l=G(QM_STEP_L),rt=G(QM_STEP_R),range=G(QM_RANGE),same=G(QM_SAME);
 const DefinitionExpr*z=AT(R(locs),R(X)),*zl=A(l,z,R(Y)),*zr=A(rt,z,R(Y));
 Symbol left=E(A(same,AT(R(locs),R(li)),ITE(EQ(R(tag),N(5)),A(l,zl,R(Y)),zl)));
 Symbol right=E(A(same,AT(R(locs),R(ri)),ITE(EQ(R(tag),N(6)),A(rt,zr,R(Y)),zr)));
 Symbol children=E(AND(ITE(OR(EQ(R(tag),N(2)),OR(EQ(R(tag),N(4)),EQ(R(tag),N(5)))),R(left),ONE),ITE(OR(EQ(R(tag),N(3)),OR(EQ(R(tag),N(4)),EQ(R(tag),N(6)))),R(right),ONE)));
 Symbol test=E(A(range,ITE(EQ(R(tag),N(5)),zl,ITE(EQ(R(tag),N(6)),zr,z)),R(Y)));
 return E(AND(LT(P0(z),N(20)),AND(LT(P1(z),R(hub)),ITE(EQ(R(tag),ZERO),ONE,AND(EQ(R(test),R(degree)),R(children))))));
}
static Symbol all(DefinitionState*s){Operations o=operations(s);Symbol rec=require_natural_recursion(s),row=G(QM_ROW);return E(A(rec,PAIR(ONE,R(X)),AND(P1(B),A(row,P0(B),L(R(Y))))));}
static Symbol check(DefinitionState*s){COMMON;DATA(X);Symbol rows=field(s,quiz,1),lr=field(s,quiz,2),rr=field(s,quiz,3),qc=G(QZ_CHECK),scan=G(QM_ALL),nx=G(QM_NEXT);
 const DefinitionExpr*a=AT(R(locs),R(lr)),*b=AT(R(locs),R(rr)),*ak=P0(a),*bk=P0(b),*ai=P1(a),*bi=P1(b);
 Symbol spoke=E(AND(EQ(ai,bi),OR(AND(EQ(ak,N(3)),EQ(bk,N(5))),AND(EQ(ak,N(5)),EQ(bk,N(3))))));
 Symbol hubedge=E(OR(AND(EQ(ak,N(1)),AND(EQ(bk,N(2)),EQ(bi,A(nx,ai,R(X))))),AND(EQ(ak,N(2)),AND(EQ(bk,N(1)),EQ(ai,A(nx,bi,R(X)))))));
 Symbol valid=G(QM_INNER_VALID),partner=G(QM_ROOT_PARTNER),same=G(QM_SAME);
 Symbol inner=E(OR(AND(A(valid,a,R(X)),A(same,A(partner,a,R(X)),b)),AND(A(valid,b,R(X)),A(same,A(partner,b,R(X)),a))));
 const DefinitionExpr*five=ADD(R(hub),ADD(ADD(R(hub),R(hub)),ADD(R(hub),R(hub))));
 return E(AND(LT(N(4),R(hub)),AND(EQ(LEN(R(box)),five),AND(EQ(LEN(R(locs)),LEN(R(rows))),AND(OR(OR(R(spoke),R(hubedge)),R(inner)),AND(A(scan,LEN(R(rows)),R(X)),U(qc,R(quiz))))))));
}
static const DefinitionRecipe recipes[]={
#define D(name,arity,body) {"definition.fourcolor.quizmatch." name ".v2",name,arity,0,body,NULL}
 D("quizBoxCell",2,cell),D("quizExactArity",1,arity),D("quizSectorNext",2,next),D("quizSectorPrev",2,prev),D("quizFanOffset",2,fan),D("quizInnerSpokeDegree",2,inner_degree),D("quizInnerSpokeValid",2,inner_valid),D("quizRootPartner",2,root_partner),D("quizLocationL",2,step_l),D("quizLocationR",2,step_r),D("quizLocationArity",2,range),D("quizLocationSame",2,same),D("quizMatchRow",2,row),D("quizMatchAll",2,all),D("quizMatchCheck",1,check)
};
Symbol four_color_quiz_match_require(DefinitionState*s,unsigned i){if(i<QZ_OPS)return four_color_quiz_require(s,i);definitions_require(i<QM_OPS,"quiz-match operation index");return definition_require(s,&recipes[i-QZ_OPS]);}
const char*four_color_quiz_match_name(unsigned i){if(i<QZ_OPS)return four_color_quiz_name(i);definitions_require(i<QM_OPS,"quiz-match operation index");return recipes[i-QZ_OPS].name;}
bool four_color_quiz_match_fold(unsigned i,unsigned*row,unsigned*mode){if(i<QZ_OPS)return four_color_quiz_fold(i,row,mode);if(i==QM_ALL){*row=QM_ROW;*mode=0;return true;}return false;}
