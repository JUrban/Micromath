#include "internal.h"
#include "structure.h"
#include "parts.h"
#define G(i) four_color_parts_require(s,i)
#define AT(a,b) A(at,a,b)
#define LEN(a) U(len,a)
#define NAT(a) U(nat,a)
#define LT(a,b) A(lt,a,b)
#define LE(a,b) NOT(LT(b,a))
#define ADD(a,b) A(add,a,b)
#define SUB(a,b) A(sub,a,b)
#define LO(a) NAT(P0(a))
#define HI(a) NAT(P1(a))
#define INF(a) EQ(HI(a),ZERO)
#define MIN(a,b) ITE(LT(a,b),a,b)
#define MAX(a,b) ITE(LT(a,b),b,a)
#define COMMON Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),len=require_list_length(s),nat=require_to_nat(s);(void)o;(void)at;(void)lt;(void)add;(void)sub;(void)len;(void)nat
static Symbol empty(DefinitionState*s){COMMON;return E(AND(NOT(INF(R(X))),LE(HI(R(X)),LO(R(X)))));}
static Symbol contains(DefinitionState*s){COMMON;return E(AND(LE(LO(R(X)),NAT(R(Y))),OR(INF(R(X)),LT(NAT(R(Y)),HI(R(X))))));}
static Symbol subset(DefinitionState*s){COMMON;Symbol em=G(PT_EMPTY);
 return E(OR(U(em,R(X)),AND(LE(LO(R(Y)),LO(R(X))),OR(INF(R(Y)),AND(NOT(INF(R(X))),LE(HI(R(X)),HI(R(Y))))))));}
static Symbol disjoint(DefinitionState*s){COMMON;Symbol em=G(PT_EMPTY);
 return E(OR(OR(U(em,R(X)),U(em,R(Y))),OR(AND(NOT(INF(R(X))),LE(HI(R(X)),LO(R(Y)))),AND(NOT(INF(R(Y))),LE(HI(R(Y)),LO(R(X)))))));}
static Symbol meet(DefinitionState*s){COMMON;
 return E(PAIR(MAX(LO(R(X)),LO(R(Y))),ITE(INF(R(X)),HI(R(Y)),ITE(INF(R(Y)),HI(R(X)),MIN(HI(R(X)),HI(R(Y)))))));}
static Symbol same(DefinitionState*s){COMMON;return E(AND(EQ(LO(R(X)),LO(R(Y))),EQ(HI(R(X)),HI(R(Y)))));}
static Symbol range_at(DefinitionState*s){COMMON;return E(ITE(LT(NAT(R(Y)),LEN(R(X))),AT(R(X),R(Y)),PAIR(ZERO,ZERO)));}
/* j+(cut) modulo n, for j<n and cut<=n. No finite surrogate for infinity. */
static Symbol rot_index(DefinitionState*s){COMMON;const DefinitionExpr *v=ADD(R(X),P1(R(Y)));return E(ITE(LT(v,NAT(P0(R(Y)))),v,SUB(v,P0(R(Y)))));}
static Symbol field(DefinitionState*s,Symbol v,unsigned i){Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");while(i--)v=definition_unary(s,p1,v);return definition_unary(s,p0,v);}
#define DATA(base) Symbol kind=field(s,base,0),p=field(s,base,1),q=field(s,base,2),r=field(s,base,3),index=field(s,base,4),cut=field(s,base,5);(void)kind;(void)p;(void)q;(void)r;(void)index;(void)cut
static Symbol sub_row(DefinitionState*s){COMMON;DATA(Y);Symbol range=G(PT_AT),subsets=G(PT_SUBSET);
 return E(A(subsets,A(range,R(p),R(X)),A(range,R(q),R(X))));}
static Symbol meet_row(DefinitionState*s){COMMON;DATA(Y);Symbol range=G(PT_AT),intersection=G(PT_MEET),equal=G(PT_SAME);
 return E(A(equal,AT(R(r),R(X)),A(intersection,A(range,R(p),R(X)),A(range,R(q),R(X)))));}
static Symbol split_row(DefinitionState*s){COMMON;DATA(Y);Symbol intersection=G(PT_MEET),equal=G(PT_SAME),succ=require_natural_successor(s);
 const DefinitionExpr *v=AT(R(p),R(X)),*k=U(succ,R(cut));
 return E(AND(A(equal,AT(R(q),R(X)),ITE(EQ(R(X),NAT(R(index))),A(intersection,v,PAIR(ZERO,k)),v)),A(equal,AT(R(r),R(X)),ITE(EQ(R(X),NAT(R(index))),A(intersection,v,PAIR(k,ZERO)),v))));}
static Symbol rot_row(DefinitionState*s){COMMON;DATA(Y);Symbol equal=G(PT_SAME),rotate=G(PT_ROT_INDEX);
 return E(A(equal,AT(R(q),R(X)),AT(R(p),A(rotate,R(X),PAIR(LEN(R(p)),R(cut))))));}
/* Row data=(box,degree vector). Values are normalized by rangeContains. */
static Symbol fit_row(DefinitionState*s){COMMON;Symbol has=G(PT_CONTAINS);return E(A(has,AT(P0(R(Y)),R(X)),AT(P1(R(Y)),R(X))));}
/* Data=(box,(degree vector,cut)); inverse rotation of the observation vector. */
static Symbol shift_row(DefinitionState*s){COMMON;Symbol has=G(PT_CONTAINS),rotate=G(PT_ROT_INDEX);
 const DefinitionExpr *n=LEN(P0(R(Y))),*back=SUB(n,P1(P1(R(Y)))),*j=A(rotate,R(X),PAIR(n,back));
 return E(A(has,AT(P0(R(Y)),R(X)),AT(P0(P1(R(Y))),j)));}
static Symbol fold(DefinitionState*s,unsigned row){Operations o=operations(s);Symbol rec=require_natural_recursion(s),r=G(row);
 return E(A(rec,PAIR(ONE,R(X)),AND(P1(B),A(r,P0(B),L(R(Y))))));}
#define FOLD(fn,row) static Symbol fn(DefinitionState*s){return fold(s,row);}
FOLD(sub_all,PT_SUB_ROW) FOLD(meet_all,PT_MEET_ROW) FOLD(split_all,PT_SPLIT_ROW)
FOLD(rot_all,PT_ROT_ROW) FOLD(fit_all,PT_FIT_ROW) FOLD(shift_all,PT_SHIFT_ROW)
static Symbol number(DefinitionState*s,unsigned n){Symbol v=definition_symbol(s,"bool.False"),su=require_natural_successor(s);while(n--)v=definition_unary(s,su,v);return v;}
Symbol four_color_part_rotation_certificate(DefinitionState *s,Symbol box,Symbol rotated,Symbol cut){
 Operations o=operations(s);
 Symbol kind=number(s,4);
 return E(PAIR(R(kind),PAIR(R(box),PAIR(R(rotated),PAIR(ZERO,PAIR(ZERO,PAIR(R(cut),ZERO)))))));
}
static Symbol check(DefinitionState*s){COMMON;DATA(X);Symbol contain=G(PT_SUB_ALL),intersection=G(PT_MEET_ALL),split=G(PT_SPLIT_ALL),rotate=G(PT_ROT_ALL),apart=G(PT_DISJOINT);
 Symbol n1=number(s,1),n2=number(s,2),n3=number(s,3),n4=number(s,4);
 const DefinitionExpr *np=LEN(R(p)),*nq=LEN(R(q)),*nr=LEN(R(r));
 Symbol a=E(AND(LE(nq,np),A(contain,nq,R(X))));
 Symbol b=E(AND(LT(NAT(R(index)),np),AND(LT(NAT(R(index)),nq),A(apart,AT(R(p),R(index)),AT(R(q),R(index))))));
 Symbol c=E(AND(EQ(nr,MAX(np,nq)),A(intersection,nr,R(X))));
 Symbol d=E(AND(LT(NAT(R(index)),np),AND(EQ(np,nq),AND(EQ(np,nr),A(split,np,R(X))))));
 Symbol e=E(AND(EQ(np,nq),AND(LE(NAT(R(cut)),np),A(rotate,np,R(X)))));
 return E(ITE(EQ(NAT(R(kind)),ZERO),R(a),ITE(EQ(NAT(R(kind)),R(n1)),R(b),ITE(EQ(NAT(R(kind)),R(n2)),R(c),ITE(EQ(NAT(R(kind)),R(n3)),R(d),AND(EQ(NAT(R(kind)),R(n4)),R(e)))))));
}
static Symbol fit(DefinitionState*s){COMMON;Symbol scan=G(PT_FIT_ALL);return E(A(scan,LEN(R(X)),PAIR(R(X),R(Y))));}
static Symbol shift_fit(DefinitionState*s){COMMON;Symbol scan=G(PT_SHIFT_ALL);return E(A(scan,LEN(R(X)),PAIR(R(X),R(Y))));}
/* Pointwise consumer contract: X=certificate, Y=degree observations. */
static Symbol instance(DefinitionState*s){COMMON;DATA(X);Symbol f=G(PT_FIT),shift=G(PT_SHIFT_FIT);
 Symbol n1=number(s,1),n2=number(s,2),n3=number(s,3),n4=number(s,4);
 const DefinitionExpr *fp=A(f,R(p),R(Y)),*fq=A(f,R(q),R(Y)),*fr=A(f,R(r),R(Y)),*low=LE(NAT(AT(R(Y),R(index))),NAT(R(cut)));
 Symbol a=E(IMP(fp,fq));
 Symbol b=E(NOT(AND(fp,fq)));
 Symbol c=E(EQ(fr,AND(fp,fq)));
 Symbol d=E(AND(EQ(fq,AND(fp,low)),EQ(fr,AND(fp,NOT(low)))));
 Symbol e=E(IMP(EQ(LEN(R(Y)),LEN(R(p))),EQ(fq,A(shift,R(p),PAIR(R(Y),R(cut))))));
 return E(ITE(EQ(NAT(R(kind)),ZERO),R(a),ITE(EQ(NAT(R(kind)),R(n1)),R(b),ITE(EQ(NAT(R(kind)),R(n2)),R(c),ITE(EQ(NAT(R(kind)),R(n3)),R(d),AND(EQ(NAT(R(kind)),R(n4)),R(e)))))));
}
static Symbol conclusion(DefinitionState*s){Operations o=operations(s);Symbol inst=G(PT_INSTANCE);return E(AI(ONE,A(inst,L(R(X)),B)));}
/* Ground samples for checking definitions independently of checker-soundness. */
static Symbol sample(DefinitionState*s){Operations o=operations(s);Symbol inst=G(PT_INSTANCE);return E(A(inst,P0(R(X)),P1(R(X))));}
static const DefinitionRecipe recipes[]={
#define D(name,arity,body) {"definition.fourcolor.parts." name ".v1",name,arity,0,body,NULL}
 D("degreeRangeEmpty",1,empty),D("degreeRangeContains",2,contains),D("degreeRangeSubset",2,subset),D("degreeRangeDisjoint",2,disjoint),D("degreeRangeMeet",2,meet),D("degreeRangeSame",2,same),D("degreeRangeAt",2,range_at),D("degreeRotateIndex",2,rot_index),
 D("partSubsetRow",2,sub_row),D("partSubsetAll",2,sub_all),D("partMeetRow",2,meet_row),D("partMeetAll",2,meet_all),D("partSplitRow",2,split_row),D("partSplitAll",2,split_all),D("partRotateRow",2,rot_row),D("partRotateAll",2,rot_all),D("partFitRow",2,fit_row),D("partFitAll",2,fit_all),D("partShiftRow",2,shift_row),D("partShiftAll",2,shift_all),D("partCheck",1,check),D("partFit",2,fit),D("partShiftFit",2,shift_fit),D("partInstance",2,instance),D("partConclusion",1,conclusion),D("partSample",1,sample)
};
Symbol four_color_parts_require(DefinitionState*s,unsigned i){definitions_require(i<PT_OPS,"part operation index");return definition_require(s,&recipes[i]);}
const char*four_color_parts_name(unsigned i){definitions_require(i<PT_OPS,"part operation index");return recipes[i].name;}
bool four_color_parts_fold(unsigned i,unsigned*row,unsigned*mode){switch(i){case PT_SUB_ALL:case PT_MEET_ALL:case PT_SPLIT_ALL:case PT_ROT_ALL:case PT_FIT_ALL:case PT_SHIFT_ALL:*row=i-1;*mode=0;return true;default:return false;}}

/* Interpret every observation using the padded interval at that index. */
static Symbol observation_fit(DefinitionState *s){
 Operations o=operations(s);Symbol len=require_list_length(s),range=G(PT_AT),has=G(PT_CONTAINS),
  at=four_color_structure_require(s,SC_AT);
 return E(AI(IN(B,L(U(len,R(Y)))),A(has,A(range,L(R(X)),B),A(at,L(R(Y)),B))));
}
GET(require_part_observation_fit,"partObservationFit",2,observation_fit)
Symbol four_color_part_observation_fit_body(DefinitionState *s){
 Operations o=operations(s);Symbol fit=G(PT_FIT),all=require_part_observation_fit(s),len=require_list_length(s);
 const DefinitionExpr *raw=A(fit,R(X),R(Y)),*padded=A(all,R(X),R(Y)),*same=EQ(U(len,R(X)),U(len,R(Y)));
 return E(AND(IMP(raw,padded),IMP(same,IMP(padded,raw))));
}
Symbol four_color_part_observation_prefix_body(DefinitionState *s){
 Operations o=operations(s);Symbol all=require_part_observation_fit(s),cat=require_list_concat(s),len=require_list_length(s);
 const DefinitionExpr *front=P0(R(Y)),*full=A(cat,front,P1(R(Y)));
 const DefinitionExpr *short_fit=A(all,R(X),front),*long_fit=A(all,R(X),full);
 const DefinitionExpr *lengths=SUBSET(U(len,R(X)),U(len,front));
 return E(AND(IMP(long_fit,short_fit),IMP(AND(short_fit,lengths),long_fit)));
}
