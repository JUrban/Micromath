#include "internal.h"
#include "structure.h"
#include "discharge.h"
#include "discharge-score.h"
#include "part-map.h"
#define G(i) four_color_discharge_require(s,i)
static Symbol number(DefinitionState*s,unsigned n){Symbol v=definition_symbol(s,"bool.False"),su=require_natural_successor(s);while(n--)v=definition_unary(s,su,v);return v;}
#define AT(a,b) A(at,a,b)
#define LEN(a) U(len,a)
#define NAT(a) U(nat,a)
#define LT(a,b) A(lt,a,b)
#define LE(a,b) NOT(LT(b,a))
#define ADD(a,b) A(add,a,b)
#define SUB(a,b) A(sub,a,b)
#define N(i) R(nums[i])
#define FREE PAIR(N(5),ZERO)
#define EXACT(i) PAIR(N(i),N((i)+1))
#define CONS(a,b) A(cons,a,b)
#define CAT(a,b) A(cat,a,b)
#define L1(a) CONS(a,ZERO)
#define L2(a,b) CONS(a,L1(b))
#define L3(a,b,c) CONS(a,L2(b,c))
#define L5(a,b,c,d,e) CONS(a,CONS(b,L3(c,d,e)))
#define SEC(t,a,b,c,d,e) PAIR(t,L5(a,b,c,d,e))
#define S0(a,b) SEC(ZERO,a,b,FREE,FREE,FREE)
#define S1(h,f) SEC(N(1),EXACT(6),h,f,FREE,FREE)
#define S2(h,f,g) SEC(N(2),EXACT(7),h,f,g,FREE)
#define S3(h,f,g,j) SEC(N(3),EXACT(8),h,f,g,j)
#define TAG(a) NAT(P0(a))
#define FLD(a,i) AT(P1(a),N(i))
#define SAME(a,b) A(same,a,b)
#define COMMON Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),len=require_list_length(s),nat=require_to_nat(s),cons=require_list_cons(s),cat=require_list_concat(s),same=G(PT_SAME);Symbol nums[10];for(unsigned ni=0;ni<10;++ni)nums[ni]=number(s,ni);(void)o;(void)at;(void)lt;(void)add;(void)sub;(void)len;(void)nat;(void)cons;(void)cat;(void)same;(void)nums
static Symbol range_valid(DefinitionState*s){COMMON;const DefinitionExpr*a=NAT(P0(R(X))),*b=NAT(P1(R(X)));return E(AND(LE(N(5),a),AND(LE(a,N(9)),OR(EQ(b,ZERO),AND(LT(a,b),LE(b,N(9)))))));}
static Symbol fields_row(DefinitionState*s){COMMON;Symbol valid=G(DR_RANGE_VALID);const DefinitionExpr*r=AT(P1(R(Y)),R(X));return E(AND(U(valid,r),OR(LT(R(X),ADD(TAG(R(Y)),N(2))),SAME(r,FREE))));}
static Symbol sector_valid(DefinitionState*s){COMMON;Symbol scan=G(DR_FIELDS_ALL);return E(AND(LT(TAG(R(X)),N(4)),AND(EQ(LEN(P1(R(X))),N(5)),AND(A(scan,N(5),R(X)),OR(EQ(TAG(R(X)),ZERO),SAME(FLD(R(X),0),PAIR(ADD(N(5),TAG(R(X))),ADD(N(6),TAG(R(X))))))))));}
static Symbol valid_row(DefinitionState*s){COMMON;Symbol valid=G(DR_SECTOR_VALID);return E(U(valid,AT(R(Y),R(X))));}
static Symbol valid(DefinitionState*s){COMMON;Symbol scan=G(DR_VALID_ALL);return E(A(scan,LEN(R(X)),R(X)));}
static Symbol field_eq_row(DefinitionState*s){COMMON;return E(SAME(AT(P0(R(Y)),R(X)),AT(P1(R(Y)),R(X))));}
static Symbol sector_same(DefinitionState*s){COMMON;Symbol scan=G(DR_FIELD_EQ_ALL);return E(AND(EQ(TAG(R(X)),TAG(R(Y))),A(scan,N(5),PAIR(P1(R(X)),P1(R(Y))))));}
static Symbol eq_row(DefinitionState*s){COMMON;Symbol eq=G(DR_SECTOR_SAME);return E(A(eq,AT(P0(R(Y)),R(X)),AT(P1(R(Y)),R(X))));}
static Symbol part_same(DefinitionState*s){COMMON;Symbol scan=G(DR_EQ_ALL);return E(AND(EQ(LEN(R(X)),LEN(R(Y))),A(scan,LEN(R(X)),PAIR(R(X),R(Y)))));}
static Symbol rule_eq_row(DefinitionState*s){COMMON;Symbol eq=G(DR_SAME);return E(A(eq,AT(P0(R(Y)),R(X)),AT(P1(R(Y)),R(X))));}
static Symbol rules_same(DefinitionState*s){COMMON;Symbol scan=G(DR_RULE_EQ_ALL);return E(AND(EQ(LEN(R(X)),LEN(R(Y))),A(scan,LEN(R(X)),PAIR(R(X),R(Y)))));}
static Symbol sector_at(DefinitionState*s){COMMON;return E(ITE(LT(NAT(R(Y)),LEN(R(X))),AT(R(X),R(Y)),S0(FREE,FREE)));}
static Symbol mirror_row(DefinitionState*s){COMMON;const DefinitionExpr*n=LEN(R(Y)),*j=SUB(SUB(n,N(1)),R(X)),*v=AT(R(Y),j),*t=TAG(v),*next=ITE(LT(ADD(j,N(1)),n),ADD(j,N(1)),ZERO),*h=FLD(AT(R(Y),next),1);
 const DefinitionExpr *a=ITE(LE(N(1),t),AT(P1(v),ADD(t,N(1))),FREE),*b=ITE(LE(N(2),t),AT(P1(v),t),FREE),*c=ITE(LE(N(3),t),AT(P1(v),SUB(t,N(1))),FREE);
 return E(L1(SEC(t,FLD(v,0),h,a,b,c)));}
static Symbol mirror(DefinitionState*s){COMMON;Symbol scan=G(DR_MIRROR_ALL);return E(A(scan,LEN(R(X)),R(X)));}
/* Five right rotations; each step is identity on the empty part. */
static Symbol reflect_row(DefinitionState*s){COMMON;Symbol rotate=G(PT_ROT_INDEX);const DefinitionExpr*n=LEN(R(Y)),*k=SUB(n,N(1));Symbol j=E(R(X));for(unsigned i=0;i<5;++i)j=E(A(rotate,R(j),PAIR(n,k)));return E(L1(AT(R(Y),R(j))));}
static Symbol reflect(DefinitionState*s){COMMON;Symbol scan=G(DR_REFLECT_ALL);return E(A(scan,LEN(R(X)),R(X)));}
/* Pdisjoint=0, Pstraddle=1, Psubset=2, meet is minimum. */
#define MIN(a,b) ITE(LT(a,b),a,b)
static Symbol range_cmp(DefinitionState*s,const DefinitionExpr*a,const DefinitionExpr*b){Operations o=operations(s);Symbol dis=G(PT_DISJOINT),sub=G(PT_SUBSET),one=number(s,1),two=number(s,2);return E(ITE(A(dis,a,b),ZERO,ITE(A(sub,a,b),R(two),R(one))));}
static Symbol cmp_sector(DefinitionState*s){COMMON;Symbol sp=range_cmp(s,FLD(R(X),0),FLD(R(Y),0)),hat=range_cmp(s,FLD(R(X),1),FLD(R(Y),1));
 Symbol c=E(MIN(R(sp),R(hat)));for(unsigned j=1;j<=3;++j){Symbol f=range_cmp(s,FLD(R(X),j+1),FLD(R(Y),j+1));c=E(ITE(AND(EQ(TAG(R(X)),TAG(R(Y))),LE(N(j),TAG(R(Y)))),MIN(R(c),R(f)),R(c)));}
 return E(ITE(AND(NOT(EQ(TAG(R(X)),ZERO)),AND(NOT(EQ(TAG(R(Y)),ZERO)),NOT(EQ(TAG(R(X)),TAG(R(Y)))))),ZERO,ITE(AND(EQ(TAG(R(X)),ZERO),NOT(EQ(TAG(R(Y)),ZERO))),MIN(R(c),N(1)),R(c))));}
static Symbol cmp_row(DefinitionState*s){COMMON;Symbol cmp=G(DR_CMP_SECTOR);return E(ITE(LT(R(X),LEN(P0(R(Y)))),A(cmp,AT(P0(R(Y)),R(X)),AT(P1(R(Y)),R(X))),N(1)));}
static Symbol sub_row(DefinitionState*s){COMMON;Symbol cmp=G(DR_CMP_ROW);return E(EQ(A(cmp,R(X),R(Y)),N(2)));}
static Symbol dis_row(DefinitionState*s){COMMON;Symbol cmp=G(DR_CMP_ROW);return E(EQ(A(cmp,R(X),R(Y)),ZERO));}
static Symbol cmp(DefinitionState*s){COMMON;Symbol dis=G(DR_DIS_COUNT),subsets=G(DR_SUB_ALL);const DefinitionExpr*data=PAIR(R(X),R(Y)),*n=LEN(R(Y));return E(ITE(NOT(EQ(A(dis,n,data),ZERO)),ZERO,ITE(A(subsets,n,data),N(2),N(1))));}
/* Constructor-aware converse, corresponding to conv_part12/3/4/5 in part.v. */
#define INPUT Symbol get=G(DR_SECTOR_AT);Symbol v[8];for(unsigned j=0;j<8;++j)v[j]=E(A(get,R(X),N(j)))
#define V(i) R(v[i])
#define T(i) TAG(V(i))
#define F(i,j) FLD(V(i),j)
static Symbol c4_ok(DefinitionState*s){COMMON;INPUT;return E(AND(LE(N(2),LEN(R(X))),AND(EQ(T(0),ZERO),OR(AND(EQ(T(1),ZERO),OR(SAME(F(1,1),FREE),OR(SAME(F(1,0),EXACT(5)),OR(SAME(F(1,0),EXACT(6)),SAME(F(1,0),EXACT(7)))))),OR(EQ(T(1),N(1)),EQ(T(1),N(2)))))));}
static Symbol c4_h(DefinitionState*s){COMMON;INPUT;Symbol ok=G(DR_C4_OK);return E(ITE(U(ok,R(X)),ITE(EQ(T(1),ZERO),ITE(SAME(F(1,0),EXACT(5)),F(1,1),FREE),ITE(EQ(T(1),N(1)),F(1,2),F(1,3))),FREE));}
static Symbol c4(DefinitionState*s){COMMON;INPUT;Symbol ok=G(DR_C4_OK);
 const DefinitionExpr*plain=ITE(SAME(F(1,1),FREE),S0(F(1,0),F(0,0)),ITE(SAME(F(1,0),EXACT(5)),S0(EXACT(5),F(0,0)),ITE(SAME(F(1,0),EXACT(6)),S1(F(0,0),F(1,1)),S2(F(0,0),F(1,1),FREE))));
 const DefinitionExpr*head=ITE(EQ(T(1),ZERO),plain,ITE(EQ(T(1),N(1)),S1(F(0,0),F(1,1)),S2(F(0,0),F(1,1),F(1,2))));
 return E(ITE(U(ok,R(X)),CONS(head,R(Y)),ZERO));}
/* c5 returns (hubRange, suffix), Y=h45. */
static Symbol c5(DefinitionState*s){COMMON;INPUT;return E(ITE(LE(N(3),LEN(R(X))),ITE(EQ(T(2),ZERO),PAIR(F(2,0),L1(S0(F(2,1),R(Y)))),ITE(EQ(T(2),N(2)),PAIR(EXACT(7),L3(S0(F(2,1),R(Y)),S0(F(2,2),FREE),S0(F(2,3),FREE))),PAIR(FREE,ZERO))),PAIR(FREE,ZERO)));}
static Symbol c12_ok(DefinitionState*s){COMMON;INPUT;return E(AND(LE(N(5),LEN(R(X))),AND(EQ(T(4),ZERO),OR(AND(EQ(T(3),ZERO),OR(SAME(F(4,1),FREE),OR(SAME(F(3,0),EXACT(5)),OR(SAME(F(3,0),EXACT(6)),SAME(F(3,0),EXACT(7)))))),OR(EQ(T(3),N(1)),EQ(T(3),N(2)))))));}
static Symbol c12_h(DefinitionState*s){COMMON;INPUT;Symbol ok=G(DR_C12_OK);return E(ITE(U(ok,R(X)),F(4,0),FREE));}
static Symbol c12(DefinitionState*s){COMMON;INPUT;Symbol ok=G(DR_C12_OK);
 const DefinitionExpr*plain=ITE(SAME(F(4,1),FREE),S0(F(3,0),FREE),ITE(SAME(F(3,0),EXACT(5)),S0(EXACT(5),F(4,1)),ITE(SAME(F(3,0),EXACT(6)),S1(FREE,F(4,1)),S2(FREE,FREE,F(4,1)))));
 const DefinitionExpr*second=ITE(EQ(T(3),ZERO),plain,ITE(EQ(T(3),N(1)),S1(F(3,2),F(4,1)),S2(F(3,2),F(3,3),F(4,1))));
 return E(ITE(U(ok,R(X)),CONS(S0(F(3,1),FREE),CONS(second,R(Y))),ZERO));}
/* c3 Y=(h23, suffix). Failed constructors discard the suffix, as reference. */
static Symbol c3(DefinitionState*s){COMMON;INPUT;const DefinitionExpr*h=P0(R(Y)),*tail=P1(R(Y)),*n=LEN(R(X));
 const DefinitionExpr *q7=ITE(AND(SAME(F(5,0),FREE),SAME(F(6,0),FREE)),S0(EXACT(7),h),S2(h,F(5,0),F(6,0)));
 return E(ITE(LE(n,N(5)),CONS(S0(EXACT(5),h),tail),ITE(AND(EQ(n,N(6)),EQ(T(5),ZERO)),CONS(S0(EXACT(6),h),tail),ITE(AND(EQ(n,N(7)),AND(EQ(T(5),ZERO),EQ(T(6),ZERO))),CONS(q7,tail),ITE(AND(EQ(n,N(8)),AND(EQ(T(5),ZERO),AND(EQ(T(6),ZERO),EQ(T(7),ZERO)))),CONS(S3(h,F(5,0),F(6,0),F(7,0)),tail),ZERO)))));}
static Symbol converse(DefinitionState*s){COMMON;Symbol h4=G(DR_C4_H),s5=G(DR_C5),s4=G(DR_C4),h12=G(DR_C12_H),s3=G(DR_C3),s12=G(DR_C12);
 Symbol five=E(A(s5,R(X),U(h4,R(X)))),four=E(A(s4,R(X),P1(R(five)))),three=E(A(s3,R(X),PAIR(U(h12,R(X)),R(four)))),twelve=E(A(s12,R(X),R(three)));
 return E(PAIR(P0(R(five)),R(twelve)));}
static Symbol sym_row(DefinitionState*s){COMMON;Symbol mi=G(DR_MIRROR),rot=G(DR_REFLECT),cmp=G(DR_CMP);const DefinitionExpr*p=AT(R(Y),R(X)),*q=U(rot,U(mi,p));return E(ITE(EQ(A(cmp,p,q),N(2)),L1(p),L2(q,p)));}
static Symbol sym(DefinitionState*s){COMMON;Symbol scan=G(DR_SYM_ALL);return E(A(scan,LEN(R(X)),R(X)));}
static Symbol source_row(DefinitionState*s){COMMON;const DefinitionExpr*p=AT(P0(R(Y)),R(X));return E(ITE(EQ(LEN(p),NAT(P1(R(Y)))),L1(p),ZERO));}
static Symbol source(DefinitionState*s){COMMON;Symbol scan=G(DR_SOURCE_ALL);return E(A(scan,LEN(R(X)),PAIR(R(X),R(Y))));}
static Symbol target_row(DefinitionState*s){COMMON;Symbol conv=G(DR_CONVERSE),has=G(PT_CONTAINS);const DefinitionExpr*c=U(conv,AT(P0(R(Y)),R(X)));return E(ITE(A(has,P0(c),P1(R(Y))),L1(P1(c)),ZERO));}
static Symbol target(DefinitionState*s){COMMON;Symbol scan=G(DR_TARGET_ALL);return E(A(scan,LEN(R(X)),PAIR(R(X),R(Y))));}
static Symbol forced_row(DefinitionState*s){COMMON;Symbol cmp=G(DR_CMP);return E(EQ(A(cmp,P0(R(Y)),AT(P1(R(Y)),R(X))),N(2)));}
static Symbol remain_row(DefinitionState*s){COMMON;Symbol cmp=G(DR_CMP);const DefinitionExpr*p=AT(P1(R(Y)),SUB(SUB(LEN(P1(R(Y))),N(1)),R(X)));return E(ITE(EQ(A(cmp,P0(R(Y)),p),N(1)),L1(p),ZERO));}
static Symbol classify(DefinitionState*s){COMMON;Symbol count=G(DR_FORCED_COUNT),scan=G(DR_REMAIN_ALL);const DefinitionExpr*n=LEN(R(Y)),*data=PAIR(R(X),R(Y));return E(PAIR(A(count,n,data),A(scan,n,data)));}
static Symbol rule_valid_row(DefinitionState*s){COMMON;Symbol valid=G(DR_VALID);return E(U(valid,AT(R(Y),R(X))));}
static Symbol box_sector_cells(DefinitionState*s,const DefinitionExpr *v){
 COMMON;const DefinitionExpr*t=TAG(v),*any=PAIR(ZERO,ZERO);
 return E(L5(FLD(v,0),FLD(v,1),ITE(LE(N(1),t),FLD(v,2),any),ITE(LE(N(2),t),FLD(v,3),any),ITE(LE(N(3),t),FLD(v,4),any)));
}
static Symbol box_sector(DefinitionState *s){return box_sector_cells(s,R(X));}
GET(require_discharge_box_sector,"dischargeBoxSector",1,box_sector)
static Symbol plain_sector(DefinitionState *s){COMMON;return E(S0(R(X),R(Y)));}
GET(require_discharge_plain_sector,"dischargePlainSector",2,plain_sector)
static Symbol box_row(DefinitionState*s){Symbol at=four_color_structure_require(s,SC_AT);return box_sector_cells(s,AT(R(Y),R(X)));}
static Symbol box(DefinitionState*s){COMMON;Symbol scan=G(DR_BOX_ALL);return E(A(scan,LEN(R(X)),R(X)));}
/* Finite folds: conjunction / number of true rows / concatenated row lists. */
static Symbol fold(DefinitionState*s,unsigned row,unsigned mode){COMMON;Symbol rec=require_natural_recursion(s),r=G(row),succ=require_natural_successor(s);const DefinitionExpr*v=A(r,P0(B),L(R(Y))),*acc=P1(B),*next=mode==3?CAT(acc,v):mode==1?ITE(v,U(succ,acc),acc):AND(acc,v);return E(A(rec,PAIR(mode?ZERO:ONE,R(X)),next));}
#define FOLD(fn,row,mode) static Symbol fn(DefinitionState*s){return fold(s,row,mode);}
FOLD(fields_all,DR_FIELDS_ROW,0) FOLD(valid_all,DR_VALID_ROW,0) FOLD(field_eq_all,DR_FIELD_EQ_ROW,0) FOLD(eq_all,DR_EQ_ROW,0) FOLD(rule_eq_all,DR_RULE_EQ_ROW,0)
FOLD(mirror_all,DR_MIRROR_ROW,3) FOLD(reflect_all,DR_REFLECT_ROW,3) FOLD(sub_all,DR_SUB_ROW,0) FOLD(dis_count,DR_DIS_ROW,1)
FOLD(rule_valid_all,DR_RULE_VALID_ROW,0) FOLD(box_all,DR_BOX_ROW,3)
FOLD(sym_all,DR_SYM_ROW,3) FOLD(source_all,DR_SOURCE_ROW,3) FOLD(target_all,DR_TARGET_ROW,3) FOLD(forced_count,DR_FORCED_ROW,1) FOLD(remain_all,DR_REMAIN_ROW,3)
static Symbol field(DefinitionState*s,Symbol v,unsigned i){Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");while(i--)v=definition_unary(s,p1,v);return definition_unary(s,p0,v);}
/* Unary input=(kind,P,rules,expected,hub). The catalog modes are anchored in
 * the defined reference base multiset, not an arbitrary supplied list. */
static Symbol check(DefinitionState*s){COMMON;Symbol kind=field(s,X,0),p=field(s,X,1),rules=field(s,X,2),want=field(s,X,3),hub=field(s,X,4),valid=G(DR_VALID),eq=G(DR_SAME),rsame=G(DR_RULE_SAME),mi=G(DR_MIRROR),cv=G(DR_CONVERSE),sy=G(DR_SYM),so=G(DR_SOURCE),ta=G(DR_TARGET),cl=G(DR_CLASSIFY),rv=G(DR_RULE_VALID_ALL),box=G(DR_BOX),feq=G(DR_FIELD_EQ_ALL),cmp=G(DR_CMP),base=require_discharge_base_rules(s);
 Symbol full=E(U(sy,R(base))),con=E(U(cv,R(p))),classified=E(A(cl,R(p),R(rules)));
 Symbol a=E(AND(U(valid,R(p)),AND(U(valid,R(want)),A(eq,U(mi,R(p)),R(want)))));
 Symbol b=E(AND(U(valid,R(p)),AND(U(valid,P1(R(want))),AND(SAME(P0(R(con)),P0(R(want))),A(eq,P1(R(con)),P1(R(want)))))));
 Symbol c=E(AND(A(rv,LEN(R(want)),R(want)),A(rsame,R(full),R(want))));
 Symbol d=E(AND(A(rv,LEN(R(want)),R(want)),A(rsame,A(so,R(full),R(hub)),R(want))));
 Symbol e=E(AND(A(rv,LEN(R(want)),R(want)),A(rsame,A(ta,R(full),R(hub)),R(want))));
 Symbol f=E(AND(U(valid,R(p)),AND(A(rv,LEN(R(rules)),R(rules)),AND(A(rv,LEN(P1(R(want))),P1(R(want))),AND(EQ(NAT(P0(R(classified))),NAT(P0(R(want)))),A(rsame,P1(R(classified)),P1(R(want))))))));
 Symbol g=E(AND(A(rv,LEN(R(rules)),R(rules)),AND(A(rv,LEN(R(want)),R(want)),AND(A(rsame,R(base),R(rules)),A(rsame,R(base),R(want))))));
 Symbol h=E(AND(U(valid,R(p)),AND(EQ(LEN(U(box,R(p))),LEN(R(want))),A(feq,LEN(R(want)),PAIR(U(box,R(p)),R(want))))));
 Symbol j=E(AND(U(valid,R(p)),AND(U(valid,R(rules)),EQ(A(cmp,R(p),R(rules)),NAT(R(want))))));
 return E(ITE(EQ(NAT(R(kind)),ZERO),R(a),ITE(EQ(NAT(R(kind)),N(1)),R(b),ITE(EQ(NAT(R(kind)),N(2)),R(c),ITE(EQ(NAT(R(kind)),N(3)),R(d),ITE(EQ(NAT(R(kind)),N(4)),R(e),ITE(EQ(NAT(R(kind)),N(5)),R(f),ITE(EQ(NAT(R(kind)),N(6)),R(g),ITE(EQ(NAT(R(kind)),N(7)),R(h),AND(EQ(NAT(R(kind)),N(8)),R(j)))))))))));
}
static const DefinitionRecipe recipes[]={
#define D(name,arity,body) {"definition.fourcolor.discharge." name ".v1",name,arity,0,body,NULL}
 D("dischargeRangeValid",1,range_valid),D("dischargeFieldsRow",2,fields_row),D("dischargeFieldsAll",2,fields_all),D("dischargeSectorValid",1,sector_valid),D("dischargeValidRow",2,valid_row),D("dischargeValidAll",2,valid_all),D("dischargePartValid",1,valid),D("dischargeFieldEqRow",2,field_eq_row),D("dischargeFieldEqAll",2,field_eq_all),D("dischargeSectorSame",2,sector_same),D("dischargeEqRow",2,eq_row),D("dischargeEqAll",2,eq_all),D("dischargePartSame",2,part_same),D("dischargeRuleEqRow",2,rule_eq_row),D("dischargeRuleEqAll",2,rule_eq_all),D("dischargeRulesSame",2,rules_same),D("dischargeSectorAt",2,sector_at),D("dischargeMirrorRow",2,mirror_row),D("dischargeMirrorAll",2,mirror_all),D("dischargeMirror",1,mirror),D("dischargeReflectRow",2,reflect_row),D("dischargeReflectAll",2,reflect_all),D("dischargeReflect",1,reflect),D("dischargeCmpSector",2,cmp_sector),D("dischargeCmpRow",2,cmp_row),D("dischargeSubsetRow",2,sub_row),D("dischargeSubsetAll",2,sub_all),D("dischargeDisjointRow",2,dis_row),D("dischargeDisjointCount",2,dis_count),D("dischargeCompare",2,cmp),
 D("dischargeConv4Ok",1,c4_ok),D("dischargeConv4Hat",1,c4_h),D("dischargeConv4",2,c4),D("dischargeConv5",2,c5),D("dischargeConv12Ok",1,c12_ok),D("dischargeConv12Hat",1,c12_h),D("dischargeConv12",2,c12),D("dischargeConv3",2,c3),D("dischargeConverse",1,converse),D("dischargeSymRow",2,sym_row),D("dischargeSymAll",2,sym_all),D("dischargeSymmetrize",1,sym),D("dischargeSourceRow",2,source_row),D("dischargeSourceAll",2,source_all),D("dischargeSources",2,source),D("dischargeTargetRow",2,target_row),D("dischargeTargetAll",2,target_all),D("dischargeTargets",2,target),D("dischargeForcedRow",2,forced_row),D("dischargeForcedCount",2,forced_count),D("dischargeRemainRow",2,remain_row),D("dischargeRemainAll",2,remain_all),D("dischargeClassify",2,classify),D("dischargeRuleValidRow",2,rule_valid_row),D("dischargeRuleValidAll",2,rule_valid_all),D("dischargeBoxRow",2,box_row),D("dischargeBoxAll",2,box_all),D("dischargeBox",1,box),D("dischargeCheck",1,check)
};
Symbol four_color_discharge_require(DefinitionState*s,unsigned i){if(i<PT_OPS)return four_color_parts_require(s,i);definitions_require(i<DR_OPS,"discharge operation index");return definition_require(s,&recipes[i-PT_OPS]);}
const char*four_color_discharge_name(unsigned i){if(i<PT_OPS)return four_color_parts_name(i);definitions_require(i<DR_OPS,"discharge operation index");return recipes[i-PT_OPS].name;}
bool four_color_discharge_fold(unsigned i,unsigned*row,unsigned*mode){if(i<PT_OPS)return four_color_parts_fold(i,row,mode);switch(i){case DR_FIELDS_ALL:case DR_VALID_ALL:case DR_FIELD_EQ_ALL:case DR_EQ_ALL:case DR_RULE_EQ_ALL:case DR_SUB_ALL:case DR_RULE_VALID_ALL:*mode=0;break;case DR_DIS_COUNT:case DR_FORCED_COUNT:*mode=1;break;case DR_MIRROR_ALL:case DR_REFLECT_ALL:case DR_SYM_ALL:case DR_SOURCE_ALL:case DR_TARGET_ALL:case DR_REMAIN_ALL:case DR_BOX_ALL:*mode=3;break;default:return false;}*row=i-1;return true;}
