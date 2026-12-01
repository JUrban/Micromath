#include "internal.h"
#include "structure.h"
#include "part-split.h"
#define G(i) four_color_part_split_require(s,i)
static Symbol field(DefinitionState*s,Symbol v,unsigned i){Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");while(i--)v=definition_unary(s,p1,v);return definition_unary(s,p0,v);}
static Symbol number(DefinitionState*s,unsigned n){Symbol v=definition_symbol(s,"bool.False"),su=require_natural_successor(s);while(n--)v=definition_unary(s,su,v);return v;}
#define COMMON Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),len=require_list_length(s),nat=require_to_nat(s),cons=require_list_cons(s);Symbol nums[10];for(unsigned i=0;i<10;++i)nums[i]=number(s,i);(void)o;(void)at;(void)lt;(void)add;(void)sub;(void)len;(void)nat;(void)cons;(void)nums
#define N(i) R(nums[i])
#define NAT(v) U(nat,v)
#define AT(a,b) A(at,a,b)
#define LEN(v) U(len,v)
#define LT(a,b) A(lt,a,b)
#define LE(a,b) NOT(LT(b,a))
/* X=sector,Y=location. Used only after constructor checks. */
static Symbol tag(DefinitionState*s){COMMON;return E(ITE(AND(EQ(NAT(P0(R(X))),ZERO),LE(N(2),NAT(R(Y)))),A(sub,NAT(P0(AT(P1(R(X)),ZERO))),N(5)),NAT(P0(R(X)))));}
/* X=sector,Y=(location,cut). */
static Symbol good_sector(DefinitionState*s){COMMON;Symbol valid=G(DR_SECTOR_VALID),tg=G(TS_TAG);
 const DefinitionExpr *loc=NAT(P0(R(Y))),*k=NAT(P1(R(Y))),*t=NAT(P0(R(X))),*sp=AT(P1(R(X)),ZERO);
 Symbol fans=E(A(tg,R(X),loc));
 Symbol exact=E(AND(LE(N(6),NAT(P0(sp))),AND(LE(NAT(P0(sp)),N(8)),EQ(NAT(P1(sp)),A(add,NAT(P0(sp)),N(1))))));
 Symbol available=E(ITE(EQ(loc,ZERO),EQ(t,ZERO),ITE(EQ(loc,N(1)),ONE,AND(OR(NOT(EQ(t,ZERO)),R(exact)),LT(loc,A(add,R(fans),N(2)))))));
 Symbol range=E(AT(P1(R(X)),loc));
 return E(AND(U(valid,R(X)),AND(LT(loc,N(5)),AND(R(available),AND(LE(N(5),k),AND(LT(k,N(9)),AND(LE(NAT(P0(R(range))),k),OR(EQ(NAT(P1(R(range))),ZERO),LT(A(add,k,N(1)),NAT(P1(R(range))))))))))));
}
static Symbol good(DefinitionState*s){COMMON;Symbol valid=G(DR_VALID),ok=G(TS_GOOD_SECTOR),j=field(s,Y,0),loc=field(s,Y,1),cut=field(s,Y,2),high=field(s,Y,3);
 return E(AND(U(valid,R(X)),AND(LT(NAT(R(j)),LEN(R(X))),AND(LT(NAT(R(high)),N(2)),A(ok,AT(R(X),NAT(R(j))),PAIR(R(loc),R(cut)))))));
}
/* X=sector,Y=(location,cut,high). */
static Symbol sector_split(DefinitionState*s){COMMON;Symbol loc=field(s,Y,0),cut=field(s,Y,1),high=field(s,Y,2),tg=G(TS_TAG),meet=G(PT_MEET);
 Symbol range=E(ITE(EQ(NAT(R(high)),ZERO),PAIR(N(5),A(add,NAT(R(cut)),N(1))),PAIR(A(add,NAT(R(cut)),N(1)),ZERO)));
 Symbol vals[5];for(unsigned i=0;i<5;++i)vals[i]=E(ITE(EQ(NAT(R(loc)),N(i)),A(meet,AT(P1(R(X)),N(i)),R(range)),AT(P1(R(X)),N(i))));
 Symbol fields=definition_symbol(s,"bool.False");for(unsigned i=5;i-->0;)fields=E(A(cons,R(vals[i]),R(fields)));
 return E(PAIR(A(tg,R(X),R(loc)),R(fields)));
}
/* Reverse row order plus prepend yields the original part order. */
static Symbol row(DefinitionState*s){COMMON;Symbol split=G(TS_SECTOR_SPLIT);
 const DefinitionExpr *part=P0(R(Y)),*spec=P1(R(Y)),*j=A(sub,A(sub,LEN(part),N(1)),R(X)),*v=AT(part,j);
 return E(ITE(EQ(j,NAT(P0(spec))),A(split,v,P1(spec)),v));
}
static Symbol all(DefinitionState*s){Operations o=operations(s);Symbol rec=require_natural_recursion(s),row=G(TS_ROW),cons=require_list_cons(s);return E(A(rec,PAIR(ZERO,R(X)),A(cons,A(row,P0(B),L(R(Y))),P1(B))));}
static Symbol split(DefinitionState*s){COMMON;Symbol norm=require_to_discharge_part(s),ok=G(TS_GOOD),scan=G(TS_ALL);Symbol part=E(U(norm,R(X)));return E(ITE(A(ok,R(part),R(Y)),A(scan,LEN(R(part)),PAIR(R(part),R(Y))),R(part)));}
static Symbol opposite(DefinitionState *s){
 Operations o=operations(s);
 Symbol nat=require_to_nat(s),i=field(s,X,0),loc=field(s,X,1),cut=field(s,X,2),high=field(s,X,3),one=number(s,1);
 const DefinitionExpr *branch=ITE(EQ(U(nat,R(high)),ZERO),R(one),ZERO);
 return E(PAIR(R(i),PAIR(R(loc),PAIR(R(cut),PAIR(branch,ZERO)))));
}
GET(require_typed_split_opposite,"typedSplitOpposite",1,opposite)
/* Ground definition tests: input=(part,spec,expected,goodFlag). */
static Symbol test(DefinitionState*s){COMMON;Symbol part=field(s,X,0),spec=field(s,X,1),want=field(s,X,2),flag=field(s,X,3),ok=G(TS_GOOD),sp=G(TS_SPLIT),same=G(DR_SAME),valid=G(DR_VALID);
 return E(AND(EQ(A(ok,R(part),R(spec)),NOT(EQ(NAT(R(flag)),ZERO))),AND(U(valid,R(want)),A(same,A(sp,R(part),R(spec)),R(want)))));
}
static const DefinitionRecipe recipes[]={
#define D(name,arity,body) {"definition.fourcolor.part-split." name ".v1",name,arity,0,body,NULL}
 D("typedSplitTag",2,tag),D("typedSplitGoodSector",2,good_sector),D("typedSplitGood",2,good),D("typedSplitSector",2,sector_split),D("typedSplitRow",2,row),D("typedSplitAll",2,all),D("typedSplit",2,split),D("typedSplitTest",1,test)
};
Symbol four_color_part_split_require(DefinitionState*s,unsigned i){if(i<DR_OPS)return four_color_discharge_require(s,i);definitions_require(i<TS_OPS,"typed split operation");return definition_require(s,&recipes[i-DR_OPS]);}
const char*four_color_part_split_name(unsigned i){if(i<DR_OPS)return four_color_discharge_name(i);definitions_require(i<TS_OPS,"typed split operation");return recipes[i-DR_OPS].name;}
bool four_color_part_split_fold(unsigned i,unsigned*row,unsigned*mode){if(i<DR_OPS)return four_color_discharge_fold(i,row,mode);if(i==TS_ALL){*row=TS_ROW;*mode=4;return true;}return false;}
