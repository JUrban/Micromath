#include "internal.h"
#include "reflection.h"
#include "exclusion.h"
#define G(i) four_color_reflection_require(s,i)
static Symbol field(DefinitionState*s,Symbol base,unsigned i){
 Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
 while(i--)base=definition_unary(s,p1,base);
 return definition_unary(s,p0,base);
}
#define AT(a,b) A(at,a,b)
#define LEN(a) U(len,a)
#define LT(a,b) A(lt,a,b)
static Symbol dart_row(DefinitionState*s){
 Operations o=operations(s);Symbol at=G(SC_AT),lt=G(SC_LT),len=require_list_length(s);
 Symbol p=E(P0(R(Y))),q=E(P1(R(Y)));
 Symbol e=field(s,p,SC_EDGE),n=field(s,p,SC_NODE),f=field(s,p,SC_FACE);
 Symbol ne=field(s,q,SC_EDGE),nn=field(s,q,SC_NODE),nf=field(s,q,SC_FACE);
 const DefinitionExpr *i=R(X),*d=LEN(R(e)),*ei=AT(R(e),i),*ni=AT(R(n),i),*fi=AT(R(f),i);
 Symbol bounds=E(AND(LT(ei,d),AND(LT(ni,d),AND(LT(fi,d),AND(LT(AT(R(nn),i),d),LT(AT(R(nf),i),d))))));
 Symbol inverse=E(AND(EQ(AT(R(e),ei),i),AND(EQ(AT(R(nf),fi),i),EQ(AT(R(nn),AT(R(e),ni)),ei))));
 return E(AND(R(bounds),AND(EQ(AT(R(ne),i),ei),R(inverse))));
}
static Symbol ring_row(DefinitionState*s){
 Operations o=operations(s);Symbol at=G(SC_AT),lt=G(SC_LT),sub=G(SC_SUB),len=require_list_length(s),succ=require_natural_successor(s);
 Symbol p=E(P0(R(Y))),q=E(P1(R(Y))),e=field(s,p,SC_EDGE),r=field(s,p,SC_RING),nr=field(s,q,SC_RING);
 const DefinitionExpr *j=A(sub,LEN(R(r)),U(succ,R(X))),*v=AT(R(r),j);
 return E(AND(LT(v,LEN(R(e))),EQ(AT(R(nr),R(X)),AT(R(e),v))));
}
static Symbol fold(DefinitionState*s,unsigned row){
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),r=G(row);
 return E(A(rec,PAIR(ONE,R(X)),AND(P1(B),A(r,P0(B),L(R(Y))))));
}
static Symbol darts(DefinitionState*s){return fold(s,RF_DART_ROW);}
static Symbol ring(DefinitionState*s){return fold(s,RF_RING_ROW);}
static Symbol check(DefinitionState*s){
 Operations o=operations(s);Symbol len=require_list_length(s),ds=G(RF_DART_ALL),rs=G(RF_RING_ALL);
 Symbol p=E(P0(R(X))),q=E(P1(R(X))),e=field(s,p,SC_EDGE),r=field(s,p,SC_RING),nr=field(s,q,SC_RING);
 Symbol n=field(s,p,SC_NODE),f=field(s,p,SC_FACE),ne=field(s,q,SC_EDGE),nn=field(s,q,SC_NODE),nf=field(s,q,SC_FACE);
 Symbol shape=E(AND(EQ(LEN(R(n)),LEN(R(e))),AND(EQ(LEN(R(f)),LEN(R(e))),AND(EQ(LEN(R(ne)),LEN(R(e))),AND(EQ(LEN(R(nn)),LEN(R(e))),AND(EQ(LEN(R(nf)),LEN(R(e))),EQ(LEN(R(nr)),LEN(R(r)))))))));
 return E(AND(R(shape),AND(A(ds,LEN(R(e)),R(X)),A(rs,LEN(R(r)),R(X)))));
}
static Symbol conclusion(DefinitionState*s){
 Operations o=operations(s);Symbol ex=require_configuration_excluded(s);
 return E(IMP(U(ex,P0(R(X))),U(ex,P1(R(X)))));
}
static const DefinitionRecipe recipes[]={
#define D(name,arity,body) {"definition.fourcolor.reflection." name ".v1",name,arity,0,body,NULL}
 D("reflectionDartRow",2,dart_row),D("reflectionDartAll",2,darts),
 D("reflectionRingRow",2,ring_row),D("reflectionRingAll",2,ring),
 D("reflectionCheck",1,check),D("reflectionExclusion",1,conclusion)
};
Symbol four_color_reflection_require(DefinitionState*s,unsigned i){
 if(i<SC_OPS)return four_color_structure_require(s,i);
 definitions_require(i<RF_OPS,"reflection operation");return definition_require(s,&recipes[i-SC_OPS]);
}
const char*four_color_reflection_name(unsigned i){
 if(i<SC_OPS)return four_color_structure_name(i);
 definitions_require(i<RF_OPS,"reflection name");return recipes[i-SC_OPS].name;
}
bool four_color_reflection_fold(unsigned i,unsigned*row,unsigned*mode){
 if(i<SC_OPS){bool count;if(!four_color_structure_fold(i,row,&count))return false;*mode=count;return true;}
 if(i!=RF_DART_ALL&&i!=RF_RING_ALL)return false;
 *row=i-1;*mode=0;return true;
}
