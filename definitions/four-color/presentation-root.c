#include "internal.h"
#include "structure.h"
#include "presentation-root.h"
#define G(i) four_color_presentation_root_require(s,i)
static Symbol field(DefinitionState*s,Symbol v,unsigned i){
 Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
 while(i--)v=definition_unary(s,p1,v);
 return definition_unary(s,p0,v);
}
static Symbol five(DefinitionState*s){
 Symbol n=definition_symbol(s,"bool.False"),succ=require_natural_successor(s);
 for(unsigned i=0;i<5;++i)n=definition_unary(s,succ,n);
 return n;
}
/* Compare typed sectors using their established normalized-field interface. */
static Symbol row(DefinitionState*s){
 Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),
 cons=require_list_cons(s),same=G(DR_SECTOR_SAME),n=five(s);
 const DefinitionExpr*r=PAIR(R(n),ZERO);
 Symbol standard=E(PAIR(ZERO,A(cons,r,A(cons,r,A(cons,r,A(cons,r,A(cons,r,ZERO)))))));
 return E(A(same,A(at,R(Y),R(X)),R(standard)));
}
static Symbol all(DefinitionState*s){
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),r=G(PR_ROW);
 return E(A(rec,PAIR(ONE,R(X)),AND(P1(B),A(r,P0(B),L(R(Y))))));
}
static Symbol check(DefinitionState*s){
 Operations o=operations(s);Symbol n=five(s),hub=field(s,X,0),part=field(s,X,1),base=field(s,X,5),
 nat=require_to_nat(s),len=require_list_length(s),lt=four_color_structure_require(s,SC_LT),
 scan=G(PR_ALL),same=G(LB_BOX_EQ),decode=G(DR_BOX),valid=G(DR_VALID);
 return E(AND(U(valid,R(part)),AND(NOT(A(lt,U(nat,R(hub)),R(n))),AND(EQ(U(len,R(part)),U(nat,R(hub))),
 AND(A(scan,U(len,R(part)),R(part)),A(same,R(base),U(decode,R(part))))))));
}
static Symbol premise(DefinitionState*s){
 Operations o=operations(s);Symbol check=G(PR_CHECK),claim=G(PS_CONCLUSION);
 return E(AND(U(check,R(X)),U(claim,R(X))));
}
/* X=degree. Maps and anchors are quantified together, as in PS_VALID. */
static Symbol excluded(DefinitionState*s){
 Operations o=operations(s);Symbol valid=G(PS_VALID);
 return E(AI(ONE,NOT(A(valid,L(R(X)),B))));
}
static Symbol conclusion(DefinitionState*s){
 Operations o=operations(s);Symbol hub=field(s,X,0),caps=field(s,X,3),matches=field(s,X,4),
 len=require_list_length(s),hs=G(PP_SAFE_HUB_ALL),ms=G(GB_SAFE_ALL),excluded=G(PR_EXCLUDED_ARITY);
 return E(IMP(AND(A(hs,U(len,R(caps)),R(caps)),A(ms,U(len,R(matches)),R(matches))),U(excluded,R(hub))));
}
static const DefinitionRecipe recipes[]={
#define D(name,arity,body) {"definition.fourcolor.presentation-root." name ".v1",name,arity,0,body,NULL}
 D("presentationInitialRow",2,row),D("presentationInitialAll",2,all),
 D("presentationRootCheck",1,check),D("presentationRootPremise",1,premise),
 D("excludedPositiveChargeArity",1,excluded),D("presentationRootConclusion",1,conclusion)
};
Symbol four_color_presentation_root_require(DefinitionState*s,unsigned i){
 if(i<PS_OPS)return four_color_presentation_scope_require(s,i);
 definitions_require(i<PR_OPS,"presentation root operation");return definition_require(s,&recipes[i-PS_OPS]);
}
const char*four_color_presentation_root_name(unsigned i){
 if(i<PS_OPS)return four_color_presentation_scope_name(i);
 return i<PR_OPS?recipes[i-PS_OPS].name:NULL;
}
bool four_color_presentation_root_fold(unsigned i,unsigned*row,unsigned*mode){
 if(i<PS_OPS)return four_color_presentation_scope_fold(i,row,mode);
 if(i!=PR_ALL)return false;
 *row=PR_ROW;*mode=0;return true;
}
