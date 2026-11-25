#include "internal.h"
#include "presentation.h"
#include "contracts.h"
#define G(i) four_color_presentation_require(s,i)
static Symbol field(DefinitionState*s,Symbol v,unsigned i){Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");while(i--)v=definition_unary(s,p1,v);return definition_unary(s,p0,v);}
static Symbol number(DefinitionState*s,unsigned n){Symbol v=definition_symbol(s,"bool.False"),su=require_natural_successor(s);while(n--)v=definition_unary(s,su,v);return v;}
#define COMMON Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),len=require_list_length(s),nat=require_to_nat(s);Symbol nums[4];for(unsigned i=0;i<4;++i)nums[i]=number(s,i);(void)o;(void)at;(void)lt;(void)add;(void)sub;(void)len;(void)nat;(void)nums
#define N(i) R(nums[i])
#define LEN(x) U(len,x)
#define NAT(x) U(nat,x)
#define AT(a,b) A(at,a,b)
#define DATA(v) Symbol hub=field(s,v,0),part=field(s,v,1),nodes=field(s,v,2),caps=field(s,v,3),matches=field(s,v,4);(void)hub;(void)part;(void)nodes;(void)caps;(void)matches
static Symbol node_row(DefinitionState*s){COMMON;DATA(Y);
 Symbol node=E(AT(R(nodes),R(X))),box=field(s,node,0),kind=field(s,node,1),pivot=field(s,node,2),lo=field(s,node,3),hi=field(s,node,4),subset=G(LB_SUB),decode=G(DR_BOX),split=G(PT_CHECK);
 Symbol cap=E(AT(R(caps),NAT(R(pivot)))),match=E(AT(R(matches),NAT(R(pivot)))),mh=field(s,match,1),mb=field(s,match,2);
 Symbol terminal=E(AND(A(lt,NAT(R(pivot)),LEN(R(caps))),AND(EQ(NAT(P0(P0(R(cap)))),NAT(R(hub))),A(subset,R(box),U(decode,P0(P1(R(cap))))))));
 Symbol matched=E(AND(A(lt,NAT(R(pivot)),LEN(R(matches))),AND(EQ(R(mh),NAT(R(hub))),A(subset,R(box),R(mb)))));
 Symbol low=E(AT(R(nodes),NAT(R(lo)))),high=E(AT(R(nodes),NAT(R(hi)))),lb=field(s,low,0),hb=field(s,high,0);
 Symbol cert=E(PAIR(N(3),PAIR(R(box),PAIR(R(lb),PAIR(R(hb),PAIR(P0(R(pivot)),PAIR(P1(R(pivot)),ZERO)))))));
 Symbol children=E(AND(A(lt,NAT(R(lo)),R(X)),AND(A(lt,NAT(R(hi)),R(X)),U(split,R(cert)))));
 const DefinitionExpr*n=NAT(R(hub)),*twice=A(add,n,n),*five=A(add,n,A(add,twice,twice));
 return E(AND(EQ(LEN(R(box)),five),ITE(EQ(NAT(R(kind)),ZERO),R(terminal),ITE(EQ(NAT(R(kind)),N(1)),R(children),AND(EQ(NAT(R(kind)),N(2)),R(matched))))));
}
static Symbol check(DefinitionState*s){COMMON;DATA(X);Symbol valid=G(DR_VALID),decode=G(DR_BOX),same=G(LB_BOX_EQ),all=G(PP_NODE_ALL);
 Symbol root=E(AT(R(nodes),A(sub,LEN(R(nodes)),N(1)))),box=field(s,root,0);
 return E(AND(A(lt,N(1),NAT(R(hub))),AND(U(valid,R(part)),AND(EQ(LEN(R(part)),NAT(R(hub))),AND(A(lt,ZERO,LEN(R(nodes))),AND(A(same,R(box),U(decode,R(part))),A(all,LEN(R(nodes)),R(X))))))));
}
static Symbol hub_row(DefinitionState*s){COMMON;Symbol conclusion=G(HA_CONCLUSION);return E(U(conclusion,AT(R(Y),R(X))));}
static Symbol safe_hub_row(DefinitionState*s){COMMON;Symbol safe=G(HA_SAFE_ALL);const DefinitionExpr*bounds=P1(P1(AT(R(Y),R(X))));return E(A(safe,LEN(bounds),bounds));}
static Symbol fold(DefinitionState*s,unsigned row){Operations o=operations(s);Symbol rec=require_natural_recursion(s),r=G(row);return E(A(rec,PAIR(ONE,R(X)),AND(P1(B),A(r,P0(B),L(R(Y))))));}
#define FOLD(fn,row) static Symbol fn(DefinitionState*s){return fold(s,row);}
FOLD(node_all,PP_NODE_ROW) FOLD(hub_all,PP_HUB_ROW) FOLD(safe_hub_all,PP_SAFE_HUB_ROW)
static Symbol premise(DefinitionState*s){COMMON;DATA(X);Symbol check=G(PP_CHECK),ha=G(PP_HUB_ALL),ma=G(GB_MATCH_ALL);return E(AND(U(check,R(X)),AND(A(ha,LEN(R(caps)),R(caps)),A(ma,LEN(R(matches)),R(matches)))));}
static Symbol instance(DefinitionState*s){COMMON;DATA(X);Symbol minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),fit=require_discharge_map_fit(s),charge=require_map_discharge_charge(s),le=require_integer_le(s);
 const DefinitionExpr*map=P0(R(Y)),*anchor=P1(R(Y));
 return E(IMP(AND(U(minimal,map),AND(IN(anchor,U(darts,map)),AND(EQ(U(card,A(orbit,map,anchor)),NAT(R(hub))),A(fit,R(part),R(Y))))),A(le,A(charge,map,anchor),ZERO)));
}
static Symbol conclusion(DefinitionState*s){COMMON;DATA(X);Symbol hs=G(PP_SAFE_HUB_ALL),ms=G(GB_SAFE_ALL),inst=G(PP_INSTANCE);
 return E(IMP(AND(A(hs,LEN(R(caps)),R(caps)),A(ms,LEN(R(matches)),R(matches))),AI(ONE,A(inst,L(R(X)),B))));
}
static const DefinitionRecipe recipes[]={
#define D(name,arity,body) {"definition.fourcolor.presentation." name ".v1",name,arity,0,body,NULL}
 D("presentationNodeRow",2,node_row),D("presentationNodeAll",2,node_all),D("presentationCheck",1,check),D("presentationHubcapRow",2,hub_row),D("presentationHubcapAll",2,hub_all),D("presentationSafeHubcapRow",2,safe_hub_row),D("presentationSafeHubcapAll",2,safe_hub_all),D("presentationPremise",1,premise),D("presentationInstance",2,instance),D("presentationConclusion",1,conclusion)
};
Symbol four_color_presentation_require(DefinitionState*s,unsigned i){if(i<HA_OPS)return four_color_hubcap_assembly_require(s,i);definitions_require(i<PP_OPS,"presentation operation");return definition_require(s,&recipes[i-HA_OPS]);}
const char*four_color_presentation_name(unsigned i){if(i<HA_OPS)return four_color_hubcap_assembly_name(i);definitions_require(i<PP_OPS,"presentation operation");return recipes[i-HA_OPS].name;}
bool four_color_presentation_fold(unsigned i,unsigned*row,unsigned*mode){if(i<HA_OPS)return four_color_hubcap_assembly_fold(i,row,mode);if(i==PP_NODE_ALL||i==PP_HUB_ALL||i==PP_SAFE_HUB_ALL){*row=i-1;*mode=0;return true;}return false;}
