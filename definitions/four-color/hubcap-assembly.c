#include "internal.h"
#include "hubcap-assembly.h"
#include "contracts.h"
#define G(i) four_color_hubcap_assembly_require(s,i)
static Symbol field(DefinitionState*s,Symbol v,unsigned i){Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");while(i--)v=definition_unary(s,p1,v);return definition_unary(s,p0,v);}
#define COMMON Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),len=require_list_length(s),nat=require_to_nat(s);(void)o;(void)at;(void)len;(void)nat
#define DATA(v) Symbol h=E(P0(R(v))),part=E(P0(P1(R(v)))),bounds=E(P1(P1(R(v))));(void)h;(void)part;(void)bounds
#define LEN(x) U(len,x)
#define NAT(x) U(nat,x)
static Symbol align_row(DefinitionState*s){COMMON;DATA(Y);
 Symbol row=E(A(at,P1(R(h)),R(X))),c=E(A(at,R(bounds),R(X))),local=E(P0(R(c))),hub=field(s,local,0),p=field(s,local,1),sites=field(s,local,2),pos=field(s,local,3),neg=field(s,local,4),same=G(DR_SAME),ids=G(LB_EX_EQ);
 return E(AND(EQ(NAT(R(hub)),NAT(P0(R(h)))),AND(A(same,R(p),R(part)),AND(A(ids,R(sites),P0(R(row))),AND(EQ(NAT(R(pos)),NAT(P0(P1(P1(R(row)))))),EQ(NAT(R(neg)),NAT(P1(P1(P1(R(row)))))))))));
}
static Symbol align(DefinitionState*s){COMMON;DATA(X);Symbol scan=G(HA_ALIGN_ALL),valid=G(DR_VALID);
 return E(AND(U(valid,R(part)),AND(EQ(LEN(R(part)),NAT(P0(R(h)))),AND(EQ(LEN(R(bounds)),LEN(P1(R(h)))),A(scan,LEN(R(bounds)),R(X))))));
}
static Symbol local_row(DefinitionState*s){COMMON;Symbol map=G(GB_MAP_CONCLUSION);return E(U(map,A(at,R(Y),R(X))));}
static Symbol safe_row(DefinitionState*s){COMMON;Symbol all=G(GB_SAFE_ALL);const DefinitionExpr *matches=P1(A(at,R(Y),R(X)));return E(A(all,LEN(matches),matches));}
static Symbol fold(DefinitionState*s,unsigned row){Operations o=operations(s);Symbol rec=require_natural_recursion(s),r=G(row);return E(A(rec,PAIR(ONE,R(X)),AND(P1(B),A(r,P0(B),L(R(Y))))));}
#define FOLD(fn,row) static Symbol fn(DefinitionState*s){return fold(s,row);}
FOLD(align_all,HA_ALIGN_ROW) FOLD(local_all,HA_LOCAL_ROW) FOLD(safe_all,HA_SAFE_ROW)
/* The abstract score conclusion does not retain which sites each entry
 * addresses. The native consumer already checks these rows in HC_CHECK. */
static Symbol premise(DefinitionState*s){COMMON;DATA(X);
 Symbol aligned=G(HA_ALIGN),hc=G(HA_HC_BASE+HC_CONCLUSION),all=G(HA_LOCAL_ALL),entries=G(HA_HC_BASE+HC_ENTRY_ALL);
 const DefinitionExpr *shape=A(entries,LEN(P1(R(h))),R(h));
 return E(AND(U(aligned,R(X)),AND(shape,AND(U(hc,R(h)),A(all,LEN(R(bounds)),R(bounds))))));
}
/* Shared guard includes the root part, which local count conclusions retain
 * inside their own implication. Arity ties the list sum to the actual face. */
static Symbol instance(DefinitionState*s,bool final){COMMON;DATA(X);
 Symbol minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),fit=require_discharge_map_fit(s);
 const DefinitionExpr *map=P0(R(Y)),*anchor=P1(R(Y)),*n=NAT(P0(R(h)));
 Symbol guard=E(AND(U(minimal,map),AND(IN(anchor,U(darts,map)),AND(EQ(U(card,A(orbit,map,anchor)),n),A(fit,R(part),R(Y))))));
 Symbol value;
 if(final){Symbol charge=require_map_discharge_charge(s),le=require_integer_le(s);value=E(A(le,A(charge,map,anchor),ZERO));}
 else{Symbol scores=require_map_discharge_scores(s),prem=G(HA_HC_BASE+HC_PREMISES);value=E(A(prem,R(h),A(scores,map,PAIR(anchor,n))));}
 return E(IMP(R(guard),R(value)));
}
static Symbol score_instance(DefinitionState*s){return instance(s,false);}
static Symbol final_instance(DefinitionState*s){return instance(s,true);}
static Symbol conclusion(DefinitionState*s,bool final){COMMON;DATA(X);Symbol safe=G(HA_SAFE_ALL),inst=G(final?HA_FINAL_INSTANCE:HA_SCORE_INSTANCE);return E(IMP(A(safe,LEN(R(bounds)),R(bounds)),AI(ONE,A(inst,L(R(X)),B))));}
static Symbol score_conclusion(DefinitionState*s){return conclusion(s,false);}
static Symbol final_conclusion(DefinitionState*s){return conclusion(s,true);}
static Symbol score_stage(DefinitionState*s){COMMON;DATA(X);Symbol hc=G(HA_HC_BASE+HC_CONCLUSION),sc=G(HA_SCORE_CONCLUSION);return E(AND(U(hc,R(h)),U(sc,R(X))));}
static const DefinitionRecipe recipes[]={
#define D(name,arity,body) {"definition.fourcolor.hubcapassembly." name ".v1",name,arity,0,body,NULL}
 D("hubcapAlignRow",2,align_row),D("hubcapAlignAll",2,align_all),D("hubcapAlignment",1,align),D("hubcapLocalRow",2,local_row),D("hubcapLocalAll",2,local_all),D("hubcapSafeRow",2,safe_row),D("hubcapSafeAll",2,safe_all),{"definition.fourcolor.hubcapassembly.hubcapAssemblyPremise.v2","hubcapAssemblyPremise",1,0,premise,NULL},D("hubcapScoreInstance",2,score_instance),D("hubcapScoreConclusion",1,score_conclusion),D("hubcapScoreStage",1,score_stage),D("hubcapFinalInstance",2,final_instance),D("hubcapMapConclusion",1,final_conclusion)
};
Symbol four_color_hubcap_assembly_require(DefinitionState*s,unsigned i){if(i<GB_OPS)return four_color_guarded_bound_require(s,i);if(i<HA_ALIGN_ROW)return four_color_hubcap_require(s,i-HA_HC_BASE);definitions_require(i<HA_OPS,"hubcap assembly operation");return definition_require(s,&recipes[i-HA_ALIGN_ROW]);}
const char*four_color_hubcap_assembly_name(unsigned i){if(i<GB_OPS)return four_color_guarded_bound_name(i);if(i<HA_ALIGN_ROW)return four_color_hubcap_name(i-HA_HC_BASE);definitions_require(i<HA_OPS,"hubcap assembly operation");return recipes[i-HA_ALIGN_ROW].name;}
bool four_color_hubcap_assembly_fold(unsigned i,unsigned*row,unsigned*mode){if(i<GB_OPS)return four_color_guarded_bound_fold(i,row,mode);if(i<HA_ALIGN_ROW){if(!four_color_hubcap_fold(i-HA_HC_BASE,row,mode))return false;*row+=HA_HC_BASE;return true;}if(i==HA_ALIGN_ALL||i==HA_LOCAL_ALL||i==HA_SAFE_ALL){*row=i-1;*mode=0;return true;}return false;}

Symbol four_color_hubcap_score_map_body(DefinitionState *s){
 Operations o=operations(s);Symbol stage=G(HA_SCORE_STAGE),conclusion=G(HA_CONCLUSION);
 return E(IMP(U(stage,R(X)),U(conclusion,R(X))));
}

Symbol four_color_hubcap_count_score_body(DefinitionState *s){
 Operations o=operations(s);Symbol premise=G(HA_PREMISE),stage=G(HA_SCORE_STAGE);
 return E(IMP(U(premise,R(X)),U(stage,R(X))));
}
