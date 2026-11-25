#include "internal.h"
#include "guarded-bound.h"
#include "embedding.h"
#include "contracts.h"
#include "part-map.h"
#include "exclusion.h"
#define G(i) four_color_guarded_bound_require(s,i)
static Symbol number(DefinitionState*s,unsigned n){Symbol v=definition_symbol(s,"bool.False"),su=require_natural_successor(s);while(n--)v=definition_unary(s,su,v);return v;}
static Symbol field(DefinitionState*s,Symbol v,unsigned i){Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");while(i--)v=definition_unary(s,p1,v);return definition_unary(s,p0,v);}
#define AT(a,b) A(at,a,b)
#define LEN(a) U(len,a)
#define NAT(a) U(nat,a)
#define LT(a,b) A(lt,a,b)
#define ADD(a,b) A(add,a,b)
#define SUB(a,b) A(sub,a,b)
#define FIVE(a) ADD(a,ADD(ADD(a,a),ADD(a,a)))
#define N(i) R(nums[i])
#define COMMON Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),len=require_list_length(s),nat=require_to_nat(s);Symbol nums[5];for(unsigned ni=0;ni<5;++ni)nums[ni]=number(s,ni);(void)o;(void)at;(void)lt;(void)add;(void)sub;(void)len;(void)nat;(void)nums
#define DATA(v) Symbol local=E(P0(R(v))),matches=E(P1(R(v))),hub=field(s,local,0),part=field(s,local,1),sites=field(s,local,2),nodes=field(s,local,5);(void)local;(void)matches;(void)hub;(void)part;(void)sites;(void)nodes
static Symbol match_row(DefinitionState*s){COMMON;Symbol check=G(GB_QM_BASE+QM_CHECK);return E(U(check,AT(R(Y),R(X))));}
static Symbol node_row(DefinitionState*s){COMMON;DATA(Y);
 Symbol node=E(AT(R(nodes),R(X))),box=field(s,node,0),excluded=field(s,node,1),kind=field(s,node,2),pivot=field(s,node,3),m=E(AT(R(matches),NAT(R(pivot)))),mh=field(s,m,1),mb=field(s,m,2);
 Symbol old=G(LB_NODE_ROW),valid=G(LB_E_VALID_ALL),subset=G(LB_SUB);
 Symbol matched=E(AND(LT(NAT(R(pivot)),LEN(R(matches))),AND(EQ(NAT(R(hub)),R(mh)),AND(EQ(LEN(R(box)),FIVE(NAT(R(hub)))),AND(A(valid,LEN(R(excluded)),PAIR(R(node),R(local))),A(subset,R(box),R(mb)))))));
 Symbol yi=field(s,node,4),ni=field(s,node,5),yn=E(AT(R(nodes),R(yi))),nn=E(AT(R(nodes),R(ni))),yb=field(s,yn,0),nb=field(s,nn,0),ye=field(s,yn,1),ne=field(s,nn,1),eeq=G(LB_EX_EQ),split=G(PT_CHECK);
 /* U2 kind-3 certificate: (kind,P,Q,R,index,cut), False terminated. */
 Symbol cert=E(PAIR(N(3),PAIR(R(box),PAIR(R(yb),PAIR(R(nb),PAIR(P0(R(pivot)),PAIR(P1(R(pivot)),ZERO)))))));
 Symbol children=E(AND(LT(NAT(R(yi)),R(X)),AND(LT(NAT(R(ni)),R(X)),AND(A(eeq,R(ye),R(excluded)),A(eeq,R(ne),R(excluded))))));
 Symbol ranges=E(AND(EQ(LEN(R(box)),FIVE(NAT(R(hub)))),AND(A(valid,LEN(R(excluded)),PAIR(R(node),R(local))),AND(R(children),U(split,R(cert))))));
 return E(ITE(EQ(NAT(R(kind)),N(3)),R(matched),ITE(EQ(NAT(R(kind)),N(4)),R(ranges),A(old,R(X),R(local)))));
}
static Symbol check(DefinitionState*s){COMMON;DATA(X);
 Symbol valid=G(DR_VALID),sv=G(LB_SITE_VALID_ALL),ns=G(GB_NODE_ALL),ms=G(GB_MATCH_ALL),decode=G(DR_BOX),same=G(LB_BOX_EQ);
 Symbol root=E(AT(R(nodes),SUB(LEN(R(nodes)),N(1)))),rp=field(s,root,0),re=field(s,root,1);
 Symbol header=E(AND(NOT(LT(NAT(R(hub)),N(2))),AND(U(valid,R(part)),AND(EQ(LEN(R(part)),NAT(R(hub))),AND(OR(EQ(LEN(R(sites)),N(1)),EQ(LEN(R(sites)),N(2))),A(sv,LEN(R(sites)),R(local)))))));
 Symbol root_ok=E(AND(LT(ZERO,LEN(R(nodes))),AND(A(same,R(rp),U(decode,R(part))),EQ(LEN(R(re)),ZERO))));
 return E(AND(R(header),AND(R(root_ok),AND(A(ns,LEN(R(nodes)),R(X)),A(ms,LEN(R(matches)),R(matches))))));
}
/* X=match index,Y=(degree vector,matchList). */
static Symbol avoid_row(DefinitionState*s){COMMON;Symbol fit=G(PT_FIT),m=E(AT(P1(R(Y)),R(X))),box=field(s,m,2);return E(NOT(A(fit,R(box),P0(R(Y)))));}
static Symbol vector_instance(DefinitionState*s){COMMON;DATA(X);Symbol avoid=G(GB_AVOID_ALL),inst=G(LB_INSTANCE);return E(IMP(A(avoid,LEN(R(matches)),PAIR(R(Y),R(matches))),A(inst,R(local),R(Y))));}
static Symbol vector_conclusion(DefinitionState*s){Operations o=operations(s);Symbol inst=G(GB_VECTOR_INSTANCE);return E(AI(ONE,A(inst,L(R(X)),B)));}
static Symbol intermediate(DefinitionState*s){Operations o=operations(s);Symbol check=G(GB_CHECK),vector=G(GB_VECTOR_CONCLUSION);return E(AND(U(check,R(X)),U(vector,R(X))));}
/* Actual source data, not a catalog id. Pair-quantified (ambient map,h). */
static Symbol excluded(DefinitionState*s){return four_color_configuration_excluded_body(s);}
static Symbol safe_row(DefinitionState*s){COMMON;Symbol match=E(AT(R(Y),R(X))),quiz=field(s,match,0),data=field(s,quiz,0),safe=G(GB_EXCLUDED);return E(U(safe,R(data)));}
/* X=C,Y=(ambient map,anchor). All configuration exclusions are outside this
 * quantifier, so they can later be supplied once from a shared catalog. */
static Symbol map_instance(DefinitionState*s){COMMON;DATA(X);
 Symbol minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),obs=require_map_degree_observations(s),inst=G(LB_INSTANCE);
 const DefinitionExpr*map=P0(R(Y)),*anchor=P1(R(Y)),*n=NAT(R(hub));
 Symbol guard=E(AND(U(minimal,map),AND(IN(anchor,U(darts,map)),EQ(U(card,A(orbit,map,anchor)),n))));
 return E(IMP(R(guard),A(inst,R(local),A(obs,map,PAIR(anchor,n)))));
}
static Symbol map_conclusion(DefinitionState*s){COMMON;DATA(X);Symbol safe=G(GB_SAFE_ALL),inst=G(GB_MAP_INSTANCE);return E(IMP(A(safe,LEN(R(matches)),R(matches)),AI(ONE,A(inst,L(R(X)),B))));}
static Symbol sample(DefinitionState*s){Operations o=operations(s);Symbol inst=G(GB_VECTOR_INSTANCE);return E(A(inst,P0(R(X)),P1(R(X))));}
static Symbol fold(DefinitionState*s,unsigned row){Operations o=operations(s);Symbol rec=require_natural_recursion(s),r=G(row);return E(A(rec,PAIR(ONE,R(X)),AND(P1(B),A(r,P0(B),L(R(Y))))));}
#define FOLD(fn,row) static Symbol fn(DefinitionState*s){return fold(s,row);}
FOLD(match_all,GB_MATCH_ROW) FOLD(node_all,GB_NODE_ROW) FOLD(avoid_all,GB_AVOID_ROW) FOLD(safe_all,GB_SAFE_ROW)
static const DefinitionRecipe recipes[]={
#define D(name,arity,body) {"definition.fourcolor.guardedbound." name ".v1",name,arity,0,body,NULL}
 D("guardedMatchRow",2,match_row),D("guardedMatchAll",2,match_all),D("guardedNodeRow",2,node_row),D("guardedNodeAll",2,node_all),D("guardedBoundCheck",1,check),D("guardedAvoidRow",2,avoid_row),D("guardedAvoidAll",2,avoid_all),D("guardedVectorInstance",2,vector_instance),D("guardedVectorConclusion",1,vector_conclusion),D("guardedBoundIntermediate",1,intermediate),D("configurationExcluded",1,excluded),D("guardedSafeRow",2,safe_row),D("guardedSafeAll",2,safe_all),D("guardedMapInstance",2,map_instance),D("guardedMapConclusion",1,map_conclusion),D("guardedVectorSample",1,sample)
};
Symbol four_color_guarded_bound_require(DefinitionState*s,unsigned i){if(i<LB_OPS)return four_color_local_bound_require(s,i);if(i<GB_MATCH_ROW)return four_color_quiz_match_require(s,i-GB_QM_BASE);definitions_require(i<GB_OPS,"guarded-bound operation index");if(i==GB_EXCLUDED)return require_configuration_excluded(s);return definition_require(s,&recipes[i-GB_MATCH_ROW]);}
const char*four_color_guarded_bound_name(unsigned i){if(i<LB_OPS)return four_color_local_bound_name(i);if(i<GB_MATCH_ROW)return four_color_quiz_match_name(i-GB_QM_BASE);definitions_require(i<GB_OPS,"guarded-bound operation index");return recipes[i-GB_MATCH_ROW].name;}
bool four_color_guarded_bound_fold(unsigned i,unsigned*row,unsigned*mode){if(i<LB_OPS)return four_color_local_bound_fold(i,row,mode);if(i<GB_MATCH_ROW){if(!four_color_quiz_match_fold(i-GB_QM_BASE,row,mode))return false;*row+=GB_QM_BASE;return true;}switch(i){case GB_MATCH_ALL:case GB_NODE_ALL:case GB_AVOID_ALL:case GB_SAFE_ALL:*row=i-1;*mode=0;return true;default:return false;}}
