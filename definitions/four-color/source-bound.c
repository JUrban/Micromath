#include "internal.h"
#include "source-bound.h"
#include "structure.h"
#include "embedding.h"
#include "contracts.h"
#include "part-map.h"
#define G(i) four_color_source_bound_require(s,i)
static Symbol field(DefinitionState*s,Symbol v,unsigned i){Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");while(i--)v=definition_unary(s,p1,v);return definition_unary(s,p0,v);}
static Symbol number(DefinitionState*s,unsigned n){Symbol v=definition_symbol(s,"bool.False"),su=require_natural_successor(s);while(n--)v=definition_unary(s,su,v);return v;}
#define AT(a,b) A(at,a,b)
#define LEN(a) U(len,a)
#define NAT(a) U(nat,a)
#define LT(a,b) A(lt,a,b)
#define LE(a,b) NOT(LT(b,a))
#define ADD(a,b) A(add,a,b)
#define SUB(a,b) A(sub,a,b)
#define FIVE(a) ADD(a,ADD(ADD(a,a),ADD(a,a)))
#define N(i) R(nums[i])
#define COMMON Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),len=require_list_length(s),nat=require_to_nat(s),cons=require_list_cons(s),cat=require_list_concat(s);Symbol nums[5];for(unsigned i=0;i<5;++i)nums[i]=number(s,i);(void)o;(void)at;(void)lt;(void)add;(void)sub;(void)len;(void)nat;(void)cons;(void)cat;(void)nums
#define DATA(v) Symbol local=E(P0(R(v))),matches=E(P1(R(v))),hub=field(s,local,0),part=field(s,local,1),bound=field(s,local,3),nodes=field(s,local,5);(void)local;(void)matches;(void)hub;(void)part;(void)bound;(void)nodes
#define NODE(v) Symbol box=field(s,v,0),excluded=field(s,v,1),kind=field(s,v,2),pivot=field(s,v,3),yes=field(s,v,4),no=field(s,v,5);(void)box;(void)excluded;(void)kind;(void)pivot;(void)yes;(void)no
static Symbol table(DefinitionState*s){COMMON;DATA(X);Symbol base=require_discharge_base_rules(s),sym=G(DR_SYM),select=G(DR_SOURCE),tbl=G(LB_TABLE);return E(A(tbl,A(select,U(sym,R(base)),R(hub)),PAIR(R(hub),N(2))));}
/* X=row, Y=(node,C). */
#define STATE Symbol node=E(P0(R(Y))),data=E(P1(R(Y)));NODE(node);Symbol tbl=G(SB_TABLE)
static Symbol e_valid_row(DefinitionState*s){COMMON;STATE;return E(LT(NAT(AT(R(excluded),R(X))),LEN(U(tbl,R(data)))));}
static Symbol bad_row(DefinitionState*s){COMMON;STATE;Symbol subset=G(LB_SUB);return E(A(subset,R(box),AT(U(tbl,R(data)),AT(R(excluded),R(X)))));}
static Symbol poss_row(DefinitionState*s){COMMON;STATE;Symbol has=G(LB_ID_COUNT),dis=G(LB_DIS);return E(AND(EQ(A(has,LEN(R(excluded)),PAIR(R(excluded),R(X))),ZERO),NOT(A(dis,R(box),AT(U(tbl,R(data)),R(X))))));}
static Symbol node_row(DefinitionState*s){COMMON;DATA(Y);Symbol node=E(AT(R(nodes),R(X)));NODE(node);
 Symbol tbl=G(SB_TABLE),valid=G(SB_E_VALID_ALL),upper=G(SB_POSS_COUNT),empty=G(LB_EMPTY_COUNT),bad=G(SB_BAD_COUNT),beq=G(LB_BOX_EQ),eeq=G(LB_EX_EQ),meet=G(LB_MEET),subset=G(LB_SUB),split=G(PT_CHECK);
 const DefinitionExpr*data=PAIR(R(node),R(Y)),*t=U(tbl,R(Y));
 Symbol arithmetic=E(LE(A(upper,LEN(t),data),NAT(R(bound))));
 Symbol impossible=E(OR(NOT(EQ(A(empty,LEN(R(box)),R(box)),ZERO)),NOT(EQ(A(bad,LEN(R(excluded)),data),ZERO))));
 Symbol left=E(AT(R(nodes),R(yes))),right=E(AT(R(nodes),R(no))),lp=field(s,left,0),le=field(s,left,1),rp=field(s,right,0),re=field(s,right,1);
 Symbol children=E(AND(LT(NAT(R(yes)),R(X)),LT(NAT(R(no)),R(X))));
 Symbol rule_split=E(AND(R(children),AND(LT(NAT(R(pivot)),LEN(t)),AND(A(beq,R(lp),A(meet,R(box),AT(t,R(pivot)))),AND(A(eeq,R(le),R(excluded)),AND(A(beq,R(rp),R(box)),A(eeq,R(re),A(cat,R(excluded),A(cons,NAT(R(pivot)),ZERO)))))))));
 Symbol m=E(AT(R(matches),NAT(R(pivot)))),mh=field(s,m,1),mb=field(s,m,2);
 Symbol matched=E(AND(LT(NAT(R(pivot)),LEN(R(matches))),AND(EQ(NAT(R(hub)),R(mh)),A(subset,R(box),R(mb)))));
 Symbol cert=E(PAIR(N(3),PAIR(R(box),PAIR(R(lp),PAIR(R(rp),PAIR(P0(R(pivot)),PAIR(P1(R(pivot)),ZERO)))))));
 Symbol ranges=E(AND(R(children),AND(A(eeq,R(le),R(excluded)),AND(A(eeq,R(re),R(excluded)),U(split,R(cert))))));
 Symbol body=E(ITE(EQ(NAT(R(kind)),ZERO),R(arithmetic),ITE(EQ(NAT(R(kind)),N(1)),R(impossible),ITE(EQ(NAT(R(kind)),N(2)),R(rule_split),ITE(EQ(NAT(R(kind)),N(3)),R(matched),AND(EQ(NAT(R(kind)),N(4)),R(ranges)))))));
 return E(AND(EQ(LEN(R(box)),FIVE(NAT(R(hub)))),AND(A(valid,LEN(R(excluded)),data),R(body))));
}
static Symbol check(DefinitionState*s){COMMON;DATA(X);Symbol valid=G(DR_VALID),ns=G(SB_NODE_ALL),ms=G(GB_MATCH_ALL),decode=G(DR_BOX),same=G(LB_BOX_EQ);
 Symbol root=E(AT(R(nodes),SUB(LEN(R(nodes)),N(1)))),rp=field(s,root,0),re=field(s,root,1);
 Symbol header=E(AND(LE(N(2),NAT(R(hub))),AND(U(valid,R(part)),EQ(LEN(R(part)),NAT(R(hub))))));
 Symbol root_ok=E(AND(LT(ZERO,LEN(R(nodes))),AND(A(same,R(rp),U(decode,R(part))),EQ(LEN(R(re)),ZERO))));
 return E(AND(R(header),AND(R(root_ok),AND(A(ns,LEN(R(nodes)),R(X)),A(ms,LEN(R(matches)),R(matches))))));
}
static Symbol instance(DefinitionState*s){COMMON;DATA(X);Symbol tbl=G(SB_TABLE),count=G(LB_FIT_COUNT),fit=G(PT_FIT),decode=G(DR_BOX);const DefinitionExpr*t=U(tbl,R(X));
 return E(IMP(AND(EQ(LEN(R(Y)),FIVE(NAT(R(hub)))),A(fit,U(decode,R(part)),R(Y))),LE(A(count,LEN(t),PAIR(t,R(Y))),NAT(R(bound)))));
}
static Symbol vector_instance(DefinitionState*s){COMMON;DATA(X);Symbol avoid=G(GB_AVOID_ALL),inst=G(SB_INSTANCE);return E(IMP(A(avoid,LEN(R(matches)),PAIR(R(Y),R(matches))),A(inst,R(X),R(Y))));}
static Symbol vector_conclusion(DefinitionState*s){Operations o=operations(s);Symbol inst=G(SB_VECTOR_INSTANCE);return E(AI(ONE,A(inst,L(R(X)),B)));}
static Symbol active_instance(DefinitionState*s){
 COMMON;Symbol avoid=G(GB_AVOID_ALL),inst=G(SB_INSTANCE);
 const DefinitionExpr *matches=P1(R(X));
 return E(IMP(A(avoid,LEN(matches),PAIR(R(Y),matches)),A(inst,P0(R(X)),R(Y))));
}
static Symbol active_vector(DefinitionState*s){
 Operations o=operations(s);Symbol inst=G(SB_ACTIVE_INSTANCE);
 return E(AI(ONE,A(inst,L(PAIR(R(X),R(Y))),B)));
}
static Symbol intermediate(DefinitionState*s){Operations o=operations(s);Symbol check=G(SB_CHECK),vector=G(SB_VECTOR_CONCLUSION);return E(AND(U(check,R(X)),U(vector,R(X))));}
static Symbol map_instance(DefinitionState*s){COMMON;DATA(X);Symbol minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),obs=require_map_degree_observations(s),inst=G(SB_INSTANCE);
 const DefinitionExpr*map=P0(R(Y)),*anchor=P1(R(Y)),*n=NAT(R(hub));
 Symbol guard=E(AND(U(minimal,map),AND(IN(anchor,U(darts,map)),EQ(U(card,A(orbit,map,anchor)),n))));
 return E(IMP(R(guard),A(inst,R(X),A(obs,map,PAIR(anchor,n)))));
}
static Symbol map_conclusion(DefinitionState*s){COMMON;DATA(X);Symbol safe=G(GB_SAFE_ALL),inst=G(SB_MAP_INSTANCE);return E(IMP(A(safe,LEN(R(matches)),R(matches)),AI(ONE,A(inst,L(R(X)),B))));}
static Symbol fold(DefinitionState*s,unsigned row,unsigned mode){Operations o=operations(s);Symbol rec=require_natural_recursion(s),r=G(row),su=require_natural_successor(s);const DefinitionExpr*v=A(r,P0(B),L(R(Y))),*next=mode?ITE(v,U(su,P1(B)),P1(B)):AND(P1(B),v);return E(A(rec,PAIR(mode?ZERO:ONE,R(X)),next));}
#define FOLD(fn,row,mode) static Symbol fn(DefinitionState*s){return fold(s,row,mode);}
FOLD(e_valid_all,SB_E_VALID_ROW,0) FOLD(bad_count,SB_BAD_ROW,1) FOLD(poss_count,SB_POSS_ROW,1) FOLD(node_all,SB_NODE_ROW,0)
static const DefinitionRecipe recipes[]={
#define D(name,arity,body) {"definition.fourcolor.sourcebound." name ".v1",name,arity,0,body,NULL}
 D("sourceBoundTable",1,table),D("sourceBoundExcludedRow",2,e_valid_row),D("sourceBoundExcludedAll",2,e_valid_all),D("sourceBoundBadRow",2,bad_row),D("sourceBoundBadCount",2,bad_count),D("sourceBoundPossibleRow",2,poss_row),D("sourceBoundPossibleCount",2,poss_count),D("sourceBoundNodeRow",2,node_row),D("sourceBoundNodeAll",2,node_all),D("sourceBoundCheck",1,check),D("sourceBoundInstance",2,instance),D("sourceBoundVectorInstance",2,vector_instance),D("sourceBoundVectorConclusion",1,vector_conclusion),D("sourceBoundIntermediate",1,intermediate),D("sourceBoundMapInstance",2,map_instance),D("sourceBoundMapConclusion",1,map_conclusion),
 D("sourceBoundActiveInstance",2,active_instance),D("sourceBoundActiveVector",2,active_vector)
};
Symbol four_color_source_bound_require(DefinitionState*s,unsigned i){if(i<GB_OPS)return four_color_guarded_bound_require(s,i);definitions_require(i<SB_OPS,"source bound operation");return definition_require(s,&recipes[i-GB_OPS]);}
const char*four_color_source_bound_name(unsigned i){if(i<GB_OPS)return four_color_guarded_bound_name(i);definitions_require(i<SB_OPS,"source bound name");return recipes[i-GB_OPS].name;}
bool four_color_source_bound_fold(unsigned i,unsigned*row,unsigned*mode){if(i<GB_OPS)return four_color_guarded_bound_fold(i,row,mode);switch(i){case SB_E_VALID_ALL:case SB_NODE_ALL:*row=i-1;*mode=0;return true;case SB_BAD_COUNT:case SB_POSS_COUNT:*row=i-1;*mode=1;return true;default:return false;}}
