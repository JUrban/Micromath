#include "internal.h"
#include "structure.h"
#include "local-bound.h"
#include "discharge-score.h"
#define G(i) four_color_local_bound_require(s,i)
static Symbol number(DefinitionState*s,unsigned n){Symbol v=definition_symbol(s,"bool.False"),su=require_natural_successor(s);while(n--)v=definition_unary(s,su,v);return v;}
static Symbol field(DefinitionState*s,Symbol v,unsigned i){Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");while(i--)v=definition_unary(s,p1,v);return definition_unary(s,p0,v);}
#define AT(a,b) A(at,a,b)
#define LEN(a) U(len,a)
#define NAT(a) U(nat,a)
#define LT(a,b) A(lt,a,b)
#define LE(a,b) NOT(LT(b,a))
#define ADD(a,b) A(add,a,b)
#define SUB(a,b) A(sub,a,b)
#define FIVE(a) ADD(a,ADD(ADD(a,a),ADD(a,a)))
#define N(i) R(nums[i])
#define L1(a) A(cons,a,ZERO)
#define COMMON Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),len=require_list_length(s),nat=require_to_nat(s),cons=require_list_cons(s),cat=require_list_concat(s);Symbol nums[3];for(unsigned ni=0;ni<3;++ni)nums[ni]=number(s,ni);(void)o;(void)at;(void)lt;(void)add;(void)sub;(void)len;(void)nat;(void)cons;(void)cat;(void)nums
Symbol four_color_local_bound_site_list(DefinitionState *s,Symbol local){return field(s,local,2);}
#define DATA(v) Symbol hub=field(s,v,0),part=field(s,v,1),sites=field(s,v,2),pos=field(s,v,3),neg=field(s,v,4),nodes=field(s,v,5);(void)hub;(void)part;(void)sites;(void)pos;(void)neg;(void)nodes
#define NODE(v) Symbol box=field(s,v,0),excluded=field(s,v,1),kind=field(s,v,2),pivot=field(s,v,3),yes=field(s,v,4),no=field(s,v,5);(void)box;(void)excluded;(void)kind;(void)pivot;(void)yes;(void)no
/* Rule fit at rotated observations becomes inverse rotation of the rule box.
 * Y=(box,(hub,site)); missing constraints are the universal interval. */
static Symbol align_row(DefinitionState*s){COMMON;Symbol range=G(PT_AT),rotate=G(PT_ROT_INDEX);const DefinitionExpr*n=NAT(P0(P1(R(Y)))),*site=NAT(P1(P1(R(Y)))),*shift=SUB(ITE(LT(site,N(2)),ADD(n,site),site),N(2)),*width=FIVE(n),*j=A(rotate,SUB(SUB(width,N(1)),R(X)),PAIR(width,SUB(width,FIVE(shift))));return E(A(range,P0(R(Y)),j));}
static Symbol align(DefinitionState*s){COMMON;Symbol scan=G(LB_ALIGN_ALL);return E(A(scan,FIVE(NAT(P0(R(Y)))),PAIR(R(X),R(Y))));}
static Symbol table_row(DefinitionState*s){COMMON;Symbol decode=G(DR_BOX),shift=G(LB_ALIGN);return E(A(shift,U(decode,AT(P0(R(Y)),SUB(SUB(LEN(P0(R(Y))),N(1)),R(X)))),P1(R(Y))));}
static Symbol table(DefinitionState*s){COMMON;Symbol scan=G(LB_TABLE_ALL);return E(A(scan,LEN(R(X)),PAIR(R(X),R(Y))));}
static Symbol site_row(DefinitionState*s,bool target){COMMON;DATA(Y);Symbol base=require_discharge_base_rules(s),sym=G(DR_SYM),select=G(target?DR_TARGET:DR_SOURCE),table=G(LB_TABLE);return E(A(table,A(select,U(sym,R(base)),R(hub)),PAIR(R(hub),AT(R(sites),R(X)))));}
static Symbol site_s_row(DefinitionState*s){return site_row(s,false);}
static Symbol site_t_row(DefinitionState*s){return site_row(s,true);}
static Symbol tables(DefinitionState*s,bool target){COMMON;DATA(X);Symbol scan=G(target?LB_SITE_T_ALL:LB_SITE_S_ALL);return E(A(scan,LEN(R(sites)),R(X)));}
static Symbol sources(DefinitionState*s){return tables(s,false);}
static Symbol targets(DefinitionState*s){return tables(s,true);}
/* Y=(index list,wanted index); duplicate indices have Boolean membership. */
static Symbol id_row(DefinitionState*s){COMMON;return E(EQ(NAT(AT(P0(R(Y)),R(X))),NAT(P1(R(Y)))));}
static Symbol box_eq_row(DefinitionState*s){COMMON;Symbol same=G(PT_SAME);return E(A(same,AT(P0(R(Y)),R(X)),AT(P1(R(Y)),R(X))));}
static Symbol box_eq(DefinitionState*s){COMMON;Symbol scan=G(LB_BOX_EQ_ALL);return E(AND(EQ(LEN(R(X)),LEN(R(Y))),A(scan,LEN(R(X)),PAIR(R(X),R(Y)))));}
static Symbol sub_row(DefinitionState*s){COMMON;Symbol range=G(PT_AT),included=G(PT_SUBSET);return E(A(included,A(range,P0(R(Y)),R(X)),A(range,P1(R(Y)),R(X))));}
static Symbol subset(DefinitionState*s){COMMON;Symbol scan=G(LB_SUB_ALL);return E(A(scan,LEN(R(Y)),PAIR(R(X),R(Y))));}
static Symbol dis_row(DefinitionState*s){COMMON;Symbol range=G(PT_AT),dis=G(PT_DISJOINT);return E(NOT(A(dis,A(range,P0(R(Y)),R(X)),A(range,P1(R(Y)),R(X)))));}
static Symbol disjoint(DefinitionState*s){COMMON;Symbol scan=G(LB_COMPAT_ALL);return E(NOT(A(scan,LEN(R(Y)),PAIR(R(X),R(Y)))));}
static Symbol empty_row(DefinitionState*s){COMMON;Symbol empty=G(PT_EMPTY);return E(U(empty,AT(R(Y),R(X))));}
/* Row data=(node,C). */
#define STATE Symbol node=E(P0(R(Y))),data=E(P1(R(Y)));NODE(node);Symbol targets=G(LB_TARGETS);(void)data;(void)targets
static Symbol e_valid_row(DefinitionState*s){COMMON;STATE;return E(LT(NAT(AT(R(excluded),R(X))),LEN(U(targets,R(data)))));}
static Symbol bad_row(DefinitionState*s){COMMON;STATE;Symbol subset=G(LB_SUB);return E(A(subset,R(box),AT(U(targets,R(data)),AT(R(excluded),R(X)))));}
static Symbol poss_row(DefinitionState*s){COMMON;STATE;Symbol has=G(LB_ID_COUNT),dis=G(LB_DIS);return E(AND(EQ(A(has,LEN(R(excluded)),PAIR(R(excluded),R(X))),ZERO),NOT(A(dis,R(box),AT(U(targets,R(data)),R(X))))));}
static Symbol force_row(DefinitionState*s){COMMON;STATE;Symbol sources=G(LB_SOURCES),subset=G(LB_SUB);return E(A(subset,R(box),AT(U(sources,R(data)),R(X))));}
static Symbol meet_row(DefinitionState*s){COMMON;Symbol range=G(PT_AT),meet=G(PT_MEET);const DefinitionExpr*j=SUB(SUB(LEN(P0(R(Y))),N(1)),R(X));return E(A(meet,A(range,P0(R(Y)),j),A(range,P1(R(Y)),j)));}
static Symbol meet(DefinitionState*s){COMMON;Symbol scan=G(LB_MEET_ALL);return E(A(scan,LEN(R(X)),PAIR(R(X),R(Y))));}
static Symbol ex_eq_row(DefinitionState*s){COMMON;return E(EQ(NAT(AT(P0(R(Y)),R(X))),NAT(AT(P1(R(Y)),R(X)))));}
static Symbol ex_eq(DefinitionState*s){COMMON;Symbol scan=G(LB_EX_EQ_ALL);return E(AND(EQ(LEN(R(X)),LEN(R(Y))),A(scan,LEN(R(X)),PAIR(R(X),R(Y)))));}
static Symbol node_row(DefinitionState*s){COMMON;DATA(Y);Symbol node=E(AT(R(nodes),R(X)));NODE(node);
 Symbol targets=G(LB_TARGETS),sources=G(LB_SOURCES),valid=G(LB_E_VALID_ALL),upper=G(LB_POSS_COUNT),lower=G(LB_FORCE_COUNT),empty=G(LB_EMPTY_COUNT),bad=G(LB_BAD_COUNT),beq=G(LB_BOX_EQ),eeq=G(LB_EX_EQ),meet=G(LB_MEET);
 const DefinitionExpr *data=PAIR(R(node),R(Y)),*t=U(targets,R(Y)),*src=U(sources,R(Y));
 Symbol arithmetic=E(LE(ADD(A(upper,LEN(t),data),R(neg)),ADD(A(lower,LEN(src),data),R(pos))));
 Symbol impossible=E(OR(NOT(EQ(A(empty,LEN(R(box)),R(box)),ZERO)),NOT(EQ(A(bad,LEN(R(excluded)),data),ZERO))));
 Symbol left=E(AT(R(nodes),R(yes))),right=E(AT(R(nodes),R(no))),lp=field(s,left,0),le=field(s,left,1),rp=field(s,right,0),re=field(s,right,1);
 Symbol split=E(AND(LT(NAT(R(yes)),R(X)),AND(LT(NAT(R(no)),R(X)),AND(LT(NAT(R(pivot)),LEN(t)),AND(A(beq,R(lp),A(meet,R(box),AT(t,R(pivot)))),AND(A(eeq,R(le),R(excluded)),AND(A(beq,R(rp),R(box)),A(eeq,R(re),A(cat,R(excluded),L1(NAT(R(pivot))))))))))));
 return E(AND(EQ(LEN(R(box)),FIVE(NAT(R(hub)))),AND(A(valid,LEN(R(excluded)),data),ITE(EQ(NAT(R(kind)),ZERO),R(arithmetic),ITE(EQ(NAT(R(kind)),N(1)),R(impossible),AND(EQ(NAT(R(kind)),N(2)),R(split)))))));
}
static Symbol site_valid_row(DefinitionState*s){COMMON;DATA(Y);return E(LT(NAT(AT(R(sites),R(X))),NAT(R(hub))));}
static Symbol check(DefinitionState*s){COMMON;DATA(X);Symbol valid=G(DR_VALID),sv=G(LB_SITE_VALID_ALL),ns=G(LB_NODE_ALL),decode=G(DR_BOX),same=G(LB_BOX_EQ);
 Symbol root=E(AT(R(nodes),SUB(LEN(R(nodes)),N(1)))),rp=field(s,root,0),re=field(s,root,1);
 return E(AND(LE(N(2),NAT(R(hub))),AND(U(valid,R(part)),AND(EQ(LEN(R(part)),NAT(R(hub))),AND(OR(EQ(LEN(R(sites)),N(1)),EQ(LEN(R(sites)),N(2))),AND(A(sv,LEN(R(sites)),R(X)),AND(LT(ZERO,LEN(R(nodes))),AND(A(same,R(rp),U(decode,R(part))),AND(EQ(LEN(R(re)),ZERO),A(ns,LEN(R(nodes)),R(X)))))))))));
}
static Symbol fit_row(DefinitionState*s){COMMON;Symbol fit=G(PT_FIT);return E(A(fit,AT(P0(R(Y)),R(X)),P1(R(Y))));}
static Symbol instance(DefinitionState*s){COMMON;DATA(X);Symbol targets=G(LB_TARGETS),sources=G(LB_SOURCES),count=G(LB_FIT_COUNT),fit=G(PT_FIT),box=G(DR_BOX);const DefinitionExpr*t=U(targets,R(X)),*src=U(sources,R(X));return E(IMP(AND(EQ(LEN(R(Y)),FIVE(NAT(R(hub)))),A(fit,U(box,R(part)),R(Y))),LE(ADD(A(count,LEN(t),PAIR(t,R(Y))),R(neg)),ADD(A(count,LEN(src),PAIR(src,R(Y))),R(pos)))));}
static Symbol conclusion(DefinitionState*s){Operations o=operations(s);Symbol inst=G(LB_INSTANCE);return E(AI(ONE,A(inst,L(R(X)),B)));}
static Symbol sample(DefinitionState*s){Operations o=operations(s);Symbol inst=G(LB_INSTANCE);return E(A(inst,P0(R(X)),P1(R(X))));}
static Symbol fold(DefinitionState*s,unsigned row,unsigned mode){COMMON;Symbol rec=require_natural_recursion(s),r=G(row),succ=require_natural_successor(s);const DefinitionExpr*v=A(r,P0(B),L(R(Y))),*acc=P1(B),*next=mode==4?A(cons,v,acc):mode==3?A(cat,acc,v):mode==1?ITE(v,U(succ,acc),acc):AND(acc,v);return E(A(rec,PAIR(mode?ZERO:ONE,R(X)),next));}
#define FOLD(fn,row,mode) static Symbol fn(DefinitionState*s){return fold(s,row,mode);}
FOLD(align_all,LB_ALIGN_ROW,4) FOLD(table_all,LB_TABLE_ROW,4) FOLD(site_s_all,LB_SITE_S_ROW,3) FOLD(site_t_all,LB_SITE_T_ROW,3)
FOLD(id_count,LB_ID_ROW,1) FOLD(box_eq_all,LB_BOX_EQ_ROW,0) FOLD(sub_all,LB_SUB_ROW,0) FOLD(compat_all,LB_COMPAT_ROW,0)
static Symbol full_index_count(DefinitionState*s){COMMON;Symbol count=G(LB_ID_COUNT);return E(A(count,LEN(R(X)),PAIR(R(X),R(Y))));}
Symbol four_color_local_index_count_require(DefinitionState*s){
 static const DefinitionRecipe r={"definition.fourcolor.localbound.full-index-count.v1","localFullIndexCount",2,0,full_index_count,NULL};
 return definition_require(s,&r);
}
FOLD(empty_count,LB_EMPTY_ROW,1) FOLD(e_valid_all,LB_E_VALID_ROW,0) FOLD(bad_count,LB_BAD_ROW,1) FOLD(poss_count,LB_POSS_ROW,1) FOLD(force_count,LB_FORCE_ROW,1)
FOLD(meet_all,LB_MEET_ROW,4) FOLD(ex_eq_all,LB_EX_EQ_ROW,0) FOLD(node_all,LB_NODE_ROW,0) FOLD(site_valid_all,LB_SITE_VALID_ROW,0) FOLD(fit_count,LB_FIT_ROW,1)
static const DefinitionRecipe recipes[]={
#define D(name,arity,body) {"definition.fourcolor.localbound." name ".v1",name,arity,0,body,NULL}
 D("localAlignRow",2,align_row),D("localAlignAll",2,align_all),D("localAlign",2,align),D("localTableRow",2,table_row),D("localTableAll",2,table_all),D("localTable",2,table),D("localSourceSiteRow",2,site_s_row),D("localSourceSiteAll",2,site_s_all),D("localTargetSiteRow",2,site_t_row),D("localTargetSiteAll",2,site_t_all),D("localSources",1,sources),D("localTargets",1,targets),D("localIdRow",2,id_row),D("localIdCount",2,id_count),D("localBoxEqRow",2,box_eq_row),D("localBoxEqAll",2,box_eq_all),D("localBoxSame",2,box_eq),D("localSubsetRow",2,sub_row),D("localSubsetAll",2,sub_all),D("localSubset",2,subset),D("localCompatibleRow",2,dis_row),D("localCompatibleAll",2,compat_all),D("localDisjoint",2,disjoint),D("localEmptyRow",2,empty_row),D("localEmptyCount",2,empty_count),D("localExcludedValidRow",2,e_valid_row),D("localExcludedValidAll",2,e_valid_all),D("localContradictionRow",2,bad_row),D("localContradictionCount",2,bad_count),D("localPossibleRow",2,poss_row),D("localPossibleCount",2,poss_count),D("localForcedRow",2,force_row),D("localForcedCount",2,force_count),D("localMeetRow",2,meet_row),D("localMeetAll",2,meet_all),D("localMeet",2,meet),D("localIndicesEqRow",2,ex_eq_row),D("localIndicesEqAll",2,ex_eq_all),D("localIndicesSame",2,ex_eq),D("localNodeRow",2,node_row),D("localNodeAll",2,node_all),D("localSiteValidRow",2,site_valid_row),D("localSiteValidAll",2,site_valid_all),D("localBoundCheck",1,check),D("localFitRow",2,fit_row),D("localFitCount",2,fit_count),D("localBoundInstance",2,instance),D("localBoundConclusion",1,conclusion),D("localBoundSample",1,sample)
};
Symbol four_color_local_bound_require(DefinitionState*s,unsigned i){if(i<DR_OPS)return four_color_discharge_require(s,i);definitions_require(i<LB_OPS,"local-bound operation index");return definition_require(s,&recipes[i-DR_OPS]);}
const char*four_color_local_bound_name(unsigned i){if(i<DR_OPS)return four_color_discharge_name(i);definitions_require(i<LB_OPS,"local-bound operation index");return recipes[i-DR_OPS].name;}
bool four_color_local_bound_fold(unsigned i,unsigned*row,unsigned*mode){if(i<DR_OPS)return four_color_discharge_fold(i,row,mode);switch(i){case LB_ALIGN_ALL:case LB_TABLE_ALL:case LB_MEET_ALL:*mode=4;break;case LB_SITE_S_ALL:case LB_SITE_T_ALL:*mode=3;break;case LB_ID_COUNT:case LB_EMPTY_COUNT:case LB_BAD_COUNT:case LB_POSS_COUNT:case LB_FORCE_COUNT:case LB_FIT_COUNT:*mode=1;break;case LB_BOX_EQ_ALL:case LB_SUB_ALL:case LB_COMPAT_ALL:case LB_E_VALID_ALL:case LB_EX_EQ_ALL:case LB_NODE_ALL:case LB_SITE_VALID_ALL:*mode=0;break;default:return false;}*row=i-1;return true;}

/* Y=((hub,site),(front observations,back observations)). The width
 * premises identify the native inverse-rotation cut with the back block. */
Symbol four_color_part_fit_native_alignment_body(DefinitionState *s){
 COMMON;
 Symbol shift=require_discharge_alignment_shift(s),align=G(LB_ALIGN),fit=G(PT_FIT),all=require_part_observation_fit(s),
  sum=require_integer_add(s);
 const DefinitionExpr *env=P0(R(Y)),*front=P0(P1(R(Y))),*back=P1(P1(R(Y)));
 const DefinitionExpr *n=NAT(P0(env)),*k=A(shift,P0(env),P1(env)),*width=FIVE(n),*a=LEN(front),*b=LEN(back);
 const DefinitionExpr *guard=AND(EQ(a,FIVE(k)),EQ(A(sum,a,b),width));
 const DefinitionExpr *normal=A(fit,A(align,R(X),env),A(cat,front,back));
 const DefinitionExpr *rotated=A(all,R(X),A(cat,back,front));
 return E(IMP(guard,EQ(normal,rotated)));
}
