#include "internal.h"
#include "structure.h"
#include "encoding.h"
#include "decoded.h"
/* Selectors are built before expression trees, so no constructor side effects
 * depend on C argument evaluation order. Rows take index X and packed data Y. */
static Symbol select_field(DefinitionState*s,Symbol base,unsigned i) {
 Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
 while(i--)base=definition_unary(s,p1,base);
 return definition_unary(s,p0,base);
}
#define G(i) four_color_encoding_require(s,i)
#define SG(i) four_color_structure_require(s,i)
#define AT(a,b) A(at,a,b)
#define LEN(a) U(len,a)
#define CNT(a,b) A(count,LEN(a),PAIR(a,b))
#define HAS(a,b) NOT(EQ(CNT(a,b),ZERO))
#define LESS(a,b) A(lt,a,b)
#define ADD(a,b) A(add,a,b)
#define ONE_N U(succ,ZERO)
#define TWO_N U(succ,ONE_N)
#define COMMON Operations o=operations(s);Symbol at=SG(SC_AT),len=require_list_length(s),count=SG(SC_COUNT),lt=SG(SC_LT),add=SG(SC_ADD),succ=require_natural_successor(s);(void)o;(void)at;(void)len;(void)count;(void)lt;(void)add;(void)succ
#define DATA(base) Symbol ds=E(P0(R(base))),names=E(P0(P1(R(base)))),layout=E(P0(P1(P1(R(base))))),code=E(P0(P1(P1(P1(R(base)))))),contracts=E(P1(P1(P1(P1(R(base)))))); \
 Symbol neighbors=select_field(s,ds,SC_NEIGHBORS),ring=select_field(s,ds,SC_RING_LABELS),cc=select_field(s,ds,SC_CONTRACT_LABELS); \
 (void)ds;(void)names;(void)layout;(void)code;(void)contracts;(void)neighbors;(void)ring;(void)cc
#define INSIDE P1(P1(R(layout)))
#define GROUPS P0(P1(R(layout)))
#define EDGES P0(R(layout))
#define ACTUAL_INSIDE P1(P1(R(code)))
#define ACTUAL_GROUPS P0(P1(R(code)))
#define ACTUAL_EDGES P0(R(code))
static Symbol list_eq_row(DefinitionState*s){COMMON;return E(EQ(AT(P0(R(Y)),R(X)),AT(P1(R(Y)),R(X))));}
/* Data=(vertex,groups). */
static Symbol group_member_row(DefinitionState*s){COMMON;return E(EQ(P0(AT(P1(R(Y)),R(X))),P0(R(Y))));}
/* Data=(edge,edge list), unordered equality. */
static Symbol edge_match_row(DefinitionState*s){COMMON;const DefinitionExpr*a=P0(R(Y)),*b=AT(P1(R(Y)),R(X));return E(OR(AND(EQ(P0(a),P0(b)),EQ(P1(a),P1(b))),AND(EQ(P0(a),P1(b)),EQ(P1(a),P0(b)))));}
/* Data=(vertex,full data). */
static Symbol neighbor_row(DefinitionState*s){COMMON;Symbol packed=E(P1(R(Y)));DATA(packed);const DefinitionExpr *row=AT(R(neighbors),P0(R(Y)));return E(EQ(CNT(row,AT(row,R(X))),ONE_N));}
static Symbol vertex_row(DefinitionState*s){COMMON;DATA(Y);Symbol group_count=G(AD_GROUP_MEMBER_COUNT),unique=G(AD_NEIGHBOR_ALL);
 return E(AND(EQ(CNT(R(names),AT(R(names),R(X))),ONE_N),AND(
 EQ(ADD(CNT(INSIDE,R(X)),A(group_count,LEN(GROUPS),PAIR(R(X),GROUPS))),ONE_N),
 A(unique,LEN(AT(R(neighbors),R(X))),PAIR(R(X),R(Y))))));}
static Symbol inside_row(DefinitionState*s){COMMON;DATA(Y);const DefinitionExpr*v=AT(INSIDE,R(X));
 return E(AND(LESS(v,LEN(R(names))),EQ(AT(R(names),v),PAIR(ZERO,AT(ACTUAL_INSIDE,R(X))))));}
static Symbol internal_row(DefinitionState*s){COMMON;DATA(Y);Symbol matches=G(AD_EDGE_MATCH_COUNT);
 const DefinitionExpr *edge=AT(EDGES,R(X)),*a=P0(edge),*b=P1(edge),*actual=AT(ACTUAL_EDGES,R(X));
 return E(AND(HAS(INSIDE,a),AND(HAS(INSIDE,b),AND(HAS(AT(R(neighbors),a),b),AND(
 EQ(A(matches,LEN(EDGES),PAIR(edge,EDGES)),ONE_N),AND(
 EQ(AT(R(names),a),PAIR(ZERO,P0(actual))),EQ(AT(R(names),b),PAIR(ZERO,P1(actual)))))))));}
/* Data=(group index,full data). */
static Symbol cross_row(DefinitionState*s){COMMON;Symbol packed=E(P1(R(Y)));DATA(packed);
 const DefinitionExpr *row=AT(GROUPS,P0(R(Y))),*a=P0(row),*ns=P1(row),*b=AT(ns,R(X)),*actual=AT(P1(AT(ACTUAL_GROUPS,P0(R(Y)))),R(X));
 return E(AND(HAS(INSIDE,b),AND(HAS(AT(R(neighbors),a),b),AND(EQ(CNT(ns,b),ONE_N),EQ(AT(R(names),b),PAIR(ZERO,actual))))));}
static Symbol group_row(DefinitionState*s){COMMON;DATA(Y);Symbol cross=G(AD_CROSS_ALL);
 const DefinitionExpr *row=AT(GROUPS,R(X)),*v=P0(row),*actual=AT(ACTUAL_GROUPS,R(X)),*j=ITE(EQ(U(succ,R(X)),LEN(GROUPS)),ZERO,U(succ,R(X)));
 return E(AND(LESS(v,LEN(R(names))),AND(EQ(v,AT(R(ring),R(X))),AND(
 EQ(AT(R(names),v),PAIR(ONE,P0(actual))),AND(EQ(LEN(P1(row)),LEN(P1(actual))),AND(
 HAS(AT(R(neighbors),v),P0(AT(GROUPS,j))),A(cross,LEN(P1(row)),PAIR(R(X),R(Y)))))))));}
static Symbol degree_row(DefinitionState*s){COMMON;DATA(Y);return E(LEN(AT(R(neighbors),R(X))));}
static Symbol cross_degree_row(DefinitionState*s){COMMON;DATA(Y);return E(LEN(P1(AT(GROUPS,R(X)))));}
static Symbol contract_row(DefinitionState*s){COMMON;DATA(Y);const DefinitionExpr *c=AT(R(cc),R(X)),*actual=AT(R(contracts),R(X));
 return E(OR(AND(EQ(AT(R(names),P0(c)),P0(actual)),EQ(AT(R(names),P1(c)),P1(actual))),AND(EQ(AT(R(names),P0(c)),P1(actual)),EQ(AT(R(names),P1(c)),P0(actual)))));}
static Symbol check_body(DefinitionState*s){COMMON;DATA(Y);
 Symbol vertex=G(AD_VERTEX_ALL),inside=G(AD_INSIDE_ALL),internal=G(AD_INTERNAL_ALL),groups=G(AD_GROUP_ALL),contract=G(AD_CONTRACT_ALL),degree=G(AD_DEGREE_SUM),cross_degree=G(AD_CROSS_DEGREE_SUM);
 Symbol reps=select_field(s,ds,SC_REPS);
 const DefinitionExpr *nv=LEN(R(names)),*ng=LEN(GROUPS),*ni=LEN(INSIDE),*nedges=ADD(LEN(EDGES),ADD(ng,A(cross_degree,ng,R(Y))));
 Symbol lengths=E(AND(EQ(nv,LEN(R(reps))),AND(EQ(ADD(ni,ng),nv),AND(EQ(ng,LEN(R(ring))),AND(LESS(TWO_N,ng),AND(EQ(ni,LEN(ACTUAL_INSIDE)),AND(EQ(ng,LEN(ACTUAL_GROUPS)),AND(EQ(LEN(EDGES),LEN(ACTUAL_EDGES)),EQ(LEN(R(cc)),LEN(R(contracts)))))))))));
 Symbol count_edges=E(EQ(A(degree,nv,R(Y)),ADD(nedges,nedges)));
 Symbol checks=E(AND(A(vertex,nv,R(Y)),AND(A(inside,ni,R(Y)),AND(A(internal,LEN(EDGES),R(Y)),AND(A(groups,ng,R(Y)),A(contract,LEN(R(cc)),R(Y)))))));
 Symbol body=E(AND(R(lengths),AND(R(checks),R(count_edges))));return definition_term(s,body,X,X);
}
static Symbol contract_set(DefinitionState*s){Operations o=operations(s);Symbol image=definition_symbol(s,"set.Image"),range=require_function_image(s),norm=require_to_list(s),upair=definition_symbol(s,"set.Upair");return E(A(image,U(range,U(norm,R(X))),A(upair,P0(B),P1(B))));}
static Symbol conclusion(DefinitionState*s){COMMON;DATA(X);
 Symbol norm=require_to_list(s),inj=require_injective_function(s),domain=require_function_domain(s),graph=SG(SC_GRAPH),relabel=require_graph_relabel(s),decode=require_diagram_code_graph(s),decoded_ring=require_diagram_code_ring(s),fn=require_function_graph(s),cset=G(AD_CONTRACT_SET);
 const DefinitionExpr *n=U(norm,R(names));
 Symbol mapped_ring=E(A(fn,LEN(R(ring)),AT(L(R(names)),AT(L(R(ring)),B))));
 Symbol mapped_contract=E(P1(A(relabel,PAIR(LEN(R(names)),U(cset,R(cc))),n)));
 return E(AND(U(inj,n),AND(EQ(U(domain,n),P0(U(graph,R(ds)))),AND(
 EQ(U(decode,R(code)),A(relabel,U(graph,R(ds)),n)),AND(
 EQ(U(decoded_ring,R(code)),R(mapped_ring)),EQ(U(cset,R(contracts)),R(mapped_contract)))))));
}
static Symbol fold(DefinitionState*s,unsigned row,unsigned mode){COMMON;Symbol rec=require_natural_recursion(s),r=G(row);
 const DefinitionExpr *test=A(r,P0(B),L(R(Y))),*acc=P1(B),*next=mode==2?ADD(acc,test):mode==1?ITE(test,U(succ,acc),acc):AND(acc,test);
 return E(A(rec,PAIR(mode?ZERO:ONE,R(X)),next));}
#define FOLD(name,row,mode) static Symbol name(DefinitionState*s){return fold(s,row,mode);}
FOLD(list_eq_all,AD_LIST_EQ_ROW,0) FOLD(group_member_count,AD_GROUP_MEMBER_ROW,1)
FOLD(edge_match_count,AD_EDGE_MATCH_ROW,1) FOLD(neighbor_all,AD_NEIGHBOR_ROW,0)
FOLD(vertex_all,AD_VERTEX_ROW,0) FOLD(inside_all,AD_INSIDE_ROW,0)
FOLD(internal_all,AD_INTERNAL_ROW,0) FOLD(cross_all,AD_CROSS_ROW,0)
FOLD(group_all,AD_GROUP_ROW,0) FOLD(degree_sum,AD_DEGREE_ROW,2)
FOLD(cross_degree_sum,AD_CROSS_DEGREE_ROW,2) FOLD(contract_all,AD_CONTRACT_ROW,0)
static const DefinitionRecipe recipes[]={
#define D(n,a,b) {"definition.fourcolor.encoding." n ".v1",n,a,0,b,NULL}
 D("encodingListEqualRow",2,list_eq_row),D("encodingListEqualAll",2,list_eq_all),
 D("encodingGroupMemberRow",2,group_member_row),D("encodingGroupMemberCount",2,group_member_count),
 D("encodingEdgeMatchRow",2,edge_match_row),D("encodingEdgeMatchCount",2,edge_match_count),
 D("encodingNeighborRow",2,neighbor_row),D("encodingNeighbors",2,neighbor_all),
 D("encodingVertexRow",2,vertex_row),D("encodingVertices",2,vertex_all),
 D("encodingInsideRow",2,inside_row),D("encodingInside",2,inside_all),
 D("encodingInternalRow",2,internal_row),D("encodingInternal",2,internal_all),
 D("encodingCrossRow",2,cross_row),D("encodingCross",2,cross_all),
 D("encodingGroupRow",2,group_row),D("encodingGroups",2,group_all),
 D("encodingDegreeRow",2,degree_row),D("encodingDegreeSum",2,degree_sum),
 D("encodingCrossDegreeRow",2,cross_degree_row),D("encodingCrossDegreeSum",2,cross_degree_sum),
 D("encodingContractRow",2,contract_row),D("encodingContracts",2,contract_all),
 D("encodingCheck",1,check_body),D("encodingContractSet",1,contract_set),D("encodingConclusion",1,conclusion)
};
Symbol four_color_encoding_require(DefinitionState*s,unsigned i){definitions_require(i<AD_OPS,"encoding operation index");return definition_require(s,&recipes[i]);}
const char *four_color_encoding_name(unsigned i){definitions_require(i<AD_OPS,"encoding operation index");return recipes[i].name;}
bool four_color_encoding_fold(unsigned i,unsigned *row,unsigned *mode){
 if(i<AD_CHECK&&(i&1)){*row=i-1;*mode=(i==AD_GROUP_MEMBER_COUNT||i==AD_EDGE_MATCH_COUNT)?1:(i==AD_DEGREE_SUM||i==AD_CROSS_DEGREE_SUM)?2:0;return true;}return false;
}
/* Semantic incidence sets used by the soundness proof. They are ordinary
 * definitions; none changes the executable check or its certificate layout. */
static Symbol oriented_set(DefinitionState*s){
 COMMON;DATA(X);Symbol image=definition_symbol(s,"set.Image"),un=definition_symbol(s,"set.Iunion"),single=definition_symbol(s,"set.Singleton"),prod=definition_symbol(s,"set.CartProd"),join=definition_symbol(s,"set.Union2"),cross=G(AD_CROSS_DEGREE_ROW),domains[3],bodies[3],parts[6];
 domains[0]=E(LEN(EDGES));domains[1]=E(LEN(GROUPS));domains[2]=E(A(un,LEN(GROUPS),A(prod,U(single,B),A(cross,B,L(R(X))))));
 bodies[0]=E(PAIR(P0(AT(L(EDGES),B)),P1(AT(L(EDGES),B))));
 const DefinitionExpr *ni=ITE(EQ(U(succ,B),L(LEN(GROUPS))),ZERO,U(succ,B));
 bodies[1]=E(PAIR(P0(AT(L(GROUPS),B)),P0(AT(L(GROUPS),ni))));
 bodies[2]=E(PAIR(P0(AT(L(GROUPS),P0(B))),AT(P1(AT(L(GROUPS),P0(B))),P1(B))));
 for(unsigned i=0;i<3;++i){parts[2*i]=definition_term(s,image,domains[i],bodies[i]);Symbol rev=E(PAIR(P1(R(bodies[i])),P0(R(bodies[i]))));parts[2*i+1]=definition_term(s,image,domains[i],rev);}
 Symbol result=parts[5];for(unsigned i=5;i-->0;)result=definition_term(s,join,parts[i],result);return result;
}
static Symbol neighbor_set(DefinitionState*s){
 COMMON;DATA(X);Symbol image=definition_symbol(s,"set.Image"),un=definition_symbol(s,"set.Iunion"),single=definition_symbol(s,"set.Singleton"),prod=definition_symbol(s,"set.CartProd"),degree=G(AD_DEGREE_ROW);
 const DefinitionExpr*d=A(un,LEN(R(names)),A(prod,U(single,B),A(degree,B,L(R(X))))),*body=PAIR(P0(B),AT(AT(L(R(neighbors)),P0(B)),P1(B)));
 return E(A(image,d,body));
}
static Symbol neighbor_condition(DefinitionState*s){
 COMMON;DATA(X);Symbol range=require_function_image(s),normal=require_to_list(s);
 const DefinitionExpr *a=P0(B),*b=P1(B),*n=L(LEN(R(names))),*nr=U(range,U(normal,AT(L(R(neighbors)),a))),*back=U(range,U(normal,AT(L(R(neighbors)),b)));
 return E(AI(AND(IN(a,n),IN(b,nr)),AND(IN(b,n),AND(IN(a,back),NOT(EQ(a,b))))));
}
#define SEMANTIC(fn,name,body) Symbol fn(DefinitionState*s){static const DefinitionRecipe r={"definition.fourcolor.encoding." name ".v1",name,1,0,body,NULL};return definition_require(s,&r);}
SEMANTIC(four_color_encoding_oriented_set,"encodingOrientedSet",oriented_set)
SEMANTIC(four_color_encoding_neighbor_set,"encodingNeighborSet",neighbor_set)
SEMANTIC(four_color_encoding_neighbor_condition,"encodingNeighborCondition",neighbor_condition)
