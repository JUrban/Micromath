#include "internal.h"
#include "hubcap-assembly.h"
#include "contracts.h"
/* Count exact fits of the full symmetrized multiset. In particular, do not
 * replace incoming transfers by the converse-rule over-approximation. */
static Symbol outgoing(DefinitionState*s){
 Operations o=operations(s);Symbol base=require_discharge_base_rules(s),sym=four_color_discharge_require(s,DR_SYM),fit=require_discharge_map_exact_fit(s),face=require_map_face(s),inv=require_inverse(s),app=require_graph_apply(s),rec=require_natural_recursion(s),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),su=require_natural_successor(s);
 Symbol rules=definition_unary(s,sym,base);
 const DefinitionExpr *back=U(inv,U(face,R(X))),*anchor=A(app,back,A(app,back,R(Y)));
 return E(A(rec,PAIR(ZERO,U(len,R(rules))),ITE(A(fit,A(at,L(R(rules)),P0(B)),PAIR(L(R(X)),L(anchor))),U(su,P1(B)),P1(B))));
}
GET(require_map_discharge_outgoing,"mapDischargeOutgoing",2,outgoing)
static Symbol score(DefinitionState*s){
 Symbol out=require_map_discharge_outgoing(s),edge=require_map_edge(s),app=require_graph_apply(s),sub=require_integer_sub(s);
 return E(A(sub,A(out,R(X),A(app,U(edge,R(X)),R(Y))),A(out,R(X),R(Y))));
}
GET(require_map_discharge_score,"mapDischargeScore",2,score)
static Symbol scores(DefinitionState*s){
 Operations o=operations(s);Symbol score=require_map_discharge_score(s),face=require_map_face(s),app=require_graph_apply(s),rec=require_natural_recursion(s),cat=require_list_concat(s),single=require_list_singleton(s);
 const DefinitionExpr *state=P1(B),*x=P0(state),*seen=P1(state),*map=L(R(X));
 return E(P1(A(rec,PAIR(PAIR(P0(R(Y)),ZERO),P1(R(Y))),PAIR(A(app,U(face,map),x),A(cat,seen,U(single,A(score,map,x)))))));
}
GET(require_map_discharge_scores,"mapDischargeScores",2,scores)
static Symbol charge(DefinitionState*s){
 Operations o=operations(s);Symbol scores=require_map_discharge_scores(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),charge=four_color_hubcap_require(s,HC_CHARGE);
 const DefinitionExpr *n=U(card,A(orbit,R(X),R(Y)));
 return E(A(charge,PAIR(n,ZERO),A(scores,R(X),PAIR(R(Y),n))));
}
GET(require_map_discharge_charge,"mapDischargeCharge",2,charge)
