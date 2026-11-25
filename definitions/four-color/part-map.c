#include "internal.h"
#include "contracts.h"
#include "structure.h"
#include "parts.h"
#include "part-map.h"
/* Explicitly sequence construction: graph expressions are shared by the
 * definition store, and no C argument-evaluation order chooses symbol IDs. */
static Symbol sector(DefinitionState*s){
 Operations o=operations(s);Symbol edge=require_map_edge(s),face=require_map_face(s),apply=require_graph_apply(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),cons=require_list_cons(s);
 Symbol e=E(U(edge,R(X))),f=E(U(face,R(X)));
 Symbol x=E(A(apply,R(e),R(Y))),loc[5];loc[0]=x;
 for(unsigned j=1;j<=5;++j){x=E(A(apply,R(f),R(x)));if(j>=2)loc[j-1]=E(A(apply,R(e),R(x)));}
 Symbol values[5];for(unsigned j=0;j<5;++j)values[j]=E(U(card,A(orbit,R(X),R(loc[j]))));
 Symbol list=o.zero;for(unsigned j=5;j-->0;)list=definition_term(s,cons,values[j],list);
 return list;
}
GET(require_map_degree_sector,"mapDegreeSector",2,sector)
/* Carry (current anchor, observations); append a whole sector per iteration. */
static Symbol observations(DefinitionState*s){
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),row=require_map_degree_sector(s),face=require_map_face(s),apply=require_graph_apply(s),cat=require_list_concat(s);
 const DefinitionExpr *state=P1(B),*x=P0(state),*seen=P1(state),*map=L(R(X));
 const DefinitionExpr *next=PAIR(A(apply,U(face,map),x),A(cat,seen,A(row,map,x)));
 return E(P1(A(rec,PAIR(PAIR(P0(R(Y)),ZERO),P1(R(Y))),next)));
}
GET(require_map_degree_observations,"mapDegreeObservations",2,observations)
static Symbol fit(DefinitionState*s){
 Operations o=operations(s);Symbol observations=require_map_degree_observations(s),fit=four_color_parts_require(s,PT_FIT),len=require_list_length(s),nat=require_to_nat(s),add=four_color_structure_require(s,SC_ADD);
 const DefinitionExpr *n=U(nat,P1(P1(R(Y)))),*two=A(add,n,n),*four=A(add,two,two),*five=A(add,n,four);
 return E(AND(EQ(U(len,R(X)),five),A(fit,R(X),A(observations,P0(R(Y)),P1(R(Y))))));
}
GET(require_part_map_fit,"partMapFit",2,fit)
static Symbol exact_fit(DefinitionState*s){
 Operations o=operations(s);Symbol fit=require_part_map_fit(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),nat=require_to_nat(s);
 const DefinitionExpr *hub=U(card,A(orbit,P0(R(Y)),P0(P1(R(Y)))));
 return E(AND(EQ(hub,U(nat,P1(P1(R(Y))))),A(fit,R(X),R(Y))));
}
GET(require_part_map_exact_fit,"partMapExactFit",2,exact_fit)
