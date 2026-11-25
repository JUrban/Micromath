/* Mathematical contracts following coloring.v and geometry.v in the
 * Gonthier et al. fourcolor development; see data/NOTICE.md for attribution.
 * These are Micromath definitions, not imported propositions or proofs. */
#include "internal.h"
#include "contracts.h"
#define GET2(fn,name,arity,body) \
Symbol fn(DefinitionState *s) { \
  static const DefinitionRecipe r={"definition.fourcolor.finite." name ".v2",name,arity,0,body,NULL}; \
  return definition_require(s,&r); \
}

static Symbol face_orbit(DefinitionState*s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),f=require_map_face(s),orbit=require_finite_orbit(s);
  return E(A(orbit,PAIR(U(d,R(X)),U(f,R(X))),R(Y)));
}
GET(require_map_face_orbit,"mapFaceOrbit",2,face_orbit)
static Symbol node_orbit(DefinitionState*s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),n=require_map_node(s),orbit=require_finite_orbit(s);
  return E(A(orbit,PAIR(U(d,R(X)),U(n,R(X))),R(Y)));
}
GET(require_map_node_orbit,"mapNodeOrbit",2,node_orbit)
static Symbol band(DefinitionState*s) {
  Operations o=operations(s);Symbol list=require_to_list(s),range=require_function_image(s),
    orbit=require_map_face_orbit(s),iu=definition_symbol(s,"set.Iunion");
  return E(A(iu,U(range,U(list,R(Y))),A(orbit,L(R(X)),B)));
}
GET(require_map_face_band,"mapFaceBand",2,band)
static Symbol kernel(DefinitionState*s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),band=require_map_face_band(s),select=require_select(s);
  return E(A(select,U(d,R(X)),NOT(IN(B,L(A(band,R(X),R(Y)))))));
}
GET(require_map_ring_kernel,"mapRingKernel",2,kernel)
static Symbol adjacent(DefinitionState*s) {
  Operations o=operations(s);Symbol orbit=require_map_face_orbit(s),edge=require_map_edge(s),at=require_graph_apply(s);
  /* Follow the actual rlink/adj definitions; the reference header still
   * describes an older node-link convention. */
  return E(EA(IN(B,L(A(orbit,R(X),P0(R(Y))))),
    IN(A(at,L(U(edge,R(X))),B),L(A(orbit,R(X),P1(R(Y)))))));
}
GET2(require_map_face_adjacent,"mapFaceAdjacent",2,adjacent)
static Symbol sparse(DefinitionState*s) {
  Operations o=operations(s);Symbol list=require_to_list(s),len=require_list_length(s),range=require_function_image(s),
    at=require_graph_apply(s),graph=require_function_graph(s),inj=require_injective_function(s),d=require_map_darts(s),orbit=require_map_node_orbit(s);
  const DefinitionExpr *p=U(list,R(Y));
  return E(AND(SUBSET(U(range,p),U(d,R(X))),
    U(inj,A(graph,U(len,p),A(orbit,L(R(X)),A(at,L(p),B))))));
}
GET(require_map_sparse,"mapSparse",2,sparse)
static Symbol endpoints(DefinitionState*s) {
  Operations o=operations(s);Symbol list=require_to_list(s),len=require_list_length(s),at=require_graph_apply(s),
    edge=require_map_edge(s),rec=require_natural_recursion(s),cons=require_list_cons(s),cat=require_list_concat(s);
  const DefinitionExpr *x=A(at,L(U(list,R(Y))),P0(B));
  return E(A(rec,PAIR(ZERO,U(len,R(Y))),
    A(cat,P1(B),A(cons,x,A(cons,A(at,L(U(edge,R(X))),x),ZERO)))));
}
GET(require_map_contract_darts,"mapContractDarts",2,endpoints)
static Symbol size(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),four=require_four_colors(s),succ=require_successor(s);
  const DefinitionExpr *n=U(len,R(X));
  return E(AND(NOT(EQ(n,ZERO)),IN(n,U(succ,R(four)))));
}
GET(require_contract_size,"contractSize",1,size)
static Symbol off_ring(DefinitionState*s) {
  Operations o=operations(s);Symbol list=require_to_list(s),range=require_function_image(s),ends=require_map_contract_darts(s),disjoint=definition_symbol(s,"set.Disjoint");
  return E(A(disjoint,U(range,U(list,V1)),U(range,A(ends,V0,R(Y)))));
}
GET(require_map_contract_off_ring,"mapContractOffRing",2,off_ring)
static Symbol sparse_contract(DefinitionState*s) {
  Symbol ends=require_map_contract_darts(s),sparse=require_map_sparse(s);
  return E(A(sparse,R(X),A(ends,R(X),R(Y))));
}
GET(require_map_contract_sparse,"mapContractSparse",2,sparse_contract)
static Symbol triad(DefinitionState*s) {
  Operations o=operations(s);Symbol orbit=require_map_face_orbit(s),band=require_map_face_band(s),select=require_select(s),
    edge=require_map_edge(s),at=require_graph_apply(s),adj=require_map_face_adjacent(s),card=require_nat_cardinality(s),
    list=require_to_list(s),range=require_function_image(s),two=definition_symbol(s,"set.Two");
  const DefinitionExpr *incident=A(select,A(orbit,V0,R(Y)),IN(A(at,L(U(edge,V0)),B),L(A(band,V0,V1))));
  return E(AND(IN(R(two),U(card,incident)),
    NOT(AI(IN(B,L(U(range,U(list,V1)))),A(adj,L(V0),PAIR(L(R(Y)),B))))));
}
GET2(require_map_contract_triad,"mapContractTriad",2,triad)
static Symbol has_triad(DefinitionState*s) {
  Operations o=operations(s);Symbol kernel=require_map_ring_kernel(s),ends=require_map_contract_darts(s),triad=require_map_contract_triad(s);
  return E(EA(IN(B,L(A(kernel,V0,V1))),A(triad,L(PAIR(V0,A(ends,V0,R(Y)))),B)));
}
GET2(require_map_contract_triad_exists,"mapContractTriadExists",2,has_triad)
static Symbol valid(DefinitionState*s) {
  Operations o=operations(s);Symbol list=require_to_list(s),range=require_function_image(s),d=require_map_darts(s),
    off=require_map_contract_off_ring(s),sparse=require_map_contract_sparse(s),size=require_contract_size(s),
    len=require_list_length(s),four=require_four_colors(s),triad=require_map_contract_triad_exists(s);
  const DefinitionExpr *typed=AND(SUBSET(U(range,U(list,V1)),U(d,V0)),SUBSET(U(range,U(list,R(Y))),U(d,V0)));
  return E(AND(typed,AND(A(off,R(X),R(Y)),AND(A(sparse,V0,R(Y)),
    AND(U(size,R(Y)),IMP(EQ(U(len,R(Y)),R(four)),A(triad,R(X),R(Y))))))));
}
GET2(require_map_valid_contract,"mapValidContract",2,valid)
static Symbol coloring(DefinitionState*s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),edge=require_map_edge(s),face=require_map_face(s),
    at=require_graph_apply(s),color=require_to_four_color(s),ends=require_map_contract_darts(s),range=require_function_image(s);
  const DefinitionExpr *value=U(color,A(at,L(R(Y)),B)),
    *across=U(color,A(at,L(R(Y)),A(at,L(U(edge,V0)),B))),
    *next=U(color,A(at,L(R(Y)),A(at,L(U(face,V0)),B)));
  return E(AI(IN(B,L(U(d,V0))),AND(EQ(next,value),
    EQ(EQ(across,value),IN(B,L(U(range,A(ends,V0,V1))))))));
}
GET(require_map_contract_coloring,"mapContractColoring",2,coloring)
