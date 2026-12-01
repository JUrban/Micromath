/* Mathematical contracts following coloring.v and geometry.v in the
 * Gonthier et al. fourcolor development; see data/NOTICE.md for attribution.
 * These are Micromath definitions, not imported propositions or proofs. */
#include "internal.h"
#include "contracts.h"
#include "embedding.h"
#include "snip.h"
#include "walkup.h"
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
static Symbol occurrence_contract(DefinitionState *s) {
  Operations o=operations(s);
  Symbol word=require_list_map(s),at=require_graph_apply(s),h=require_map_occurrence_disk_injection(s);
  return E(A(word,R(Y),A(at,L(R(h)),B)));
}
GET(require_map_occurrence_contract,"mapOccurrenceContract",2,occurrence_contract)
static Symbol occurrence_contract_source_coloring(DefinitionState *s) {
  Operations o=operations(s);
  Symbol darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),
    at=require_graph_apply(s),inj=require_map_occurrence_disk_injection(s),
    range=require_function_image(s),norm=require_to_list(s),color=require_to_four_color(s),graph=require_function_graph(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*rim=U(range,U(norm,r));
  const DefinitionExpr *rep=ITE(IN(B,L(rim)),A(at,L(U(edge,m)),A(at,L(U(node,m)),B)),B);
  return E(A(graph,U(darts,m),U(color,A(at,L(R(Y)),A(at,L(R(inj)),rep)))));
}
GET(require_map_occurrence_contract_source_coloring,"mapOccurrenceContractSourceColoring",2,occurrence_contract_source_coloring)
static Symbol contract_ring(DefinitionState *s) {
  Operations o=operations(s);
  Symbol simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),
    ends=require_map_contract_darts(s),tail=require_list_tail(s),image=require_function_image(s);
  return E(AND(A(simple,V0,R(Y)),AND(A(proper,V0,R(Y)),SUBSET(U(image,U(tail,R(Y))),U(image,A(ends,V0,V1))))));
}
GET(require_map_contract_ring,"mapContractRing",2,contract_ring)
static Symbol no_contract_ring(DefinitionState *s) {
  Operations o=operations(s);
  Symbol ring=require_map_contract_ring(s);
  return E(AI(ONE,NOT(A(ring,L(PAIR(R(X),R(Y))),B))));
}
GET(require_map_no_contract_ring,"mapNoContractRing",2,no_contract_ring)
static Symbol contract_edge(DefinitionState *s) {
  Operations o=operations(s);
  Symbol walk=require_map_walkup_face(s),edge=require_map_edge(s),at=require_graph_apply(s);
  return E(A(walk,A(walk,R(X),R(Y)),A(at,U(edge,R(X)),R(Y))));
}
GET(require_map_contract_edge,"mapContractEdge",2,contract_edge)
static Symbol contract_residual(DefinitionState *s) {
  Operations o=operations(s);
  Symbol rec=require_natural_recursion(s),len=require_list_length(s),list=require_to_list(s),
    at=require_graph_apply(s),snoc=require_list_snoc(s),darts=require_map_darts(s),
    cut=require_map_contract_edge(s);
  const DefinitionExpr *x=A(at,L(U(list,R(Y))),P0(B));
  const DefinitionExpr *survivors=U(darts,A(cut,V0,V1));
  return E(A(rec,PAIR(ZERO,U(len,R(Y))),ITE(IN(x,L(survivors)),A(snoc,P1(B),x),P1(B))));
}
GET(require_map_contract_residual,"mapContractResidual",2,contract_residual)
static Symbol contract_face_class(DefinitionState *s) {
  Operations o=operations(s);
  Symbol face=require_map_face_orbit(s),edge=require_map_edge(s),at=require_graph_apply(s),
    join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *m=V0,*x=V1,*z=A(at,U(edge,m),x);
  const DefinitionExpr *a=A(face,m,x),*b=A(face,m,z),*own=A(face,m,R(Y));
  return E(ITE(OR(EQ(own,a),EQ(own,b)),A(join,a,b),own));
}
GET(require_map_contract_face_class,"mapContractFaceClass",2,contract_face_class)
static Symbol contract_class_color(DefinitionState *s) {
  Operations o=operations(s);
  Symbol color=require_to_four_color(s),at=require_graph_apply(s);
  const DefinitionExpr *reps=AND(IN(B,L(V0)),IN(B,L(R(Y))));
  return E(ITE(EX(reps),U(color,A(at,V1,CHOOSE(reps))),ZERO));
}
GET(require_map_contract_class_color,"mapContractClassColor",2,contract_class_color)
static Symbol contract_lift(DefinitionState *s) {
  Operations o=operations(s);
  Symbol darts=require_map_darts(s),contract=require_map_contract_edge(s),cls=require_map_contract_face_class(s),
    color=require_map_contract_class_color(s),graph=require_function_graph(s);
  const DefinitionExpr *reduced=U(darts,A(contract,V0,V1));
  const DefinitionExpr *value=A(color,L(PAIR(reduced,R(Y))),A(cls,L(R(X)),B));
  return E(A(graph,U(darts,V0),value));
}
GET(require_map_contract_lift,"mapContractLift",2,contract_lift)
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
