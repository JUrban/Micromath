#include "internal.h"
#include "contracts.h"
#include "patch.h"
#include "spoke.h"

static Symbol cycle_predecessor(DefinitionState *s){
  Operations o=operations(s);
  Symbol orbit=require_finite_orbit(s),at=require_graph_apply(s);
  const DefinitionExpr *support=A(orbit,PAIR(V0,V1),R(Y));
  return E(CHOOSE(AND(IN(B,L(support)),EQ(A(at,L(V1),B),L(R(Y))))));
}
GET(require_orbit_cycle_predecessor,"orbitCyclePredecessor",2,cycle_predecessor)

static Symbol cycle_word(DefinitionState *s){
  Operations o=operations(s);
  Symbol pred=require_orbit_cycle_predecessor(s),path=require_finite_orbit_path(s);
  const DefinitionExpr *space=PAIR(V0,V1),*end=A(pred,R(X),R(Y));
  const DefinitionExpr *selector=A(path,L(space),PAIR(L(R(Y)),PAIR(L(end),B)));
  return E(CHOOSE(AND(selector,ONE)));
}
GET(require_orbit_cycle_word,"orbitCycleWord",2,cycle_word)

static Symbol face_cycle(DefinitionState *s){
  Operations o=operations(s);
  Symbol cycle=require_orbit_cycle_word(s),darts=require_map_darts(s),face=require_map_face(s);
  const DefinitionExpr *m=R(X);
  return E(A(cycle,PAIR(U(darts,m),U(face,m)),R(Y)));
}
GET(require_map_face_cycle,"mapFaceCycle",2,face_cycle)

static Symbol spoke(DefinitionState *s){
  Operations o=operations(s);
  Symbol at=require_graph_apply(s),face=require_map_face(s),edge=require_map_edge(s);
  const DefinitionExpr *m=R(X),*x=R(Y);
  return E(A(at,U(face,m),A(at,U(edge,m),x)));
}
GET(require_map_spoke,"mapSpoke",2,spoke)

static Symbol spoke_ring(DefinitionState *s){
  Operations o=operations(s);
  Symbol cycle=require_map_face_cycle(s),op=require_map_spoke(s),map=require_list_map(s);
  Symbol reverse=four_color_patch_require(s,PATCH_REVERSE_LIST);
  const DefinitionExpr *m=R(X),*word=A(cycle,m,R(Y));
  return E(A(map,U(reverse,word),A(op,L(m),B)));
}
GET(require_map_spoke_ring,"mapSpokeRing",2,spoke_ring)

static Symbol common_neighbor_classes(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),adjacent=require_map_face_adjacent(s),
    face=require_map_face_orbit(s),select=require_select(s),image=definition_symbol(s,"set.Image");
  const DefinitionExpr *m=R(X),*x=P0(R(Y)),*y=P1(R(Y));
  const DefinitionExpr *p=AND(A(adjacent,L(m),PAIR(L(x),B)),A(adjacent,L(m),PAIR(L(y),B)));
  return E(A(image,A(select,U(darts,m),p),A(face,L(m),B)));
}
GET(require_map_common_neighbor_classes,"mapCommonNeighborClasses",2,common_neighbor_classes)
