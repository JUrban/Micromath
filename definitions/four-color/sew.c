#include "internal.h"
#include "embedding.h"
#include "patch.h"
#include "sew.h"
#include "walkup.h"

static Symbol sew_boundary_data(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),simple=require_map_simple_edge_cycle(s),
    perimeter=require_map_node_perimeter(s),len=require_list_length(s),normal=require_to_list(s);
  const DefinitionExpr *disk=R(X),*rem=R(Y);
  const DefinitionExpr *maps=AND(U(valid,P0(disk)),U(valid,P0(rem)));
  const DefinitionExpr *cycles=AND(A(simple,P0(disk),P1(disk)),A(perimeter,P0(rem),P1(rem)));
  return E(AND(maps,AND(cycles,EQ(U(len,U(normal,P1(disk))),U(len,U(normal,P1(rem)))))));
}
GET(require_map_sew_boundary_data,"mapSewBoundaryData",2,sew_boundary_data)

static Symbol sew_disk_injection(DefinitionState *s){
  Operations o=operations(s);Symbol graph=require_function_graph(s),darts=require_map_darts(s);
  return E(A(graph,U(darts,R(X)),PAIR(ZERO,B)));
}
GET(require_map_sew_disk_injection,"mapSewDiskInjection",1,sew_disk_injection)

static Symbol sew_remainder_injection(DefinitionState *s){
  Operations o=operations(s);Symbol graph=require_function_graph(s),darts=require_map_darts(s),
    norm=require_to_list(s),image=require_function_image(s),at=require_graph_apply(s),inv=require_inverse(s),
    reverse=four_color_patch_require(s,PATCH_REVERSE_LIST);
  const DefinitionExpr *wd=U(reverse,U(norm,P1(R(X)))),*wr=U(norm,P1(R(Y)));
  const DefinitionExpr *index=A(at,L(U(inv,wr)),B),*mate=A(at,L(wd),index);
  const DefinitionExpr *value=ITE(IN(B,L(U(image,wr))),PAIR(ZERO,mate),PAIR(ONE,B));
  return E(A(graph,U(darts,P0(R(Y))),value));
}
GET(require_map_sew_remainder_injection,"mapSewRemainderInjection",2,sew_remainder_injection)

static Symbol sew_map(DefinitionState *s){
  Operations o=operations(s);Symbol ctor=require_map_from_edge_node(s),darts=require_map_darts(s),
    node=require_map_node(s),edge=require_map_edge(s),norm=require_to_list(s),image=require_function_image(s),
    restrictGraph=require_graph_restrict(s),graph=require_function_graph(s),conj=require_graph_conjugate(s),select=require_select(s),
    join=definition_symbol(s,"set.Union2"),disk=require_map_sew_disk_injection(s),rem=require_map_sew_remainder_injection(s);
  const DefinitionExpr *d=P0(R(X)),*r=P0(R(Y)),*hd=U(disk,d),*hr=A(rem,R(X),R(Y));
  const DefinitionExpr *A0=A(select,U(darts,d),NOT(IN(B,L(U(image,U(norm,P1(R(X))))))));
  const DefinitionExpr *B0=A(select,U(darts,r),NOT(IN(B,L(U(image,U(norm,P1(R(Y))))))));
  const DefinitionExpr *pd=A(graph,A0,PAIR(ZERO,B)),*pr=A(graph,B0,PAIR(ONE,B));
  const DefinitionExpr *D=A(join,U(image,hd),U(image,pr));
  const DefinitionExpr *E0=A(conj,pd,A(restrictGraph,U(edge,d),A0)),*E1=A(conj,hr,U(edge,r));
  const DefinitionExpr *N0=A(conj,hd,U(node,d)),*N1=A(conj,pr,A(restrictGraph,U(node,r),B0));
  return E(U(ctor,PAIR(D,PAIR(A(join,E0,E1),A(join,N0,N1)))));
}
GET(require_map_sew_map,"mapSewMap",2,sew_map)

static Symbol sew_patch(DefinitionState *s){
  Operations o=operations(s);Symbol disk=require_map_sew_disk_injection(s),rem=require_map_sew_remainder_injection(s),
    sew=require_map_sew_map(s);
  const DefinitionExpr *d=P0(R(X)),*r=P0(R(Y)),*wd=P1(R(X)),*wr=P1(R(Y));
  const DefinitionExpr *hd=U(disk,d),*hr=A(rem,R(X),R(Y));
  return E(PAIR(A(sew,R(X),R(Y)),PAIR(PAIR(d,PAIR(hd,wd)),PAIR(r,PAIR(hr,wr)))));
}
GET(require_map_sew_patch,"mapSewPatch",2,sew_patch)
