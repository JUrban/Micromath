/* Reference contracts: coloring.v (embeddable/preembedding), geometry.v
 * (rlink_connected). No graph-theoretic conclusions are assumed here. */
#include "internal.h"
#include "contracts.h"
#include "embedding.h"

static Symbol region(DefinitionState*s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),select=require_select(s);
  return E(A(select,U(d,R(X)),IN(B,L(R(Y)))));
}
GET(require_map_region,"mapRegion",2,region)
static Symbol closure(DefinitionState*s) {
  Operations o=operations(s);Symbol orbit=require_map_face_orbit(s),iu=definition_symbol(s,"set.Iunion");
  return E(A(iu,R(Y),A(orbit,L(R(X)),B)));
}
GET(require_map_face_closure,"mapFaceClosure",2,closure)
static Symbol rlink(DefinitionState*s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),edge=require_map_edge(s),at=require_graph_apply(s),orbit=require_map_face_orbit(s);
  return E(AND(IN(P0(R(Y)),U(d,R(X))),IN(P1(R(Y)),A(orbit,R(X),A(at,U(edge,R(X)),P0(R(Y)))))));
}
GET(require_map_rlink,"mapRlink",2,rlink)
static Symbol path(DefinitionState*s) {
  Operations o=operations(s);Symbol list=require_to_list(s),cons=require_list_cons(s),len=require_list_length(s),range=require_function_image(s),
    d=require_map_darts(s),at=require_graph_apply(s),link=require_map_rlink(s);
  const DefinitionExpr *p=U(list,P1(R(Y))),*q=A(cons,P0(R(Y)),p);
  return E(AND(SUBSET(U(range,q),U(d,R(X))),AI(IN(B,L(U(len,p))),
    A(link,L(R(X)),PAIR(A(at,L(q),B),A(at,L(p),B))))));
}
GET(require_map_rlink_path,"mapRlinkPath",2,path)
static Symbol rlinked(DefinitionState*s) {
  Operations o=operations(s);Symbol region=require_map_region(s),node=require_map_node(s),face=require_map_face(s),at=require_graph_apply(s),
    list=require_to_list(s),range=require_function_image(s),snoc=require_list_snoc(s),path=require_map_rlink_path(s);
  const DefinitionExpr *a=A(region,R(X),R(Y)),*x=P0(B),*y=P1(B),
    *start=A(at,L(U(node,R(X))),A(at,L(U(face,R(X))),x));
  return E(AI(AND(IN(x,L(a)),IN(y,L(a))),
    EA(SUBSET(U(range,U(list,B)),L(L(a))),A(path,L(L(R(X))),PAIR(L(start),A(snoc,B,L(y)))))));
}
GET(require_map_rlink_connected,"mapRlinkConnected",2,rlinked)
static Symbol connected(DefinitionState*s) {
  Operations o=operations(s);Symbol comp=require_map_components(s),card=require_nat_cardinality(s),two=definition_symbol(s,"set.Two");
  return E(IN(U(card,U(comp,R(X))),R(two)));
}
GET(require_map_connected,"mapConnected",1,connected)
static Symbol simple_ring(DefinitionState*s) {
  Operations o=operations(s);Symbol list=require_to_list(s),len=require_list_length(s),range=require_function_image(s),d=require_map_darts(s),
    at=require_graph_apply(s),node=require_map_node(s),orbit=require_map_face_orbit(s),graph=require_function_graph(s),inj=require_injective_function(s),succ=require_natural_successor(s);
  const DefinitionExpr *r=U(list,R(Y)),*n=U(len,r),*j=ITE(EQ(U(succ,B),L(n)),ZERO,U(succ,B));
  return E(AND(SUBSET(U(range,r),U(d,R(X))),AND(
    U(inj,A(graph,n,A(orbit,L(R(X)),A(at,L(r),B)))),
    AI(IN(B,L(n)),EQ(A(at,L(U(node,R(X))),A(at,L(r),B)),A(at,L(r),j))))));
}
GET(require_map_simple_ring,"mapSimpleRing",2,simple_ring)
static Symbol quasicubic(DefinitionState*s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),orbit=require_map_node_orbit(s),card=require_nat_cardinality(s),
    list=require_to_list(s),range=require_function_image(s),two=definition_symbol(s,"set.Two"),succ=require_successor(s);
  Symbol three=E(U(succ,R(two)));
  return E(AI(AND(IN(B,L(U(d,R(X)))),NOT(IN(B,L(U(range,U(list,R(Y))))))),EQ(U(card,A(orbit,L(R(X)),B)),R(three))));
}
GET(require_map_quasicubic,"mapQuasicubic",2,quasicubic)
static Symbol arities(DefinitionState*s) {
  Operations o=operations(s);Symbol list=require_to_list(s),range=require_function_image(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),
    four=require_four_colors(s),two=definition_symbol(s,"set.Two"),succ=require_successor(s);
  Symbol seven=E(U(succ,U(succ,U(succ,R(four)))));
  const DefinitionExpr *n=U(card,A(orbit,L(R(X)),B));
  return E(AI(IN(B,L(U(range,U(list,R(Y))))),AND(IN(R(two),n),IN(n,R(seven)))));
}
GET(require_map_ring_arities,"mapRingArities",2,arities)
/* X=(map,region),Y=(x,y): exactly two adjacency hops through the region. */
static Symbol at_radius(DefinitionState*s) {
  Operations o=operations(s);Symbol region=require_map_region(s),adj=require_map_face_adjacent(s);
  return E(EA(IN(B,L(A(region,V0,V1))),AND(A(adj,L(V0),PAIR(L(P0(R(Y))),B)),A(adj,L(V0),PAIR(L(P1(R(Y))),B)))));
}
static GET(require_at_radius_two,"mapAtRadiusTwo",2,at_radius)
static Symbol radius(DefinitionState*s) {
  Operations o=operations(s);Symbol region=require_map_region(s),at=require_at_radius_two(s);
  const DefinitionExpr *a=A(region,R(X),R(Y));
  return E(EA(IN(B,L(a)),AI(IN(B,L(L(a))),A(at,L(L(PAIR(R(X),a))),PAIR(L(B),B)))));
}
GET(require_map_radius_two,"mapRadiusTwo",2,radius)
static Symbol geometry(DefinitionState*s) {
  Operations o=operations(s);Symbol planar=require_map_planar(s),bridge=require_map_bridgeless(s),plain=require_map_plain(s),connected=require_map_connected(s),
    ring=require_map_simple_ring(s),quasi=require_map_quasicubic(s);
  return E(AND(U(planar,R(X)),AND(U(bridge,R(X)),AND(U(plain,R(X)),AND(U(connected,R(X)),AND(A(ring,R(X),R(Y)),A(quasi,R(X),R(Y))))))));
}
GET(require_map_patch_geometry,"mapPatchGeometry",2,geometry)
static Symbol embeddable(DefinitionState*s) {
  Operations o=operations(s);Symbol geometry=require_map_patch_geometry(s),arities=require_map_ring_arities(s),radius=require_map_radius_two(s),kernel=require_map_ring_kernel(s);
  return E(AND(A(geometry,R(X),R(Y)),AND(A(arities,R(X),R(Y)),A(radius,R(X),A(kernel,R(X),R(Y))))));
}
GET(require_map_embeddable,"mapEmbeddable",2,embeddable)
static Symbol central(DefinitionState*s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),edge=require_map_edge(s),at=require_graph_apply(s),select=require_select(s);
  return E(A(select,U(d,V0),EQ(A(at,L(R(Y)),A(at,L(U(edge,V0)),B)),A(at,L(U(edge,V1)),A(at,L(R(Y)),B)))));
}
GET(require_map_edge_central,"mapEdgeCentral",2,central)
static Symbol typed(DefinitionState*s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),at=require_graph_apply(s);
  return E(AI(IN(B,L(U(d,V0))),IN(A(at,L(R(Y)),B),L(U(d,P0(V1))))));
}
GET(require_map_preembedding_typed,"mapPreembeddingTyped",2,typed)
static Symbol faces(DefinitionState*s) {
  Operations o=operations(s);Symbol region=require_map_region(s),face=require_map_face(s),at=require_graph_apply(s);
  return E(AI(IN(B,L(A(region,V0,P1(V1)))),EQ(A(at,L(R(Y)),A(at,L(U(face,V0)),B)),A(at,L(U(face,P0(V1))),A(at,L(R(Y)),B)))));
}
GET(require_map_preembedding_faces,"mapPreembeddingFaces",2,faces)
static Symbol pre_arities(DefinitionState*s) {
  Operations o=operations(s);Symbol region=require_map_region(s),orbit=require_map_face_orbit(s),at=require_graph_apply(s),card=require_nat_cardinality(s);
  return E(AI(IN(B,L(A(region,V0,P1(V1)))),EQ(U(card,A(orbit,L(V0),B)),U(card,A(orbit,L(P0(V1)),A(at,L(R(Y)),B))))));
}
GET(require_map_preembedding_arities,"mapPreembeddingArities",2,pre_arities)
static Symbol cover(DefinitionState*s) {
  Operations o=operations(s);Symbol region=require_map_region(s),closure=require_map_face_closure(s),central=require_map_edge_central(s);
  return E(SUBSET(A(region,V0,P1(V1)),A(closure,V0,A(central,PAIR(V0,P0(V1)),R(Y)))));
}
GET(require_map_preembedding_cover,"mapPreembeddingCover",2,cover)
static Symbol pre_connected(DefinitionState*s) {
  Operations o=operations(s);Symbol region=require_map_region(s),central=require_map_edge_central(s),meet=require_intersection(s),linked=require_map_rlink_connected(s);
  return E(A(linked,V0,A(meet,A(region,V0,P1(V1)),A(central,PAIR(V0,P0(V1)),R(Y)))));
}
GET(require_map_preembedding_connected,"mapPreembeddingConnected",2,pre_connected)
static Symbol preembedding(DefinitionState*s) {
  Operations o=operations(s);Symbol typed=require_map_preembedding_typed(s),faces=require_map_preembedding_faces(s),arities=require_map_preembedding_arities(s),
    cover=require_map_preembedding_cover(s),connected=require_map_preembedding_connected(s);
  return E(AND(A(typed,R(X),R(Y)),AND(A(faces,R(X),R(Y)),AND(A(arities,R(X),R(Y)),AND(A(cover,R(X),R(Y)),A(connected,R(X),R(Y)))))));
}
GET(require_map_preembedding,"mapPreembedding",2,preembedding)
static Symbol occurs(DefinitionState*s) {
  Operations o=operations(s);Symbol emb=require_map_embeddable(s),pre=require_map_preembedding(s),kernel=require_map_ring_kernel(s);
  return E(AND(A(emb,V0,V1),A(pre,PAIR(V0,PAIR(P0(R(Y)),A(kernel,V0,V1))),P1(R(Y)))));
}
GET(require_map_configuration_occurs,"mapConfigurationOccurs",2,occurs)
