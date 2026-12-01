/* Reference contracts: coloring.v (embeddable/preembedding), geometry.v
 * (rlink_connected). No graph-theoretic conclusions are assumed here. */
#include "internal.h"
#include "contracts.h"
#include "embedding.h"
#include "masks.h"
#include "patch.h"
#include "snip.h"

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
/* X=(map,start), Y=tail. This is the predicate for snoc induction. */
static Symbol simplify_rlink(DefinitionState *s){
  Operations o=operations(s);Symbol linear=require_list_path(s),cons=require_list_cons(s),
    norm=require_to_list(s),range=require_function_image(s),darts=require_map_darts(s),link=require_map_rlink(s),
    typed=require_is_list(s),len=require_list_length(s),last=require_list_last_or(s),map=require_list_map(s),
    face=require_map_face_orbit(s),inj=require_injective_function(s);
  const DefinitionExpr *m=V0,*start=V1,*p=R(Y),*d=U(darts,m),*pRange=U(range,U(norm,p));
  const DefinitionExpr *walk=A(linear,A(cons,start,p),A(link,L(m),B));
  const DefinitionExpr *given=AND(IN(start,d),AND(SUBSET(pRange,d),walk));
  const DefinitionExpr *qPath=A(linear,A(cons,L(start),B),A(link,L(L(m)),B));
  const DefinitionExpr *classes=A(map,B,A(face,L(L(m)),B));
  const DefinitionExpr *support=SUBSET(U(range,U(norm,B)),L(pRange));
  const DefinitionExpr *end=EQ(A(last,B,L(start)),L(A(last,p,start)));
  const DefinitionExpr *nonempty=EQ(IN(ZERO,U(len,B)),L(IN(ZERO,U(len,p))));
  const DefinitionExpr *data=AND(U(typed,B),AND(qPath,AND(U(inj,U(norm,classes)),AND(support,AND(end,nonempty)))));
  return E(IMP(given,EX(data)));
}
GET(require_map_rlink_simplification,"mapRlinkSimplification",2,simplify_rlink)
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
static Symbol simple_cycle(DefinitionState *s,Symbol permutation) {
  Operations o=operations(s);Symbol list=require_to_list(s),len=require_list_length(s),range=require_function_image(s),d=require_map_darts(s),
    at=require_graph_apply(s),orbit=require_map_face_orbit(s),graph=require_function_graph(s),inj=require_injective_function(s),succ=require_natural_successor(s);
  const DefinitionExpr *r=U(list,R(Y)),*n=U(len,r),*j=ITE(EQ(U(succ,B),L(n)),ZERO,U(succ,B));
  return E(AND(SUBSET(U(range,r),U(d,R(X))),AND(
    U(inj,A(graph,n,A(orbit,L(R(X)),A(at,L(r),B)))),
    AI(IN(B,L(n)),EQ(A(at,L(U(permutation,R(X))),A(at,L(r),B)),A(at,L(r),j))))));
}
static Symbol simple_ring(DefinitionState *s){return simple_cycle(s,require_map_node(s));}
GET(require_map_simple_ring,"mapSimpleRing",2,simple_ring)
static Symbol simple_edge_cycle(DefinitionState *s){return simple_cycle(s,require_map_edge(s));}
GET(require_map_simple_edge_cycle,"mapSimpleEdgeCycle",2,simple_edge_cycle)
static Symbol node_ring_statement(DefinitionState *s,bool unique){
  Operations o=operations(s);Symbol list=require_to_list(s),len=require_list_length(s),
    range=require_function_image(s),d=require_map_darts(s),at=require_graph_apply(s),
    node=require_map_node(s),inj=require_injective_function(s),succ=require_natural_successor(s);
  const DefinitionExpr *r=U(list,R(Y)),*n=U(len,r),*j=ITE(EQ(U(succ,B),L(n)),ZERO,U(succ,B));
  const DefinitionExpr *cycle=AI(IN(B,L(n)),EQ(A(at,L(U(node,R(X))),A(at,L(r),B)),A(at,L(r),j)));
  const DefinitionExpr *bounds=SUBSET(U(range,r),U(d,R(X)));
  return E(AND(bounds,unique?AND(U(inj,r),cycle):cycle));
}
static Symbol node_ring(DefinitionState *s){return node_ring_statement(s,false);}
static Symbol node_perimeter(DefinitionState *s){return node_ring_statement(s,true);}
GET(require_map_node_ring,"mapNodeRing",2,node_ring)
GET(require_map_node_perimeter,"mapNodePerimeter",2,node_perimeter)
static Symbol mirror_ring(DefinitionState *s){
  Operations o=operations(s);Symbol list=require_to_list(s),len=require_list_length(s),
    at=require_graph_apply(s),edge=require_map_edge(s),rev=require_color_reverse_index(s),
    graph=require_function_graph(s);
  const DefinitionExpr *r=U(list,R(Y)),*n=U(len,r),*index=A(rev,L(n),B);
  return E(A(graph,n,A(at,L(U(edge,R(X))),A(at,L(r),index))));
}
GET(require_map_mirror_ring,"mapMirrorRing",2,mirror_ring)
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
GET(require_at_radius_two,"mapAtRadiusTwo",2,at_radius)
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
static Symbol embedding_disk_carrier(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),norm=require_to_list(s),range=require_function_image(s),select=require_select(s);
  const DefinitionExpr *rim=U(range,U(norm,R(Y)));
  return E(A(select,U(darts,R(X)),NOT(IN(B,L(rim)))));
}
GET(require_map_embedding_disk_carrier,"mapEmbeddingDiskCarrier",2,embedding_disk_carrier)
static Symbol embedding_disk_rim(DefinitionState *s){
  Operations o=operations(s);Symbol map=require_list_map(s),at=require_graph_apply(s),edge=require_map_edge(s);
  return E(A(map,R(Y),A(at,U(edge,L(R(X))),B)));
}
GET(require_map_embedding_disk_rim,"mapEmbeddingDiskRim",2,embedding_disk_rim)
static Symbol embedding_disk_map(DefinitionState *s){
  Operations o=operations(s);Symbol len=require_list_length(s),rim=require_map_embedding_disk_rim(s),disk=require_map_snip_disk(s);
  const DefinitionExpr *m=R(X),*r=R(Y),*q=A(rim,m,r);
  return E(ITE(IN(ZERO,U(len,r)),A(disk,m,q),m));
}
GET(require_map_embedding_disk_map,"mapEmbeddingDiskMap",2,embedding_disk_map)
static Symbol embedding_extension(DefinitionState *s){
  Operations o=operations(s);Symbol kernel=require_map_ring_kernel(s),at=require_graph_apply(s),edge=require_map_edge(s),
    node=require_map_node(s),face=require_map_face(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*k=A(kernel,m,r),*x=R(Y);
  const DefinitionExpr *ex=A(at,U(edge,m),x),*nx=A(at,U(node,m),x),*nex=A(at,U(node,m),ex);
  const DefinitionExpr *E1=U(edge,a),*N1=U(node,a),*F1=U(face,a),*hnex=A(at,h,nex);
  const DefinitionExpr *boundary=A(at,F1,A(at,E1,A(at,h,nx))),*opposite=A(at,E1,A(at,N1,A(at,N1,hnex)));
  return E(ITE(IN(x,k),A(at,h,x),ITE(IN(ex,k),A(at,E1,A(at,h,ex)),ITE(IN(nx,k),boundary,opposite))));
}
GET(require_map_embedding_extension,"mapEmbeddingExtension",2,embedding_extension)
static Symbol occurrence_disk_injection(DefinitionState *s){
  Operations o=operations(s);Symbol graph=require_function_graph(s),disk=require_map_embedding_disk_carrier(s),extend=require_map_embedding_extension(s);
  return E(A(graph,A(disk,P0(V0),P1(V0)),A(extend,L(R(X)),B)));
}
GET(require_map_occurrence_disk_injection,"mapOccurrenceDiskInjection",1,occurrence_disk_injection)
static Symbol occurrence_patch(DefinitionState *s){
  Operations o=operations(s);Symbol disk=require_map_embedding_disk_map(s),rim=require_map_embedding_disk_rim(s),
    injection=require_map_occurrence_disk_injection(s),cut=require_map_perimeter_complement(s),darts=require_map_darts(s),
    map=require_list_map(s),at=require_graph_apply(s),image=require_function_image(s),graph=require_function_graph(s),
    reverse=four_color_patch_require(s,PATCH_REVERSE_LIST);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*ambient=P0(V1),*q=A(rim,m,r),*H=U(injection,R(X));
  const DefinitionExpr *w=A(map,q,A(at,L(H),B)),*remainder=A(cut,ambient,PAIR(U(image,H),w));
  const DefinitionExpr *d=PAIR(A(disk,m,r),PAIR(H,q)),*rem=PAIR(remainder,PAIR(A(graph,U(darts,remainder),B),U(reverse,w)));
  return E(PAIR(ambient,PAIR(d,rem)));
}
GET(require_map_occurrence_patch,"mapOccurrencePatch",1,occurrence_patch)
static Symbol occurrence_exterior(DefinitionState *s,bool cotrace){
  Operations o=operations(s);Symbol patch=require_map_occurrence_patch(s),family=require_map_trace_family(s),
    map=four_color_patch_require(s,PATCH_REMAINDER_MAP),rim=four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY);
  const DefinitionExpr *p=U(patch,R(X)),*m=U(map,p),*r=U(rim,p);
  if(cotrace)return E(A(family,m,U(require_ring_rotate_back(s),r)));
  return E(A(family,U(require_map_mirror(s),m),A(require_map_mirror_ring(s),m,r)));
}
static Symbol occurrence_cotrace(DefinitionState *s){return occurrence_exterior(s,true);}
static Symbol occurrence_decoded_exterior(DefinitionState *s){return occurrence_exterior(s,false);}
GET(require_map_occurrence_cotrace,"mapOccurrenceCotrace",1,occurrence_cotrace)
GET(require_map_occurrence_decoded_exterior,"mapOccurrenceDecodedExterior",1,occurrence_decoded_exterior)
/* X=(source map, source ring), Y=((dual graph, dual ring), dart names). */
static Symbol map_diagram_labeling(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),edge=require_map_edge(s),face=require_map_face(s),
    at=require_graph_apply(s),normal=require_to_list(s),image=require_function_image(s),map=require_list_map(s);
  const DefinitionExpr *m=V0,*r=V1,*diagram=P0(R(Y)),*labels=P1(R(Y)),*D=U(darts,m);
  const DefinitionExpr *graph=P0(diagram),*v=P0(graph),*edges=P1(graph),*x=A(at,L(labels),B);
  const DefinitionExpr *e=A(at,L(labels),A(at,L(U(edge,m)),B)),*f=A(at,L(labels),A(at,L(U(face,m)),B));
  Symbol up=definition_symbol(s,"set.Upair");
  const DefinitionExpr *rows=AI(IN(B,L(D)),AND(IN(x,L(v)),AND(EQ(f,x),IN(A(up,e,x),L(edges)))));
  return E(AND(SUBSET(U(image,U(normal,r)),D),AND(rows,EQ(P1(diagram),A(map,r,A(at,L(labels),B))))));
}
GET(require_map_diagram_labeling,"mapDiagramLabeling",2,map_diagram_labeling)
/* X=(source map, dart names), Y=proper coloring of the named graph. */
static Symbol map_pullback_diagram_coloring(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),fn=require_function_graph(s),at=require_graph_apply(s);
  return E(A(fn,U(darts,V0),A(at,L(R(Y)),A(at,L(V1),B))));
}
GET(require_map_pullback_diagram_coloring,"mapPullbackDiagramColoring",2,map_pullback_diagram_coloring)
static Symbol occurrence_hom_ring(DefinitionState *s){
  Operations o=operations(s);Symbol kernel=require_map_ring_kernel(s),path=require_list_path(s),link=require_map_rlink(s),
    cons=require_list_cons(s),list=require_to_list(s),range=require_function_image(s),map=require_list_map(s),
    at=require_graph_apply(s),simple=require_map_simple_rlink_ring(s),typed=require_is_list(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*tail=P1(R(Y)),*word=A(cons,P0(R(Y)),tail);
  const DefinitionExpr *image=A(map,word,A(at,L(h),B)),*walk=A(path,word,A(link,L(m),B));
  return E(AND(U(typed,tail),AND(SUBSET(U(range,U(list,word)),A(kernel,m,r)),AND(walk,A(simple,a,image)))));
}
GET(require_map_occurrence_hom_ring,"mapOccurrenceHomRing",2,occurrence_hom_ring)
