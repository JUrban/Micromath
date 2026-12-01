#include "internal.h"
#include "contracts.h"
#include "embedding.h"
#include "patch.h"
#include "snip.h"
#include "walkup.h"

static Symbol simple_rlink_ring(DefinitionState *s){
  Operations o=operations(s);Symbol normal=require_to_list(s),len=require_list_length(s),d=require_map_darts(s),
    at=require_graph_apply(s),image=require_function_image(s),inj=require_injective_function(s),
    graph=require_function_graph(s),face=require_map_face_orbit(s),next=require_natural_successor(s),link=require_map_rlink(s);
  const DefinitionExpr *m=R(X),*r=U(normal,R(Y)),*n=U(len,r),*step=U(next,B);
  const DefinitionExpr *j=ITE(EQ(step,L(n)),ZERO,step),*x=A(at,L(r),B),*y=A(at,L(r),j);
  const DefinitionExpr *classes=A(graph,n,A(face,L(m),x));
  return E(AND(SUBSET(U(image,r),U(d,m)),AND(U(inj,classes),AI(IN(B,L(n)),A(link,L(m),PAIR(x,y))))));
}
GET(require_map_simple_rlink_ring,"mapSimpleRlinkRing",2,simple_rlink_ring)

/* A chord may only join consecutive seam positions. The disk edge
 * gives the successor on a simple disk edge cycle. */
static Symbol chordless_edge_boundary(DefinitionState *s){
  Operations o=operations(s);Symbol list=require_to_list(s),image=require_function_image(s),
    adjacent=require_map_face_adjacent(s),edge=require_map_edge(s),at=require_graph_apply(s);
  const DefinitionExpr *m=R(X),*r=U(image,U(list,R(Y))),*x=P0(B),*y=P1(B),*e=U(edge,m);
  const DefinitionExpr *on=AND(IN(x,L(r)),IN(y,L(r)));
  const DefinitionExpr *neighbors=OR(EQ(y,A(at,L(e),x)),EQ(x,A(at,L(e),y)));
  return E(AI(on,IMP(A(adjacent,L(m),B),neighbors)));
}
GET(require_map_chordless_edge_boundary,"mapChordlessEdgeBoundary",2,chordless_edge_boundary)

static Symbol chordless_rlink_ring(DefinitionState *s){
  Operations o=operations(s);Symbol list=require_to_list(s),image=require_function_image(s),
    adjacent=require_map_face_adjacent(s),next=require_ring_cyclic_successor(s),at=require_graph_apply(s);
  const DefinitionExpr *m=R(X),*r=R(Y),*rim=L(U(image,U(list,r))),*x=P0(B),*y=P1(B),*g=L(U(next,r));
  const DefinitionExpr *neighbors=OR(EQ(A(at,g,x),y),EQ(A(at,g,y),x));
  const DefinitionExpr *on=AND(IN(x,rim),IN(y,rim));
  return E(AI(on,IMP(A(adjacent,L(m),B),neighbors)));
}
GET(require_map_chordless_rlink_ring,"mapChordlessRlinkRing",2,chordless_rlink_ring)

static Symbol proper_ring(DefinitionState *s){
  Operations o=operations(s);Symbol normal=require_to_list(s),len=require_list_length(s),image=require_function_image(s),
    edge=require_map_edge(s),at=require_graph_apply(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *m=R(X),*w=U(normal,R(Y)),*r=U(image,w),*partner=A(at,L(U(edge,m)),B);
  const DefinitionExpr *test=NOT(EQ(L(r),A(upair,B,partner)));
  return E(AND(IN(ONE,U(len,w)),AI(IN(B,L(r)),test)));
}
GET(require_map_proper_ring,"mapProperRing",2,proper_ring)

static Symbol ring_cyclic_successor(DefinitionState *s){
  Operations o=operations(s);Symbol normal=require_to_list(s),len=require_list_length(s),
    conjugate=require_graph_conjugate(s),index=require_cyclic_index_graph(s);
  const DefinitionExpr *r=U(normal,R(X));
  return E(A(conjugate,r,U(index,U(len,r))));
}
GET(require_ring_cyclic_successor,"ringCyclicSuccessor",1,ring_cyclic_successor)

static Symbol disk_contour_step(DefinitionState *s){
  Operations o=operations(s);Symbol graph=require_function_graph(s),d=require_map_darts(s),normal=require_to_list(s),
    image=require_function_image(s),at=require_graph_apply(s),node=require_map_node(s),face=require_map_face(s),inv=require_inverse(s);
  const DefinitionExpr *m=R(X),*r=R(Y),*rim=L(U(image,U(normal,r)));
  const DefinitionExpr *n=L(U(inv,U(node,m))),*f=L(U(face,m));
  return E(A(graph,U(d,m),ITE(IN(B,rim),A(at,n,B),A(at,f,B))));
}
GET(require_map_disk_contour_step,"mapDiskContourStep",2,disk_contour_step)

static Symbol disk_contour(DefinitionState *s){
  Operations o=operations(s);Symbol step=require_map_disk_contour_step(s),d=require_map_darts(s),orbit=require_finite_orbit(s),
    at=require_graph_apply(s),node=require_map_node(s),inv=require_inverse(s);
  const DefinitionExpr *m=V0,*r=V1,*root=A(at,U(inv,U(node,m)),R(Y));
  return E(A(orbit,PAIR(U(d,m),A(step,m,r)),root));
}
GET(require_map_disk_contour,"mapDiskContour",2,disk_contour)

static Symbol contour_exterior_reach(DefinitionState *s){
  Operations o=operations(s);Symbol select=require_select(s),darts=require_map_darts(s),node=require_map_node(s),
    at=require_graph_apply(s),extension=require_map_clink_extension(s);
  const DefinitionExpr *m=R(X),*c=R(Y),*area=A(select,U(darts,m),NOT(IN(B,L(c))));
  const DefinitionExpr *a=P0(B),*p=P1(B),*liftedNode=L(L(U(node,m)));
  const DefinitionExpr *seed=PAIR(L(L(area)),PAIR(a,ZERO)),*end=PAIR(p,L(B));
  const DefinitionExpr *anchor=IN(A(at,liftedNode,a),L(L(c)));
  const DefinitionExpr *path=A(extension,L(L(m)),PAIR(seed,end));
  return E(A(select,area,EA(anchor,path)));
}
GET(require_map_contour_exterior_reach,"mapContourExteriorReach",2,contour_exterior_reach)

static Symbol disk_link(DefinitionState *s){
  Operations o=operations(s);Symbol clink=require_map_clink(s),normal=require_to_list(s),image=require_function_image(s);
  const DefinitionExpr *r=U(image,U(normal,V1)),*from=P0(R(Y));
  return E(AND(NOT(IN(from,r)),A(clink,V0,R(Y))));
}
GET(require_map_disk_link,"mapDiskLink",2,disk_link)

static Symbol disk_node_region(DefinitionState *s){
  Operations o=operations(s);Symbol normal=require_to_list(s),image=require_function_image(s),darts=require_map_darts(s),
    select=require_select(s),inv=require_inverse(s),node=require_map_node(s),at=require_graph_apply(s),
    cons=require_list_cons(s),last=require_list_last_or(s),path=require_list_path(s),link=require_map_disk_link(s);
  const DefinitionExpr *m=R(X),*r=R(Y),*carrier=U(darts,m),*rim=U(image,U(normal,r));
  const DefinitionExpr *seed=P0(B),*tail=P1(B),*start=A(at,U(inv,U(node,L(L(m)))),seed);
  const DefinitionExpr *word=A(cons,start,tail),*data=PAIR(m,r);
  const DefinitionExpr *steps=A(path,word,A(link,L(L(L(data))),B));
  const DefinitionExpr *goal=AND(SUBSET(U(image,word),L(L(carrier))),AND(steps,EQ(A(last,word,ZERO),L(B))));
  return E(A(select,carrier,EA(IN(seed,L(L(rim))),goal)));
}
GET(require_map_disk_node_region,"mapDiskNodeRegion",2,disk_node_region)

static Symbol disk_edge_interior(DefinitionState *s){
  Operations o=operations(s);Symbol region=require_map_disk_node_region(s),select=require_select(s),
    normal=require_to_list(s),image=require_function_image(s);
  const DefinitionExpr *rim=U(image,U(normal,R(Y)));
  return E(A(select,A(region,R(X),R(Y)),NOT(IN(B,L(rim)))));
}
GET(require_map_disk_edge_interior,"mapDiskEdgeInterior",2,disk_edge_interior)

static Symbol snip_map(DefinitionState *s,bool remainder){
  Operations o=operations(s);Symbol ctor=require_map_from_edge_node(s),darts=require_map_darts(s),node=require_map_node(s),
    edge=require_map_edge(s),inverse=require_inverse(s),ring=require_ring_cyclic_successor(s),
    region=require_map_disk_node_region(s),interior=require_map_disk_edge_interior(s),select=require_select(s),
    restrictGraph=require_graph_restrict(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *m=R(X),*r=R(Y),*d=U(darts,m),*inside=A(region,m,r),*core=A(interior,m,r);
  const DefinitionExpr *originalE=U(edge,m),*originalN=U(node,m),*cycle=U(ring,r);
  if(!remainder){
    const DefinitionExpr *e=A(join,A(restrictGraph,originalE,core),cycle),*n=A(restrictGraph,originalN,inside);
    return E(U(ctor,PAIR(inside,PAIR(e,n))));
  }
  const DefinitionExpr *carrier=A(select,d,NOT(IN(B,L(core)))),*outside=A(select,d,NOT(IN(B,L(inside))));
  const DefinitionExpr *e=A(restrictGraph,originalE,carrier),*n=A(join,A(restrictGraph,originalN,outside),U(inverse,cycle));
  return E(U(ctor,PAIR(carrier,PAIR(e,n))));
}
static Symbol snip_disk(DefinitionState *s){return snip_map(s,false);}
static Symbol snip_remainder(DefinitionState *s){return snip_map(s,true);}
GET(require_map_snip_disk,"mapSnipDisk",2,snip_disk)
GET(require_map_snip_remainder,"mapSnipRemainder",2,snip_remainder)
/* X=ambient, Y=(embedded node region,oriented rim). */
static Symbol perimeter_complement(DefinitionState *s){
  Operations o=operations(s);Symbol ctor=require_map_from_edge_node(s),darts=require_map_darts(s),node=require_map_node(s),edge=require_map_edge(s),
    restrictGraph=require_graph_restrict(s),inverse=require_inverse(s),cycle=require_ring_cyclic_successor(s),
    normal=require_to_list(s),image=require_function_image(s),select=require_select(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *m=R(X),*inside=P0(R(Y)),*rim=P1(R(Y)),*Rim=U(image,U(normal,rim)),*D=U(darts,m);
  const DefinitionExpr *core=A(select,inside,NOT(IN(B,L(Rim)))),*outside=A(select,D,NOT(IN(B,L(inside))));
  const DefinitionExpr *carrier=A(select,D,NOT(IN(B,L(core))));
  const DefinitionExpr *e=A(restrictGraph,U(edge,m),carrier),*n=A(join,A(restrictGraph,U(node,m),outside),U(inverse,U(cycle,rim)));
  return E(U(ctor,PAIR(carrier,PAIR(e,n))));
}
GET(require_map_perimeter_complement,"mapPerimeterComplement",2,perimeter_complement)

static Symbol snip_patch(DefinitionState *s){
  Operations o=operations(s);Symbol graph=require_function_graph(s),darts=require_map_darts(s),list=require_to_list(s),
    disk=require_map_snip_disk(s),remainder=require_map_snip_remainder(s),reverse=four_color_patch_require(s,PATCH_REVERSE_LIST);
  const DefinitionExpr *m=R(X),*r=U(list,R(Y)),*a=A(disk,m,R(Y)),*b=A(remainder,m,R(Y));
  const DefinitionExpr *hd=A(graph,U(darts,a),B),*hr=A(graph,U(darts,b),B);
  return E(PAIR(m,PAIR(PAIR(a,PAIR(hd,r)),PAIR(b,PAIR(hr,U(reverse,r))))));
}
GET(require_map_snip_patch,"mapSnipPatch",2,snip_patch)

static Symbol reverse_representative(DefinitionState *s){
  Operations o=operations(s);Symbol region=require_map_disk_node_region(s),edge=require_map_edge(s),
    successor=require_ring_cyclic_successor(s),at=require_graph_apply(s);
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*a=A(region,m,r);
  return E(ITE(IN(x,a),x,A(at,U(successor,r),A(at,U(edge,m),x))));
}
GET(require_map_snip_reverse_representative,"mapSnipReverseRepresentative",2,reverse_representative)

static Symbol reverse_extend_coloring(DefinitionState *s){
  Operations o=operations(s);Symbol representative=require_map_snip_reverse_representative(s),clamp=require_to_four_color(s),
    reverse=require_map_mirror_ring(s),remainder=require_map_snip_remainder(s),darts=require_map_darts(s),
    graph=require_function_graph(s),at=require_graph_apply(s);
  const DefinitionExpr *m=V0,*r=V1,*side=A(remainder,m,A(reverse,m,r));
  const DefinitionExpr *value=U(clamp,A(at,L(R(Y)),A(representative,L(R(X)),B)));
  return E(A(graph,U(darts,side),value));
}
GET(require_map_snip_reverse_extend_coloring,"mapSnipReverseExtendColoring",2,reverse_extend_coloring)

static Symbol disk_face_region(DefinitionState *s,bool outside){
  Operations o=operations(s);Symbol region=require_map_disk_node_region(s),band=require_map_face_band(s),
    darts=require_map_darts(s),select=require_select(s);
  const DefinitionExpr *m=R(X),*r=R(Y),*disk=A(region,m,r),*offBand=NOT(IN(B,L(A(band,m,r))));
  const DefinitionExpr *carrier=outside?U(darts,m):disk;
  const DefinitionExpr *body=outside?AND(NOT(IN(B,L(disk))),offBand):offBand;
  return E(A(select,carrier,body));
}
static Symbol disk_face_interior(DefinitionState *s){return disk_face_region(s,false);}
static Symbol disk_face_exterior(DefinitionState *s){return disk_face_region(s,true);}
GET(require_map_disk_face_interior,"mapDiskFaceInterior",2,disk_face_interior)
GET(require_map_disk_face_exterior,"mapDiskFaceExterior",2,disk_face_exterior)

static Symbol nontrivial_ring(DefinitionState *s){
  Operations o=operations(s);Symbol image=definition_symbol(s,"set.Image"),card=require_nat_cardinality(s),
    orbit=require_map_face_orbit(s),inside=require_map_disk_face_interior(s),outside=require_map_disk_face_exterior(s),
    natural=require_to_nat(s);
  const DefinitionExpr *m=V0,*r=V1,*body=A(orbit,L(m),B),*threshold=U(natural,R(Y));
  const DefinitionExpr *in=U(card,A(image,A(inside,m,r),body)),*out=U(card,A(image,A(outside,m,r),body));
  return E(AND(IN(threshold,in),IN(threshold,out)));
}
GET(require_map_nontrivial_ring,"mapNontrivialRing",2,nontrivial_ring)
