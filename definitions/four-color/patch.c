#include "internal.h"
#include "contracts.h"
#include "embedding.h"
#include "masks.h"
#include "patch.h"

static Symbol ambient(DefinitionState *s) {
  Operations o=operations(s);
  return E(V0);
}

static Symbol side_field(DefinitionState *s,bool remainder,unsigned field) {
  Operations o=operations(s);
  const DefinitionExpr *side=remainder?P1(V1):P0(V1);
  const DefinitionExpr *selected=field==0?P0(side):field==1?P0(P1(side)):P1(P1(side));
  return E(selected);
}
static Symbol disk_map(DefinitionState *s){return side_field(s,false,0);}
static Symbol disk_injection(DefinitionState *s){return side_field(s,false,1);}
static Symbol disk_boundary(DefinitionState *s){return side_field(s,false,2);}
static Symbol remainder_map(DefinitionState *s){return side_field(s,true,0);}
static Symbol remainder_injection(DefinitionState *s){return side_field(s,true,1);}
static Symbol remainder_boundary(DefinitionState *s){return side_field(s,true,2);}

static Symbol mapped_boundary(DefinitionState *s,bool remainder) {
  Operations o=operations(s);
  Symbol map=require_list_map(s),at=require_graph_apply(s);
  Symbol injection=four_color_patch_require(s,remainder?PATCH_REMAINDER_INJECTION:PATCH_DISK_INJECTION);
  Symbol boundary=four_color_patch_require(s,remainder?PATCH_REMAINDER_BOUNDARY:PATCH_DISK_BOUNDARY);
  return E(A(map,U(boundary,R(X)),A(at,L(U(injection,R(X))),B)));
}
static Symbol disk_image_boundary(DefinitionState *s){return mapped_boundary(s,false);}
static Symbol remainder_image_boundary(DefinitionState *s){return mapped_boundary(s,true);}

static Symbol reverse_list(DefinitionState *s) {
  Operations o=operations(s);
  Symbol graph=require_function_graph(s),list=require_to_list(s),len=require_list_length(s),
    at=require_graph_apply(s),reverse=require_color_reverse_index(s);
  const DefinitionExpr *word=U(list,R(X)),*n=U(len,word);
  return E(A(graph,n,A(at,L(word),A(reverse,L(n),B))));
}

static Symbol valid_patch(DefinitionState *s) {
  Operations o=operations(s);
  Symbol ambient=four_color_patch_require(s,PATCH_AMBIENT),valid=require_is_finite_map(s),
    darts=require_map_darts(s),inj=require_injective_function(s),dom=require_function_domain(s),
    image=require_function_image(s),edge=require_map_edge(s),node=require_map_node(s),
    at=require_graph_apply(s),list=require_to_list(s),select=require_select(s),
    simple=require_map_simple_edge_cycle(s),perimeter=require_map_node_perimeter(s),
    reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),join=definition_symbol(s,"set.Union2");
  Symbol fields[8];
  for(unsigned i=0;i<8;++i)fields[i]=four_color_patch_require(s,PATCH_DISK_MAP+i);
  const DefinitionExpr *Amap=U(ambient,R(X)),*Aset=U(darts,Amap),
    *disk=U(fields[0],R(X)),*hd=U(fields[1],R(X)),*bd=U(fields[2],R(X)),
    *rem=U(fields[3],R(X)),*hr=U(fields[4],R(X)),*br=U(fields[5],R(X)),
    *mappedD=U(fields[6],R(X)),*mappedR=U(fields[7],R(X));
  const DefinitionExpr *d=U(darts,disk),*r=U(darts,rem),*H=U(image,hd),*J=U(image,hr);
  const DefinitionExpr *diskInjection=AND(U(inj,hd),AND(EQ(U(dom,hd),d),SUBSET(H,Aset)));
  const DefinitionExpr *remInjection=AND(U(inj,hr),AND(EQ(U(dom,hr),r),SUBSET(J,Aset)));
  const DefinitionExpr *cycles=AND(A(simple,disk,bd),AND(A(perimeter,rem,br),EQ(mappedR,U(reverse,mappedD))));
  const DefinitionExpr *outside=A(select,Aset,NOT(IN(B,L(H))));
  const DefinitionExpr *remainder=EQ(J,A(join,outside,U(image,mappedD)));

  const DefinitionExpr *xd=A(at,L(hd),B),*xr=A(at,L(hr),B);
  const DefinitionExpr *diskEdge=AI(AND(IN(B,L(d)),NOT(IN(B,L(U(image,U(list,bd)))))),
    EQ(A(at,L(hd),A(at,L(U(edge,disk)),B)),A(at,L(U(edge,Amap)),xd)));
  const DefinitionExpr *diskNode=AI(IN(B,L(d)),
    EQ(A(at,L(hd),A(at,L(U(node,disk)),B)),A(at,L(U(node,Amap)),xd)));
  const DefinitionExpr *remEdge=AI(IN(B,L(r)),
    EQ(A(at,L(hr),A(at,L(U(edge,rem)),B)),A(at,L(U(edge,Amap)),xr)));
  const DefinitionExpr *remNode=AI(AND(IN(B,L(r)),NOT(IN(B,L(U(image,U(list,br)))))),
    EQ(A(at,L(hr),A(at,L(U(node,rem)),B)),A(at,L(U(node,Amap)),xr)));
  const DefinitionExpr *maps=AND(U(valid,Amap),AND(U(valid,disk),U(valid,rem)));
  return E(AND(maps,AND(AND(diskInjection,remInjection),
    AND(cycles,AND(remainder,AND(diskEdge,AND(diskNode,AND(remEdge,remNode))))))));
}

/* The attached disk darts lie in faces meeting the given remainder face
 * at a seam dart. X is a patch and Y is the remainder face class. */
static Symbol disk_faces_at_remainder_face(DefinitionState *s){
  Operations o=operations(s);Symbol d=four_color_patch_require(s,PATCH_DISK_MAP),rd=four_color_patch_require(s,PATCH_DISK_BOUNDARY),
    hd=four_color_patch_require(s,PATCH_DISK_INJECTION),hr=four_color_patch_require(s,PATCH_REMAINDER_INJECTION),
    image=definition_symbol(s,"set.Image"),range=require_function_image(s),normal=require_to_list(s),
    darts=require_map_darts(s),at=require_graph_apply(s),orbit=require_map_face_orbit(s),select=require_select(s);
  const DefinitionExpr *p=R(X),*disk=U(d,p),*rim=U(range,U(normal,U(rd,p))),*tag=U(hd,p);
  const DefinitionExpr *rImage=A(image,R(Y),A(at,L(U(hr,p)),B));
  const DefinitionExpr *cross=IN(A(at,L(L(tag)),B),L(L(rImage))),*same=IN(L(B),A(orbit,L(L(disk)),B));
  const DefinitionExpr *attached=EA(IN(B,L(L(rim))),AND(cross,same));
  return E(A(select,U(darts,disk),attached));
}
GET(require_patch_disk_faces_at_remainder_face,"patchDiskFacesAtRemainderFace",2,disk_faces_at_remainder_face)

/* X is a patch, Y is a pair of arbitrary coloring objects. */
static Symbol color_agreement(DefinitionState *s) {
  Operations o=operations(s);
  Symbol darts=require_map_darts(s),at=require_graph_apply(s),color=require_to_four_color(s);
  Symbol disk=four_color_patch_require(s,PATCH_DISK_MAP),rem=four_color_patch_require(s,PATCH_REMAINDER_MAP);
  Symbol hd=four_color_patch_require(s,PATCH_DISK_INJECTION),hr=four_color_patch_require(s,PATCH_REMAINDER_INJECTION);
  const DefinitionExpr *x=P0(B),*y=P1(B);
  const DefinitionExpr *typed=AND(IN(x,L(U(darts,U(disk,R(X))))),IN(y,L(U(darts,U(rem,R(X))))));
  const DefinitionExpr *meet=EQ(A(at,L(U(hd,R(X))),x),A(at,L(U(hr,R(X))),y));
  return E(AI(AND(typed,meet),EQ(U(color,A(at,L(P0(R(Y))),x)),U(color,A(at,L(P1(R(Y))),y)))));
}

static Symbol glue_coloring(DefinitionState *s) {
  Operations o=operations(s);
  Symbol graph=require_function_graph(s),darts=require_map_darts(s),image=require_function_image(s),
    at=require_graph_apply(s),color=require_to_four_color(s),inverse=require_inverse(s);
  Symbol ambient=four_color_patch_require(s,PATCH_AMBIENT);
  Symbol hd=four_color_patch_require(s,PATCH_DISK_INJECTION),hr=four_color_patch_require(s,PATCH_REMAINDER_INJECTION);
  const DefinitionExpr *d=U(hd,R(X)),*r=U(hr,R(X)),*disk=A(at,L(U(inverse,d)),B),*rem=A(at,L(U(inverse,r)),B);
  const DefinitionExpr *inside=IN(B,L(U(image,d)));
  const DefinitionExpr *choose=ITE(inside,U(color,A(at,L(P0(R(Y))),disk)),U(color,A(at,L(P1(R(Y))),rem)));
  return E(A(graph,U(darts,U(ambient,R(X))),choose));
}

static Symbol restrict_coloring(DefinitionState *s,bool remainder) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),darts=require_map_darts(s),
    at=require_graph_apply(s),color=require_to_four_color(s);
  Symbol map=four_color_patch_require(s,remainder?PATCH_REMAINDER_MAP:PATCH_DISK_MAP);
  Symbol injection=four_color_patch_require(s,remainder?PATCH_REMAINDER_INJECTION:PATCH_DISK_INJECTION);
  const DefinitionExpr *source=A(at,L(U(injection,R(X))),B);
  return E(A(graph,U(darts,U(map,R(X))),U(color,A(at,L(R(Y)),source))));
}
static Symbol restrict_disk(DefinitionState *s){return restrict_coloring(s,false);}
static Symbol restrict_remainder(DefinitionState *s){return restrict_coloring(s,true);}

/* The same clamped coloring convention is used for both sides. */
static Symbol boundary_colors(DefinitionState *s) {
  Operations o=operations(s);Symbol map=require_list_map(s),at=require_graph_apply(s),color=require_to_four_color(s);
  return E(A(map,R(X),U(color,A(at,L(R(Y)),B))));
}

static Symbol trace_compatible(DefinitionState *s) {
  Operations o=operations(s);Symbol color=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),
    bd=four_color_patch_require(s,PATCH_DISK_BOUNDARY),br=four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY),
    trace=require_color_trace(s),reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),rotate=require_list_rotate_once(s);
  const DefinitionExpr *d=A(color,U(bd,R(X)),P0(R(Y))),*r=A(color,U(br,R(X)),P1(R(Y)));
  const DefinitionExpr *reflected=U(rotate,U(reverse,U(trace,d)));
  return E(EQ(U(trace,r),reflected));
}

static Symbol aligned_disk_coloring(DefinitionState *s) {
  Operations o=operations(s);Symbol color=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),
    bd=four_color_patch_require(s,PATCH_DISK_BOUNDARY),br=four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY),
    reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),at=require_graph_apply(s),
    xor=require_four_color_xor(s),shift=require_map_xor_coloring(s),
    disk=four_color_patch_require(s,PATCH_DISK_MAP);
  const DefinitionExpr *d=A(color,U(bd,R(X)),P0(R(Y))),*r=A(color,U(br,R(X)),P1(R(Y)));
  const DefinitionExpr *delta=A(xor,A(at,U(reverse,d),ZERO),A(at,r,ZERO));
  return E(A(shift,U(disk,R(X)),PAIR(delta,P0(R(Y)))));
}

Symbol four_color_patch_require(DefinitionState *s,unsigned op) {
  static const DefinitionRecipe recipes[]={
#define PATCH(name,body) {"definition.fourcolor.patch." name ".v1",name,1,0,body,NULL}
    PATCH("patchAmbient",ambient),PATCH("patchDiskMap",disk_map),
    PATCH("patchDiskInjection",disk_injection),PATCH("patchDiskBoundary",disk_boundary),
    PATCH("patchRemainderMap",remainder_map),PATCH("patchRemainderInjection",remainder_injection),
    PATCH("patchRemainderBoundary",remainder_boundary),
    PATCH("patchDiskImageBoundary",disk_image_boundary),PATCH("patchRemainderImageBoundary",remainder_image_boundary),
    PATCH("patchReverseList",reverse_list),PATCH("patchValid",valid_patch),
    {"definition.fourcolor.patch.patchColorAgreement.v1","patchColorAgreement",2,0,color_agreement,NULL},
    {"definition.fourcolor.patch.patchGlueColoring.v1","patchGlueColoring",2,0,glue_coloring,NULL},
    {"definition.fourcolor.patch.patchRestrictDisk.v1","patchRestrictDisk",2,0,restrict_disk,NULL},
    {"definition.fourcolor.patch.patchRestrictRemainder.v1","patchRestrictRemainder",2,0,restrict_remainder,NULL},
    {"definition.fourcolor.patch.patchBoundaryColors.v1","patchBoundaryColors",2,0,boundary_colors,NULL},
    {"definition.fourcolor.patch.patchTraceCompatible.v1","patchTraceCompatible",2,0,trace_compatible,NULL},
    {"definition.fourcolor.patch.patchAlignedDiskColoring.v1","patchAlignedDiskColoring",2,0,aligned_disk_coloring,NULL}
#undef PATCH
  };
  definitions_require(op<PATCH_OPS,"finite patch operation");
  return definition_require(s,&recipes[op]);
}
