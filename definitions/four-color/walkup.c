#include "internal.h"
#include "walkup.h"

static Symbol delete_carrier(DefinitionState *s){
  Operations o=operations(s);Symbol select=require_select(s);
  return E(A(select,R(X),NOT(EQ(B,L(R(Y))))));
}
GET(require_delete_dart_carrier,"deleteDartCarrier",2,delete_carrier)

static Symbol skip_permutation(DefinitionState *s){
  Operations o=operations(s);Symbol graph=require_function_graph(s),at=require_graph_apply(s);
  Symbol carrier=require_delete_dart_carrier(s);
  const DefinitionExpr *value=A(at,L(V1),B),*replacement=A(at,L(V1),L(R(Y)));
  return E(A(graph,A(carrier,V0,R(Y)),ITE(EQ(value,L(R(Y))),replacement,value)));
}
GET(require_permutation_skip,"permutationSkip",2,skip_permutation)

static Symbol walkup_edge_graph(DefinitionState *s){
  Operations o=operations(s);Symbol graph=require_function_graph(s),at=require_graph_apply(s);
  Symbol live=require_delete_dart_carrier(s);
  const DefinitionExpr *e=L(P0(V1)),*n=L(P0(P1(V1))),*f=L(P1(P1(V1))),*z=L(R(Y));
  const DefinitionExpr *ex=A(at,e,B),*ez=A(at,e,z),*fex=A(at,f,ex),*enz=A(at,e,A(at,n,z));
  const DefinitionExpr *body=ITE(EQ(ez,z),ex,ITE(EQ(fex,z),ez,ITE(EQ(ex,z),enz,ex)));
  return E(A(graph,A(live,V0,R(Y)),body));
}
GET(require_walkup_edge_graph,"walkupEdgeGraph",2,walkup_edge_graph)

static Symbol map_walkup_edge(DefinitionState *s){
  Operations o=operations(s);Symbol skip=require_permutation_skip(s),live=require_delete_dart_carrier(s);
  Symbol edge=require_walkup_edge_graph(s);
  const DefinitionExpr *d=V0,*z=R(Y),*e=A(edge,R(X),z);
  const DefinitionExpr *n=A(skip,PAIR(d,P0(P1(V1))),z),*f=A(skip,PAIR(d,P1(P1(V1))),z);
  return E(PAIR(A(live,d,z),PAIR(e,PAIR(n,f))));
}
GET(require_map_walkup_edge,"mapWalkupEdge",2,map_walkup_edge)
static Symbol suppress_two(DefinitionState *s){
  Operations o=operations(s);Symbol walk=require_map_walkup_edge(s),node=require_map_node(s),at=require_graph_apply(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*z=A(at,U(node,m),x);
  return E(A(walk,A(walk,m,x),z));
}
GET(require_map_suppress_two,"mapSuppressTwo",2,suppress_two)
static Symbol suppress_two_on(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
    darts=require_map_darts(s),node=require_map_node(s),at=require_graph_apply(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*n=U(node,m),*z=A(at,n,x);
  return E(AND(U(valid,m),AND(U(plain,m),AND(IN(x,U(darts,m)),AND(EQ(A(at,n,z),x),NOT(EQ(z,x)))))));
}
GET(require_map_suppress_two_on,"mapSuppressTwoOn",2,suppress_two_on)

static Symbol map_cycle_once(DefinitionState *s){
  Operations o=operations(s);
  const DefinitionExpr *e=P0(V1),*n=P0(P1(V1)),*f=P1(P1(V1));
  return E(PAIR(V0,PAIR(n,PAIR(f,e))));
}
GET(require_map_cycle_once,"mapCycleOnce",1,map_cycle_once)

static Symbol map_walkup_node(DefinitionState *s){
  Operations o=operations(s);Symbol cycle=require_map_cycle_once(s),walkup=require_map_walkup_edge(s);
  return E(U(cycle,U(cycle,A(walkup,U(cycle,R(X)),R(Y)))));
}
GET(require_map_walkup_node,"mapWalkupNode",2,map_walkup_node)

static Symbol map_walkup_face(DefinitionState *s){
  Operations o=operations(s);Symbol cycle=require_map_cycle_once(s),walkup=require_map_walkup_edge(s);
  return E(U(cycle,A(walkup,U(cycle,U(cycle,R(X))),R(Y))));
}
GET(require_map_walkup_face,"mapWalkupFace",2,map_walkup_face)

static Symbol map_paired_walkup(DefinitionState *s){
  Operations o=operations(s);Symbol node=require_map_walkup_node(s),edge=require_map_walkup_edge(s),
    at=require_graph_apply(s),edgeField=require_map_edge(s);
  const DefinitionExpr *m=R(X),*z=R(Y),*ez=A(at,U(edgeField,m),z);
  return E(A(edge,A(node,m,z),ez));
}
GET(require_map_paired_walkup,"mapPairedWalkup",2,map_paired_walkup)

static Symbol map_paired_perimeter(DefinitionState *s){
  Operations o=operations(s);Symbol at=require_graph_apply(s),edge=require_map_edge(s),
    node=require_map_node(s),face=require_map_face(s),cons=require_list_cons(s),list=require_to_list(s);
  const DefinitionExpr *m=V0,*z=V1,*tail=R(Y);
  const DefinitionExpr *ez=A(at,U(edge,m),z),*nz=A(at,U(node,m),z),*fz=A(at,U(face,m),z);
  const DefinitionExpr *nez=A(at,U(node,m),ez),*outside=A(cons,nez,A(cons,fz,A(cons,nz,tail)));
  return E(ITE(EQ(fz,z),U(list,tail),outside));
}
GET(require_map_paired_perimeter,"mapPairedPerimeter",2,map_paired_perimeter)

/* The endpoints are the two projections of Y; the map is X. */
static Symbol map_clink_endpoints(DefinitionState *s){
  Operations o=operations(s);Symbol at=require_graph_apply(s),n=require_map_node(s),f=require_map_face(s);
  const DefinitionExpr *x=P0(R(Y)),*y=P1(R(Y));
  return E(OR(EQ(A(at,U(n,R(X)),y),x),EQ(A(at,U(f,R(X)),x),y)));
}
GET(require_map_clink,"mapClink",2,map_clink_endpoints)
static Symbol map_clink_path(DefinitionState *s){
  Operations o=operations(s);Symbol path=require_list_path(s),link=require_map_clink(s);
  return E(A(path,R(Y),A(link,L(R(X)),B)));
}
GET(require_map_clink_path,"mapClinkPath",2,map_clink_path)
static Symbol map_clink_extension(DefinitionState *s){
  Operations o=operations(s);Symbol typed=require_is_list(s),prefix=require_list_prefix_of(s),
    cons=require_list_cons(s),norm=require_to_list(s),image=require_function_image(s),
    inj=require_injective_function(s),path=require_map_clink_path(s),last=require_list_last_or(s);
  const DefinitionExpr *seed=P0(R(Y)),*end=P1(R(Y)),*space=P0(seed),*root=P0(P1(seed)),*tail=P1(P1(seed));
  const DefinitionExpr *w=P0(end),*z=P1(end),*full=A(cons,root,w),*graph=U(norm,full);
  return E(AND(U(typed,w),AND(A(prefix,tail,w),AND(SUBSET(U(image,graph),space),
    AND(U(inj,graph),AND(A(path,R(X),full),EQ(A(last,w,root),z)))))));
}
GET(require_map_clink_extension,"mapClinkExtension",2,map_clink_extension)

static Symbol map_face_involution_on(DefinitionState *s){
  Operations o=operations(s);Symbol at=require_graph_apply(s),face=require_map_face(s);
  const DefinitionExpr *f=L(U(face,R(X))),*y=A(at,f,B);
  return E(AI(IN(B,L(R(Y))),AND(EQ(A(at,f,y),B),NOT(EQ(y,B)))));
}
GET(require_map_face_involution_on,"mapFaceInvolutionOn",2,map_face_involution_on)

static Symbol map_face_pair_in_list(DefinitionState *s){
  Operations o=operations(s);Symbol at=require_graph_apply(s),face=require_map_face(s),norm=require_to_list(s),image=require_function_image(s);
  const DefinitionExpr *range=L(U(image,U(norm,R(Y)))),*y=A(at,L(U(face,R(X))),B);
  return E(EA(IN(B,range),IN(y,range)));
}
GET(require_map_face_pair_in_list,"mapFacePairInList",2,map_face_pair_in_list)

static Symbol map_edge_path_inside(DefinitionState *s){
  Operations o=operations(s);Symbol at=require_graph_apply(s),edge=require_map_edge(s),path=require_list_path(s),
    norm=require_to_list(s),image=require_function_image(s),inj=require_injective_function(s);
  const DefinitionExpr *body=EQ(A(at,L(U(edge,R(X))),P0(B)),P1(B)),*w=P1(R(Y)),*graph=U(norm,w);
  return E(AND(SUBSET(U(image,graph),P0(R(Y))),AND(U(inj,graph),A(path,w,body))));
}
GET(require_map_edge_path_inside,"mapEdgePathInside",2,map_edge_path_inside)

static Symbol map_face_pair_seed(DefinitionState *s){
  Operations o=operations(s);Symbol at=require_graph_apply(s),face=require_map_face(s),norm=require_to_list(s),
    image=require_function_image(s),cons=require_list_cons(s),pairFound=require_map_face_pair_in_list(s),
    linear=require_map_edge_path_inside(s);
  const DefinitionExpr *x=P0(P1(R(Y))),*t=P1(P1(R(Y))),*w=A(cons,x,t),*v=A(at,U(face,R(X)),x);
  return E(AND(A(linear,R(X),PAIR(P0(R(Y)),w)),AND(IN(v,U(image,U(norm,t))),NOT(A(pairFound,R(X),t)))));
}
GET(require_map_face_pair_seed,"mapFacePairSeed",2,map_face_pair_seed)

static Symbol map_face_pair_segment(DefinitionState *s){
  Operations o=operations(s);Symbol at=require_graph_apply(s),face=require_map_face(s),edge=require_map_edge(s),
    inv=require_inverse(s),view=require_to_list(s),im=require_function_image(s),cons=require_list_cons(s),
    typed=require_is_list(s),inj=require_injective_function(s),clink=require_map_clink_path(s),last=require_list_last_or(s);
  const DefinitionExpr *m=R(X),*data=R(Y),*area=P0(data),*t=P0(P1(data)),*d=P1(P1(data));
  const DefinitionExpr *start=P0(P0(d)),*v=P1(P0(d)),*U0=P0(P1(d)),*p=P1(P1(d));
  const DefinitionExpr *f=U(face,m),*root=A(at,f,start),*u=A(at,f,v),*q=A(cons,root,p);
  const DefinitionExpr *range=U(im,U(view,q)),*source=U(im,U(view,t)),*mate=A(at,L(f),B);
  const DefinitionExpr *back=A(at,L(U(inv,U(edge,m))),B);
  const DefinitionExpr *segment=AND(SUBSET(U0,source),AND(IN(v,U0),AI(IN(B,L(U0)),OR(EQ(B,L(start)),IN(back,L(U0))))));
  const DefinitionExpr *letters=AND(OR(IN(B,L(source)),IN(mate,L(source))),OR(EQ(B,L(u)),IN(mate,L(range))));
  const DefinitionExpr *walk=AND(U(typed,p),AND(SUBSET(range,area),AND(U(inj,U(view,q)),A(clink,m,q))));
  return E(AND(segment,AND(walk,AND(EQ(A(last,p,root),u),AND(NOT(IN(v,range)),AI(IN(B,L(range)),letters))))));
}
GET(require_map_face_pair_segment,"mapFacePairSegment",2,map_face_pair_segment)

static Symbol map_face_segment_claim(DefinitionState *s){
  Operations o=operations(s);Symbol linear=require_map_edge_path_inside(s),pairFound=require_map_face_pair_in_list(s),
    segment=require_map_face_pair_segment(s),at=require_graph_apply(s),norm=require_to_list(s),image=require_function_image(s);
  const DefinitionExpr *m=R(X),*S=P0(R(Y)),*t=P1(R(Y)),*a=A(at,U(norm,t),ZERO);
  const DefinitionExpr *guard=AND(A(linear,L(m),L(R(Y))),AND(NOT(A(pairFound,L(m),L(t))),IN(B,L(U(image,U(norm,t))))));
  const DefinitionExpr *result=A(segment,L(L(m)),PAIR(L(L(S)),PAIR(L(L(t)),PAIR(PAIR(L(L(a)),L(B)),B))));
  return E(AI(guard,EA(result,ONE)));
}
GET(require_map_face_segment_claim,"mapFaceSegmentClaim",2,map_face_segment_claim)
static Symbol map_moebius_path(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),node=require_map_node(s),
    inverse=require_inverse(s),at=require_graph_apply(s),typed=require_is_list(s),
    cons=require_list_cons(s),last=require_list_last_or(s),image=require_function_image(s),norm=require_to_list(s),
    inj=require_injective_function(s),clink=require_map_clink_path(s),ordered=require_list_ordered_occurrence(s);
  const DefinitionExpr *m=R(X),*x=P0(R(Y)),*p=P1(R(Y)),*n=U(node,m),*w=A(cons,x,p);
  const DefinitionExpr *terminal=A(last,p,x),*t=A(at,U(inverse,n),terminal),*next=A(at,n,x);
  return E(AND(U(typed,p),AND(SUBSET(U(image,U(norm,w)),U(darts,m)),
    AND(U(inj,U(norm,w)),AND(A(clink,m,w),A(ordered,p,PAIR(t,next)))))));
}
GET(require_map_moebius_path,"mapMoebiusPath",2,map_moebius_path)
static Symbol map_jordan(DefinitionState *s){
  Operations o=operations(s);Symbol path=require_map_moebius_path(s);
  return E(AI(A(path,L(R(X)),B),ZERO));
}
GET(require_map_jordan,"mapJordan",1,map_jordan)
static Symbol map_jordan_below(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),
    darts=require_map_darts(s),size=require_nat_cardinality(s),jordan=require_map_jordan(s);
  const DefinitionExpr *guard=AND(U(valid,B),AND(U(planar,B),IN(U(size,U(darts,B)),L(R(X)))));
  return E(AI(guard,U(jordan,B)));
}
GET(require_map_jordan_below,"mapJordanBelow",1,map_jordan_below)

static Symbol walkup_loop(DefinitionState *s){
  Operations o=operations(s);Symbol at=require_graph_apply(s);
  const DefinitionExpr *z=R(Y),*e=A(at,P0(V1),z),*n=A(at,P0(P1(V1)),z),*f=A(at,P1(P1(V1)),z);
  return E(OR(EQ(e,z),OR(EQ(n,z),EQ(f,z))));
}
GET(require_walkup_loop,"walkupLoop",2,walkup_loop)

static Symbol walkup_cross_edge(DefinitionState *s){
  Operations o=operations(s);Symbol at=require_graph_apply(s),orbit=require_finite_orbit(s);
  const DefinitionExpr *z=R(Y),*n=A(at,P0(P1(V1)),z);
  return E(IN(z,A(orbit,PAIR(V0,P0(V1)),n)));
}
GET(require_walkup_cross_edge,"walkupCrossEdge",2,walkup_cross_edge)

static Symbol walkup_barb(DefinitionState *s){
  Operations o=operations(s);Symbol at=require_graph_apply(s);
  const DefinitionExpr *z=R(Y),*e=A(at,P0(V1),z),*n=A(at,P0(P1(V1)),z),*f=A(at,P1(P1(V1)),z);
  return E(AND(EQ(e,z),AND(EQ(n,z),EQ(f,z))));
}
GET(require_walkup_barb,"walkupBarb",2,walkup_barb)

static Symbol affected_region(DefinitionState *s){
  Operations o=operations(s);Symbol comp=require_map_component(s),drop=require_delete_dart_carrier(s);
  return E(A(drop,A(comp,R(X),R(Y)),R(Y)));
}
GET(require_walkup_affected_region,"walkupAffectedRegion",2,affected_region)

static Symbol affected_components(DefinitionState *s){
  Operations o=operations(s);Symbol comp=require_map_component(s),region=require_walkup_affected_region(s),
    walkup=require_map_walkup_edge(s),image=definition_symbol(s,"set.Image");
  return E(A(image,A(region,R(X),R(Y)),A(comp,L(A(walkup,R(X),R(Y))),B)));
}
GET(require_walkup_affected_components,"walkupAffectedComponents",2,affected_components)

static Symbol walkup_disconnected(DefinitionState *s){
  Operations o=operations(s);Symbol family=require_walkup_affected_components(s),
    card=require_nat_cardinality(s),succ=require_successor(s);
  return E(IN(U(succ,ZERO),U(card,A(family,R(X),R(Y)))));
}
GET(require_walkup_disconnected,"walkupDisconnected",2,walkup_disconnected)

static Symbol map_euler_left(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),components=require_map_components(s),
    card=require_nat_cardinality(s),add=require_integer_add(s);
  const DefinitionExpr *d=U(card,U(darts,R(X))),*k=U(card,U(components,R(X)));
  return E(A(add,d,A(add,k,k)));
}
GET(require_map_euler_left,"mapEulerLeft",1,map_euler_left)

static Symbol map_euler_right(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),family=require_orbit_family(s),
    edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),
    card=require_nat_cardinality(s),add=require_integer_add(s);
  const DefinitionExpr *m=R(X),*d=U(darts,m);
  const DefinitionExpr *e=U(card,A(family,d,U(edge,m))),*n=U(card,A(family,d,U(node,m)));
  const DefinitionExpr *f=U(card,A(family,d,U(face,m)));
  return E(A(add,A(add,e,n),f));
}
GET(require_map_euler_right,"mapEulerRight",1,map_euler_right)

static Symbol walkup_correction(DefinitionState *s){
  Operations o=operations(s);Symbol loop=require_walkup_loop(s),barb=require_walkup_barb(s),
    two=definition_symbol(s,"set.Two");
  return E(ITE(A(loop,V0,V1),ITE(A(barb,V0,V1),R(two),ONE),ITE(R(Y),ZERO,ONE)));
}
GET(require_walkup_correction,"walkupCorrection",2,walkup_correction)

static Symbol successor_swap(DefinitionState *s){
  Operations o=operations(s);Symbol at=require_graph_apply(s);
  const DefinitionExpr *p=L(P0(V1)),*q=L(P1(V1)),*a=L(P0(R(Y))),*b=L(P1(R(Y)));
  const DefinitionExpr *value=ITE(EQ(B,a),A(at,p,b),ITE(EQ(B,b),A(at,p,a),A(at,p,B)));
  return E(AI(IN(B,L(V0)),EQ(A(at,q,B),value)));
}
GET(require_permutation_successor_swap,"permutationSuccessorSwap",2,successor_swap)
