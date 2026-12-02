#include "contracts.h"
#include "definitions/boolean-support.h"
#include "bulk-tables.h"
#include "boundary-input.h"
#include "definitions/pairs.h"
#include "embedding.h"
#include "snip.h"
#include "sew.h"
#include "witnesses.h"
#include "decoded.h"
#include "color-constraints.h"
#include "color-bits.h"
#include "matching-code.h"
#include "masks.h"
#include "interpreters.h"
#include "flips.h"
#include <string.h>
#include "internal.h"
#include "replacements.h"
#include "spoke.h"
#include "assembly.h"
#include "charge-total.h"
#include "structure.h"
#include "encoding.h"
#include "occurrence-input.h"
#include "occurrence-cone.h"
#include "semantic-input.h"
#include "exclusion.h"
#include "reflection.h"
#include "patch.h"
#include "parts.h"
#include "part-split.h"
#include "presentation-logic.h"
#include "part-map.h"
#include "discharge-score.h"
#include "hubcap-assembly.h"
#include "uniform-bound.h"
#include "presentation-root.h"
#include "semantic-bound.h"
#include "semantic-rules.h"
#include "quiz-geometry.h"
#include "quiz-support.h"
#include "walkup.h"

/* For one-dart deletion X=(D,(p,z)) and Y is the dart being read. */
static Symbol permutation_skip_law(DefinitionState *s,unsigned kind){
 Operations o=operations(s);Symbol carrier=require_delete_dart_carrier(s),skip=require_permutation_skip(s),
   at=require_graph_apply(s),perm=require_permutation_on(s),inv=require_inverse(s);
 const DefinitionExpr *d=V0,*p=P0(V1),*z=P1(V1),*x=R(Y),*live=A(carrier,d,z);
 const DefinitionExpr *g=A(skip,PAIR(d,p),z),*on=IN(x,live),*y=A(at,g,x),*current=A(at,p,x);
 if(kind==0)return E(EQ(on,AND(IN(x,d),NOT(EQ(x,z)))));
 if(kind==1)return E(IMP(on,EQ(y,ITE(EQ(current,z),A(at,p,z),current))));
 const DefinitionExpr *typed=AND(A(perm,d,p),IN(z,d));
 if(kind==2)return E(IMP(AND(typed,on),IN(y,live)));
 if(kind==7)return E(IMP(AND(AND(typed,on),EQ(A(at,p,z),z)),EQ(y,current)));
 if(kind==8)return E(IMP(AND(AND(typed,on),EQ(current,z)),
   AND(EQ(y,A(at,p,z)),IN(A(at,p,z),live))));
 if(kind==9)return E(IMP(AND(on,NOT(EQ(current,z))),EQ(y,current)));
 const DefinitionExpr *back=A(skip,PAIR(d,U(inv,p)),z);
 if(kind==3)return E(IMP(AND(typed,on),EQ(A(at,back,y),x)));
 const DefinitionExpr *finite=AND(U(require_finite(s),d),typed);
 if(kind==4)return E(IMP(finite,A(perm,live,g)));
 if(kind==5)return E(IMP(finite,EQ(U(inv,g),back)));
 Symbol orbit=require_finite_orbit(s);
 const DefinitionExpr *old=A(orbit,PAIR(d,p),x),*newOrbit=A(orbit,PAIR(live,g),x);
 return E(IMP(AND(finite,on),EQ(newOrbit,A(carrier,old,z))));
}
static Symbol delete_dart_member(DefinitionState *s){return permutation_skip_law(s,0);}
static Symbol permutation_skip_value(DefinitionState *s){return permutation_skip_law(s,1);}
static Symbol permutation_skip_closed(DefinitionState *s){return permutation_skip_law(s,2);}
static Symbol permutation_skip_left_inverse(DefinitionState *s){return permutation_skip_law(s,3);}
static Symbol permutation_skip_valid(DefinitionState *s){return permutation_skip_law(s,4);}
static Symbol permutation_skip_inverse(DefinitionState *s){return permutation_skip_law(s,5);}
static Symbol permutation_skip_orbit(DefinitionState *s){return permutation_skip_law(s,6);}
static Symbol permutation_skip_fixed(DefinitionState *s){return permutation_skip_law(s,7);}
static Symbol permutation_skip_bypass(DefinitionState *s){return permutation_skip_law(s,8);}
static Symbol permutation_skip_unchanged(DefinitionState *s){return permutation_skip_law(s,9);}
static Symbol permutation_skip_singleton(DefinitionState *s){
 Operations o=operations(s);Symbol skip=require_permutation_skip(s),singleton=definition_symbol(s,"set.Singleton");
 return E(EQ(A(skip,PAIR(U(singleton,V1),V0),V1),ZERO));
}
static Symbol delete_dart_size(DefinitionState *s){
 Operations o=operations(s);Symbol drop=require_delete_dart_carrier(s),card=require_nat_cardinality(s),
   finite=require_finite(s),succ=require_successor(s);
 const DefinitionExpr *d=R(X),*z=R(Y),*live=A(drop,d,z);
 const DefinitionExpr *size=EQ(U(succ,U(card,live)),U(card,d));
 return E(IMP(AND(U(finite,d),IN(z,d)),AND(SUBSET(live,d),AND(U(finite,live),size))));
}
static Symbol skip_orbit_law(DefinitionState *s,unsigned kind){
 Operations o=operations(s);Symbol drop=require_delete_dart_carrier(s),skip=require_permutation_skip(s),
   family=require_orbit_family(s),at=require_graph_apply(s),perm=require_permutation_on(s),
   finite=require_finite(s),single=definition_symbol(s,"set.Singleton");
 const DefinitionExpr *d=V0,*p=P0(V1),*z=P1(V1),*live=A(drop,d,z),*a=R(Y);
 const DefinitionExpr *old=A(family,d,p),*next=A(family,live,A(skip,PAIR(d,p),z));
 const DefinitionExpr *typed=AND(U(finite,d),AND(A(perm,d,p),IN(z,d)));
 const DefinitionExpr *fixed=EQ(A(at,p,z),z);
 if(kind==0)return E(IMP(AND(typed,AND(IN(a,old),EQ(A(drop,a,z),ZERO))),AND(EQ(a,U(single,z)),fixed)));
 if(kind==1){
  Symbol image=definition_symbol(s,"set.Image"),un=definition_symbol(s,"set.Union2"),
    graph=require_function_graph(s),inj=require_injective_function(s);
  const DefinitionExpr *body=A(drop,B,L(z)),*mapped=A(image,old,body);
  const DefinitionExpr *more=EQ(mapped,A(un,next,U(single,ZERO))),*same=EQ(mapped,next);
  return E(IMP(typed,AND(U(inj,A(graph,old,body)),AND(IMP(fixed,more),IMP(NOT(fixed),same)))));
 }
 Symbol card=require_nat_cardinality(s),succ=require_successor(s);
 const DefinitionExpr *n=U(card,old),*m=U(card,next);
 return E(IMP(typed,AND(IMP(fixed,EQ(U(succ,m),n)),IMP(NOT(fixed),EQ(m,n)))));
}
static Symbol skip_orbit_empty(DefinitionState *s){return skip_orbit_law(s,0);}
static Symbol skip_orbit_family(DefinitionState *s){return skip_orbit_law(s,1);}
static Symbol skip_orbit_count(DefinitionState *s){return skip_orbit_law(s,2);}
static Symbol walkup_e_skip_counts(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),drop=require_map_walkup_edge(s),
   darts=require_map_darts(s),node=require_map_node(s),face=require_map_face(s),at=require_graph_apply(s),
   family=require_orbit_family(s),card=require_nat_cardinality(s),succ=require_successor(s);
 const DefinitionExpr *m=R(X),*z=R(Y),*w=A(drop,m,z),*d=U(darts,m),*next=U(darts,w);
 const DefinitionExpr *nodeFixed=EQ(A(at,P0(P1(V1)),z),z),*faceFixed=EQ(A(at,P1(P1(V1)),z),z);
 const DefinitionExpr *oldNode=U(card,A(family,d,U(node,m))),*newNode=U(card,A(family,next,U(node,w))),
   *oldFace=U(card,A(family,d,U(face,m))),*newFace=U(card,A(family,next,U(face,w)));
 const DefinitionExpr *n=AND(IMP(nodeFixed,EQ(U(succ,newNode),oldNode)),IMP(NOT(nodeFixed),EQ(newNode,oldNode)));
 const DefinitionExpr *f=AND(IMP(faceFixed,EQ(U(succ,newFace),oldFace)),IMP(NOT(faceFixed),EQ(newFace,oldFace)));
 return E(IMP(AND(U(valid,m),IN(z,V0)),AND(n,f)));
}

static Symbol walkup_e_law(DefinitionState *s,unsigned kind){
 Operations o=operations(s);Symbol carrier=require_delete_dart_carrier(s),skip=require_permutation_skip(s),
   at=require_graph_apply(s),inv=require_inverse(s),valid=require_is_finite_map(s),
   edge=require_walkup_edge_graph(s),walk=require_map_walkup_edge(s);
 const DefinitionExpr *m=kind==2?R(X):V0,*z=kind==2?R(Y):V1,*x=R(Y),
   *d=P0(m),*tail=P1(m),*last=P1(tail),*e=P0(tail),*n=P0(last),*f=P1(last);
 const DefinitionExpr *live=A(carrier,d,z),*en=A(edge,m,z),
   *nn=A(skip,PAIR(d,n),z),*fn=A(skip,PAIR(d,f),z);
 const DefinitionExpr *guard=AND(U(valid,m),IN(z,d)),*ex=A(at,e,x),*ez=A(at,e,z),*enx=A(at,en,x);
 if(kind==0){
  const DefinitionExpr *bypass=ITE(EQ(ex,z),A(at,e,A(at,n,z)),ex);
  const DefinitionExpr *value=ITE(EQ(ez,z),ex,ITE(EQ(A(at,f,ex),z),ez,bypass));
  return E(IMP(IN(x,live),EQ(enx,value)));
 }
 if(kind==1){
  const DefinitionExpr *r=A(at,U(inv,nn),x),*v=A(at,U(inv,fn),r),*roundTrip=A(at,nn,A(at,fn,enx));
  return E(IMP(AND(guard,IN(x,live)),AND(EQ(enx,v),AND(IN(enx,live),EQ(roundTrip,x)))));
 }
 const DefinitionExpr *out=A(walk,m,z),*dart=U(require_map_darts(s),out),*edgeOut=U(require_map_edge(s),out),
   *nodeOut=U(require_map_node(s),out),*faceOut=U(require_map_face(s),out);
 return E(IMP(guard,AND(U(valid,out),AND(EQ(dart,live),AND(EQ(edgeOut,en),AND(EQ(nodeOut,nn),EQ(faceOut,fn)))))));
}
static Symbol walkup_e_edge_value(DefinitionState *s){return walkup_e_law(s,0);}
static Symbol walkup_e_step(DefinitionState *s){return walkup_e_law(s,1);}
static Symbol walkup_e_valid(DefinitionState *s){return walkup_e_law(s,2);}
static Symbol walkup_e_two_fixed(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),at=require_graph_apply(s);
 const DefinitionExpr *m=R(X),*z=R(Y),*e=EQ(A(at,P0(V1),z),z);
 const DefinitionExpr *n=EQ(A(at,P0(P1(V1)),z),z),*f=EQ(A(at,P1(P1(V1)),z),z);
 const DefinitionExpr *third=AND(IMP(AND(e,n),f),AND(IMP(AND(e,f),n),IMP(AND(n,f),e)));
 return E(IMP(AND(U(valid,m),IN(z,V0)),third));
}
static Symbol map_cycle_law(DefinitionState *s,bool orbit_law){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),cycle=require_map_cycle_once(s);
 Symbol darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s);
 const DefinitionExpr *m=R(X),*out=U(cycle,m),*d=V0,*n=P0(P1(V1)),*f=P1(P1(V1)),*e=P0(V1);
 const DefinitionExpr *cd=U(darts,out),*ce=U(edge,out),*cn=U(node,out),*cf=U(face,out);
 const DefinitionExpr *guard=U(valid,m);
 if(!orbit_law)return E(IMP(guard,AND(U(valid,out),AND(EQ(cd,d),AND(EQ(ce,n),AND(EQ(cn,f),EQ(cf,e)))))));
 Symbol orbit=require_finite_orbit(s);const DefinitionExpr *x=R(Y);
 const DefinitionExpr *eLaw=EQ(A(orbit,PAIR(cd,ce),x),A(orbit,PAIR(d,n),x));
 const DefinitionExpr *nLaw=EQ(A(orbit,PAIR(cd,cn),x),A(orbit,PAIR(d,f),x));
 const DefinitionExpr *fLaw=EQ(A(orbit,PAIR(cd,cf),x),A(orbit,PAIR(d,e),x));
 return E(IMP(guard,AND(eLaw,AND(nLaw,fLaw))));
}
static Symbol map_cycle_valid(DefinitionState *s){return map_cycle_law(s,false);}
static Symbol map_cycle_orbits(DefinitionState *s){return map_cycle_law(s,true);}
static Symbol cyclic_walkup_valid(DefinitionState *s,bool node){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),cycle=require_map_cycle_once(s),
   carrier=require_delete_dart_carrier(s),skip=require_permutation_skip(s),coupled=require_walkup_edge_graph(s);
 Symbol darts=require_map_darts(s),edge=require_map_edge(s),nodeOp=require_map_node(s),face=require_map_face(s);
 Symbol op=node?require_map_walkup_node(s):require_map_walkup_face(s);
 const DefinitionExpr *m=R(X),*z=R(Y),*d=V0,*e=P0(V1),*n=P0(P1(V1)),*f=P1(P1(V1));
 const DefinitionExpr *out=A(op,m,z),*live=A(carrier,d,z),*cycled=node?U(cycle,m):U(cycle,U(cycle,m));
 const DefinitionExpr *mixed=A(coupled,cycled,z),*en=A(skip,PAIR(d,e),z),
   *nn=node?mixed:A(skip,PAIR(d,n),z),*fn=node?A(skip,PAIR(d,f),z):mixed;
 const DefinitionExpr *fields=AND(EQ(U(darts,out),live),
   AND(EQ(U(edge,out),en),AND(EQ(U(nodeOp,out),nn),EQ(U(face,out),fn))));
 return E(IMP(AND(U(valid,m),IN(z,d)),AND(U(valid,out),fields)));
}
static Symbol walkup_n_valid(DefinitionState *s){return cyclic_walkup_valid(s,true);}
static Symbol walkup_f_valid(DefinitionState *s){return cyclic_walkup_valid(s,false);}
static Symbol walkup_e_unchanged(DefinitionState *s){
 Operations o=operations(s);Symbol carrier=require_delete_dart_carrier(s),
   at=require_graph_apply(s),edge=require_walkup_edge_graph(s);
 const DefinitionExpr *m=V0,*z=V1,*x=R(Y),*d=P0(m),*e=P0(P1(m)),*f=P1(P1(P1(m)));
 const DefinitionExpr *ex=A(at,e,x),*ordinary=AND(NOT(EQ(A(at,f,ex),z)),NOT(EQ(ex,z)));
 return E(IMP(AND(IN(x,A(carrier,d,z)),ordinary),EQ(A(at,A(edge,m,z),x),ex)));
}
static Symbol walkup_values(DefinitionState *s,unsigned coupled,bool normalized){
 Operations o=operations(s);Symbol clip=require_delete_dart_carrier(s),at=require_graph_apply(s),valid=require_is_finite_map(s);
 Symbol op[]={require_map_walkup_edge(s),require_map_walkup_node(s),require_map_walkup_face(s)};
 Symbol selector[]={require_map_edge(s),require_map_node(s),require_map_face(s)};
 const DefinitionExpr *m=V0,*z=V1,*x=R(Y),*d=normalized?U(require_map_darts(s),m):P0(m),*tail=P1(m),*last=P1(tail);
 const DefinitionExpr *field[]={normalized?U(selector[0],m):P0(tail),normalized?U(selector[1],m):P0(last),
   normalized?U(selector[2],m):P1(last)},*out=A(op[coupled],m,z);
 const DefinitionExpr *e=field[coupled],*n=field[(coupled+1)%3],*f=field[(coupled+2)%3];
 const DefinitionExpr *ex=A(at,e,x),*ez=A(at,e,z),*fex=A(at,f,ex),*enz=A(at,e,A(at,n,z));
 const DefinitionExpr *edgeValue=ITE(EQ(ez,z),ex,ITE(EQ(fex,z),ez,ITE(EQ(ex,z),enz,ex)));
 const DefinitionExpr *a=A(at,field[0],x),*b=A(at,field[1],x),*c=A(at,field[2],x);
 const DefinitionExpr *ea=coupled==0?edgeValue:ITE(EQ(a,z),A(at,field[0],z),a);
 const DefinitionExpr *nb=coupled==1?edgeValue:ITE(EQ(b,z),A(at,field[1],z),b);
 const DefinitionExpr *fc=coupled==2?edgeValue:ITE(EQ(c,z),A(at,field[2],z),c);
 const DefinitionExpr *eLaw=EQ(A(at,U(selector[0],out),x),ea);
 const DefinitionExpr *nLaw=EQ(A(at,U(selector[1],out),x),nb);
 const DefinitionExpr *fLaw=EQ(A(at,U(selector[2],out),x),fc);
 const DefinitionExpr *guard=AND(AND(U(valid,m),IN(z,d)),IN(x,A(clip,d,z)));
 return E(IMP(guard,AND(eLaw,AND(nLaw,fLaw))));
}
static Symbol walkup_e_values(DefinitionState *s){return walkup_values(s,0,false);}
static Symbol walkup_n_values(DefinitionState *s){return walkup_values(s,1,false);}
static Symbol walkup_f_values(DefinitionState *s){return walkup_values(s,2,false);}
static Symbol walkup_e_normal_values(DefinitionState *s){return walkup_values(s,0,true);}
static Symbol walkup_n_normal_values(DefinitionState *s){return walkup_values(s,1,true);}
static Symbol walkup_f_normal_values(DefinitionState *s){return walkup_values(s,2,true);}
static Symbol map_rotation_products(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),at=require_graph_apply(s),
    edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*e=U(edge,m),*n=U(node,m),*f=U(face,m);
  const DefinitionExpr *a=EQ(A(at,n,A(at,f,A(at,e,x))),x),*b=EQ(A(at,f,A(at,e,A(at,n,x))),x);
  const DefinitionExpr *c=EQ(A(at,e,A(at,n,A(at,f,x))),x);
  return E(IMP(AND(U(valid,m),IN(x,U(darts,m))),AND(a,AND(b,c))));
}
static Symbol map_node_inverse_normalized(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),
    edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),at=require_graph_apply(s),inv=require_inverse(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*n=U(node,m),*e=U(edge,m),*f=U(face,m);
  return E(IMP(AND(U(valid,m),IN(x,U(darts,m))),EQ(A(at,U(inv,n),x),A(at,f,A(at,e,x)))));
}
static Symbol map_face_inverse_normalized(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),
    edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),at=require_graph_apply(s),inv=require_inverse(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*n=U(node,m),*e=U(edge,m),*f=U(face,m);
  return E(IMP(AND(U(valid,m),IN(x,U(darts,m))),EQ(A(at,U(inv,f),x),A(at,e,A(at,n,x)))));
}
static Symbol map_three_dart_nonplanar(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),planar=require_map_planar(s),
    node=require_map_node(s),face=require_map_face(s),at=require_graph_apply(s),
    single=definition_symbol(s,"set.Singleton"),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *m=R(X),*x=P0(R(Y)),*y=P0(P1(R(Y))),*z=P1(P1(R(Y)));
  const DefinitionExpr *n=U(node,m),*f=U(face,m),*d=U(darts,m);
  const DefinitionExpr *three=A(join,A(join,U(single,x),U(single,y)),U(single,z));
  const DefinitionExpr *distinct=AND(NOT(EQ(x,y)),AND(NOT(EQ(y,z)),NOT(EQ(z,x))));
  const DefinitionExpr *nodes=AND(EQ(A(at,n,x),y),EQ(A(at,n,y),z));
  const DefinitionExpr *faces=AND(EQ(A(at,f,x),y),EQ(A(at,f,y),z));
  return E(IMP(AND(U(valid,m),AND(AND(EQ(d,three),distinct),AND(nodes,faces))),NOT(U(planar,m))));
}
static Symbol moebius_covers(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),
    darts=require_map_darts(s),below=require_map_jordan_below(s),size=require_nat_cardinality(s),
    bad=require_map_moebius_path(s),cons=require_list_cons(s),norm=require_to_list(s),range=require_function_image(s);
  const DefinitionExpr *m=R(X),*d=U(darts,m),*w=A(cons,P0(R(Y)),P1(R(Y)));
  const DefinitionExpr *guard=AND(AND(U(valid,m),U(planar,m)),AND(U(below,U(size,d)),A(bad,m,R(Y))));
  return E(IMP(guard,EQ(d,U(range,U(norm,w)))));
}
static Symbol planar_jordan_law(DefinitionState *s,bool inductive_step){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),
    jordan=require_map_jordan(s),darts=require_map_darts(s),count=require_nat_cardinality(s),below=require_map_jordan_below(s);
  const DefinitionExpr *m=R(X),*base=AND(U(valid,m),U(planar,m));
  const DefinitionExpr *typed=inductive_step?AND(base,U(below,U(count,U(darts,m)))):base;
  return E(IMP(typed,U(jordan,m)));
}
static Symbol planar_jordan_step(DefinitionState *s){return planar_jordan_law(s,true);}
static Symbol planar_jordan(DefinitionState *s){return planar_jordan_law(s,false);}
static Symbol walkup_clink_law(DefinitionState *s,unsigned kind,bool path){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),
    norm=require_to_list(s),range=require_function_image(s),cons=require_list_cons(s),
    drop=require_delete_dart_carrier(s),at=require_graph_apply(s),edge=require_map_edge(s),face=require_map_face(s);
  Symbol walk[]={require_map_walkup_edge(s),require_map_walkup_node(s),require_map_walkup_face(s)};
  const DefinitionExpr *m=path?R(X):V0,*c=path?P0(R(Y)):V1,*D=U(darts,m),*base=AND(U(valid,m),IN(c,D));
  const DefinitionExpr *newMap=A(walk[kind],m,c),*x=path?P0(P1(R(Y))):P0(R(Y)),*y=path?P1(P1(R(Y))):P1(R(Y));
  const DefinitionExpr *exception=kind==2?A(at,U(face,m),A(at,U(edge,m),c)):A(at,U(face,m),c);
  if(path){
    Symbol link=require_map_clink_path(s);
    const DefinitionExpr *w=A(cons,x,y),*listRange=U(range,U(norm,w));
    const DefinitionExpr *safe=NOT(IN(c,listRange));
    const DefinitionExpr *typed=SUBSET(listRange,D);
    const DefinitionExpr *pathGuard=AND(typed,AND(safe,A(link,m,w)));
    const DefinitionExpr *guard=kind==0?pathGuard:AND(pathGuard,NOT(IN(exception,U(range,U(norm,y)))));
    return E(IMP(AND(base,guard),A(link,newMap,w)));
  }
  Symbol link=require_map_clink(s);
  const DefinitionExpr *live=A(drop,D,c),*ends=AND(IN(x,live),IN(y,live)),*points=PAIR(x,y);
  const DefinitionExpr *t=AND(ends,A(link,m,points)),*guard=kind==0?t:AND(t,NOT(EQ(y,exception)));
  return E(IMP(AND(base,guard),A(link,newMap,points)));
}
#define CLINK_WRAPPERS(tag,kind) \
  static Symbol walkup_##tag##_clink(DefinitionState *s){return walkup_clink_law(s,kind,false);} \
  static Symbol walkup_##tag##_path(DefinitionState *s){return walkup_clink_law(s,kind,true);}
CLINK_WRAPPERS(e,0)
CLINK_WRAPPERS(n,1)
CLINK_WRAPPERS(f,2)
#undef CLINK_WRAPPERS

static Symbol walkup_path_exception(DefinitionState *s,bool faceSide){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),
    edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),at=require_graph_apply(s),
    drop=require_delete_dart_carrier(s);
  Symbol walk=faceSide?require_map_walkup_face(s):require_map_walkup_node(s);
  const DefinitionExpr *m=faceSide?V0:R(X),*c=faceSide?V1:R(Y),*newMap=A(walk,m,c),*D=U(darts,m);
  const DefinitionExpr *n=U(node,m),*f=U(face,m),*fc=A(at,f,c),*nc=A(at,n,c),*x=faceSide?R(Y):fc;
  const DefinitionExpr *base=AND(U(valid,m),IN(c,D)),*live=IN(x,A(drop,D,c));
  const DefinitionExpr *condition=AND(live,NOT(EQ(nc,c)));
  if(faceSide){
    const DefinitionExpr *same=EQ(A(at,f,x),c),*next=A(at,U(face,newMap),x),*value=A(at,f,A(at,U(edge,m),c));
    return E(IMP(AND(base,AND(condition,same)),EQ(next,value)));
  }
  return E(IMP(AND(base,condition),EQ(A(at,U(node,newMap),fc),nc)));
}
static Symbol walkup_n_path_predecessor(DefinitionState *s){return walkup_path_exception(s,false);}
static Symbol walkup_f_path_bypass(DefinitionState *s){return walkup_path_exception(s,true);}
static Symbol walkup_n_path_unchanged(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),
    node=require_map_node(s),face=require_map_face(s),at=require_graph_apply(s),
    drop=require_delete_dart_carrier(s),walk=require_map_walkup_node(s);
  const DefinitionExpr *m=V0,*c=V1,*x=R(Y),*d=U(darts,m),*n=U(node,m),*fx=A(at,U(face,m),c);
  const DefinitionExpr *base=AND(U(valid,m),IN(c,d)),*live=IN(x,A(drop,d,c));
  const DefinitionExpr *nx=A(at,n,x),*out=A(at,U(node,A(walk,m,c)),x);
  return E(IMP(AND(base,AND(live,AND(NOT(EQ(x,fx)),NOT(EQ(nx,c))))),EQ(out,nx)));
}
static Symbol walkup_e_loop_edge(DefinitionState *s){
 Operations o=operations(s);Symbol loop=require_walkup_loop(s),valid=require_is_finite_map(s),
   edge=require_walkup_edge_graph(s),skip=require_permutation_skip(s);
 const DefinitionExpr *m=R(X),*z=R(Y),*d=V0,*p=P0(V1);
 const DefinitionExpr *guard=AND(AND(U(valid,m),IN(z,d)),A(loop,m,z));
 return E(IMP(guard,EQ(A(edge,m,z),A(skip,PAIR(d,p),z))));
}
static Symbol walkup_e_edge_swap(DefinitionState *s){
 Operations o=operations(s);Symbol loop=require_walkup_loop(s),valid=require_is_finite_map(s),
   edge=require_walkup_edge_graph(s),skip=require_permutation_skip(s),drop=require_delete_dart_carrier(s);
 Symbol at=require_graph_apply(s),inverse=require_inverse(s),orbit=require_finite_orbit(s),
   swap=require_permutation_successor_swap(s),cross=require_walkup_cross_edge(s);
 const DefinitionExpr *m=R(X),*z=R(Y),*d=V0,*e=P0(V1),*n=P0(P1(V1)),*live=A(drop,d,z);
 const DefinitionExpr *a=A(at,U(inverse,e),z),*b=A(at,n,z),*p=A(skip,PAIR(d,e),z),*q=A(edge,m,z);
 const DefinitionExpr *typed=AND(IN(a,live),AND(IN(b,live),NOT(EQ(a,b))));
 const DefinitionExpr *parts=A(swap,PAIR(live,PAIR(p,q)),PAIR(a,b)),*space=PAIR(live,p);
 const DefinitionExpr *same=EQ(A(orbit,space,a),A(orbit,space,b));
 const DefinitionExpr *guard=AND(AND(U(valid,m),IN(z,d)),NOT(A(loop,m,z)));
 return E(IMP(guard,AND(typed,AND(parts,EQ(A(cross,m,z),same)))));
}
static Symbol walkup_e_edge_join(DefinitionState *s){
 Operations o=operations(s);Symbol loop=require_walkup_loop(s),cross=require_walkup_cross_edge(s),
   valid=require_is_finite_map(s),edge=require_walkup_edge_graph(s),drop=require_delete_dart_carrier(s);
 Symbol at=require_graph_apply(s),inv=require_inverse(s),orb=require_finite_orbit(s);
 const DefinitionExpr *m=R(X),*z=R(Y),*d=V0,*a=A(at,U(inv,P0(V1)),z),*b=A(at,P0(P1(V1)),z);
 const DefinitionExpr *live=A(drop,d,z),*out=A(edge,m,z),*region=A(orb,PAIR(live,out),b);
 const DefinitionExpr *guard=AND(AND(U(valid,m),IN(z,d)),AND(NOT(A(loop,m,z)),NOT(A(cross,m,z))));
 return E(IMP(guard,AND(IN(a,live),AND(IN(b,live),IN(a,region)))));
}
static Symbol walkup_e_edge_count(DefinitionState *s){
 Operations o=operations(s);Symbol loop=require_walkup_loop(s),cross=require_walkup_cross_edge(s),
   valid=require_is_finite_map(s),walkup=require_map_walkup_edge(s),at=require_graph_apply(s),
   dart=require_map_darts(s),edge=require_map_edge(s),family=require_orbit_family(s),card=require_nat_cardinality(s),
   succ=require_successor(s);
 const DefinitionExpr *m=R(X),*z=R(Y),*w=A(walkup,m,z),*fixed=EQ(A(at,P0(V1),z),z);
 const DefinitionExpr *before=U(card,A(family,U(dart,m),U(edge,m))),*after=U(card,A(family,U(dart,w),U(edge,w)));
 const DefinitionExpr *decrease=EQ(U(succ,after),before),*increase=EQ(U(succ,before),after);
 const DefinitionExpr *loopLaw=AND(IMP(fixed,decrease),IMP(NOT(fixed),EQ(after,before)));
 const DefinitionExpr *crossed=A(cross,m,z),*nonLoopLaw=AND(IMP(crossed,increase),IMP(NOT(crossed),decrease));
 const DefinitionExpr *hasLoop=A(loop,m,z),*deltas=AND(IMP(hasLoop,loopLaw),IMP(NOT(hasLoop),nonLoopLaw));
 return E(IMP(AND(U(valid,m),IN(z,V0)),deltas));
}
static Symbol map_closed_with_face(DefinitionState *s,bool edge){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),dart=require_map_darts(s),
   node=edge?require_map_edge(s):require_map_node(s),face=require_map_face(s),closed=require_closed_under(s),mapClosed=require_map_closed(s);
 const DefinitionExpr *m=R(X),*set=R(Y),*n=A(closed,set,U(node,m)),*f=A(closed,set,U(face,m));
 const DefinitionExpr *guard=AND(U(valid,m),AND(SUBSET(set,U(dart,m)),AND(n,f)));
 return E(IMP(guard,A(mapClosed,m,set)));
}
static Symbol map_closed_node_face(DefinitionState *s){return map_closed_with_face(s,false);}
static Symbol map_closed_edge_face(DefinitionState *s){return map_closed_with_face(s,true);}

static Symbol map_orbits_in_component(DefinitionState *s){
 Operations o=operations(s);Symbol dart=require_map_darts(s),orbit=require_finite_orbit(s),
   edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),component=require_map_component(s);
 const DefinitionExpr *m=R(X),*x=R(Y),*d=U(dart,m),*c=A(component,m,x);
 const DefinitionExpr *a=SUBSET(A(orbit,PAIR(d,U(edge,m)),x),c),*b=SUBSET(A(orbit,PAIR(d,U(node,m)),x),c);
 const DefinitionExpr *f=SUBSET(A(orbit,PAIR(d,U(face,m)),x),c);
 return E(IMP(IN(x,d),AND(a,AND(b,f))));
}
static Symbol walkup_e_closed_subset(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),
   closed=require_map_closed(s),walkup=require_map_walkup_edge(s),drop=require_delete_dart_carrier(s);
 const DefinitionExpr *m=V0,*z=V1,*set=R(Y),*out=A(walkup,m,z),*clipped=A(drop,set,z);
 const DefinitionExpr *base=AND(U(valid,m),IN(z,P0(m))),*known=AND(SUBSET(set,U(darts,m)),A(closed,m,set));
 return E(IMP(AND(base,known),AND(SUBSET(clipped,U(darts,out)),A(closed,out,clipped))));
}
static Symbol walkup_e_component_restrict(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),
   component=require_map_component(s),walkup=require_map_walkup_edge(s),drop=require_delete_dart_carrier(s);
 const DefinitionExpr *m=V0,*z=V1,*x=R(Y),*out=A(walkup,m,z),*before=A(component,m,x),*after=A(component,out,x);
 const DefinitionExpr *guard=AND(AND(U(valid,m),IN(z,P0(m))),IN(x,U(darts,out)));
 return E(IMP(guard,AND(SUBSET(after,A(drop,before,z)),IMP(NOT(IN(z,before)),EQ(after,before)))));
}
static Symbol walkup_e_component_region(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),walk=require_map_walkup_edge(s),
   comp=require_map_component(s),node=require_map_node(s),face=require_map_face(s),
   at=require_graph_apply(s),join=definition_symbol(s,"set.Union2"),drop=require_delete_dart_carrier(s);
 const DefinitionExpr *m=R(X),*z=R(Y),*out=A(walk,m,z),*n=A(at,U(node,m),z),*f=A(at,U(face,m),z);
 const DefinitionExpr *region=A(join,A(comp,out,n),A(comp,out,f)),*old=A(drop,A(comp,m,z),z);
 return E(IMP(AND(U(valid,m),IN(z,V0)),EQ(region,old)));
}
static Symbol map_clink_closure(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),dart=require_map_darts(s),inv=require_inverse(s),
   node=require_map_node(s),face=require_map_face(s),closed=require_closed_under(s),mapClosed=require_map_closed(s);
 const DefinitionExpr *m=R(X),*set=R(Y),*n=A(closed,set,U(inv,U(node,m))),*f=A(closed,set,U(face,m));
 return E(IMP(AND(U(valid,m),SUBSET(set,U(dart,m))),EQ(A(mapClosed,m,set),AND(n,f))));
}
static Symbol walkup_e_clink_region(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),walk=require_map_walkup_edge(s),
   comp=require_map_component(s),node=require_map_node(s),face=require_map_face(s),inv=require_inverse(s),
   at=require_graph_apply(s),join=definition_symbol(s,"set.Union2"),drop=require_delete_dart_carrier(s);
 const DefinitionExpr *m=R(X),*z=R(Y),*out=A(walk,m,z),*pre=A(at,U(inv,U(node,m)),z),*f=A(at,U(face,m),z);
 const DefinitionExpr *region=A(join,A(comp,out,pre),A(comp,out,f)),*old=A(drop,A(comp,m,z),z);
 return E(IMP(AND(U(valid,m),IN(z,V0)),EQ(region,old)));
}
static Symbol component_class_image(DefinitionState *s){
 Operations o=operations(s);Symbol dart=require_map_darts(s),comp=require_map_component(s),
   image=definition_symbol(s,"set.Image"),single=definition_symbol(s,"set.Singleton");
 const DefinitionExpr *m=R(X),*x=R(Y),*set=A(comp,m,x);
 return E(IMP(IN(x,U(dart,m)),EQ(A(image,set,A(comp,L(m),B)),U(single,set))));
}
static Symbol walkup_e_seed_joins(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),walk=require_map_walkup_edge(s),
   comp=require_map_component(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),
   at=require_graph_apply(s),loop=require_walkup_loop(s),cross=require_walkup_cross_edge(s);
 const DefinitionExpr *m=R(X),*z=R(Y),*out=A(walk,m,z),*n=A(at,U(node,m),z),*f=A(at,U(face,m),z);
 const DefinitionExpr *typed=AND(U(valid,m),IN(z,V0)),*survives=AND(NOT(EQ(n,z)),NOT(EQ(f,z)));
 const DefinitionExpr *same=EQ(A(comp,out,n),A(comp,out,f)),*fixed=EQ(A(at,U(edge,m),z),z);
 const DefinitionExpr *merge=AND(NOT(A(loop,m,z)),NOT(A(cross,m,z)));
 return E(IMP(AND(typed,survives),AND(IMP(fixed,same),IMP(merge,same))));
}
static Symbol walkup_e_component_partition(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),walk=require_map_walkup_edge(s),
   comp=require_map_component(s),components=require_map_components(s),drop=require_delete_dart_carrier(s);
 Symbol affected=require_walkup_affected_components(s),join=definition_symbol(s,"set.Union2"),
   single=definition_symbol(s,"set.Singleton"),disjoint=definition_symbol(s,"set.Disjoint");
 const DefinitionExpr *m=R(X),*z=R(Y),*next=A(walk,m,z),*c=A(comp,m,z),*f=U(components,m),
   *ordinary=A(drop,f,c),*after=A(affected,m,z);
 const DefinitionExpr *before=EQ(f,A(join,ordinary,U(single,c)));
 const DefinitionExpr *partition=EQ(U(components,next),A(join,ordinary,after));
 return E(IMP(AND(U(valid,m),IN(z,V0)),AND(before,AND(partition,A(disjoint,ordinary,after)))));
}
static Symbol walkup_e_component_seeds(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),walk=require_map_walkup_edge(s),
   comp=require_map_component(s),node=require_map_node(s),face=require_map_face(s),
   at=require_graph_apply(s),affected=require_walkup_affected_components(s),
   join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
 const DefinitionExpr *m=R(X),*z=R(Y),*out=A(walk,m,z),*n=A(at,U(node,m),z),*f=A(at,U(face,m),z);
 const DefinitionExpr *left=ITE(EQ(n,z),ZERO,U(single,A(comp,out,n)));
 const DefinitionExpr *right=ITE(EQ(f,z),ZERO,U(single,A(comp,out,f)));
 return E(IMP(AND(U(valid,m),IN(z,V0)),EQ(A(affected,m,z),A(join,left,right))));
}
static Symbol walkup_e_affected_count(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),affected=require_walkup_affected_components(s),
   card=require_nat_cardinality(s),succ=require_successor(s),barb=require_walkup_barb(s),
   disc=require_walkup_disconnected(s),loop=require_walkup_loop(s),cross=require_walkup_cross_edge(s);
 const DefinitionExpr *m=R(X),*z=R(Y),*n=U(card,A(affected,m,z)),*b=A(barb,m,z),*d=A(disc,m,z),*one=ONE;
 const DefinitionExpr *zero=AND(b,AND(NOT(d),EQ(n,ZERO)));
 const DefinitionExpr *single=AND(NOT(b),AND(NOT(d),EQ(n,one)));
 const DefinitionExpr *doubleSize=AND(d,AND(NOT(A(loop,m,z)),AND(A(cross,m,z),EQ(n,U(succ,one)))));
 return E(IMP(AND(U(valid,m),IN(z,V0)),OR(zero,OR(single,doubleSize))));
}
static Symbol walkup_e_component_count(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),walk=require_map_walkup_edge(s),
   comp=require_map_component(s),family=require_map_components(s),drop=require_delete_dart_carrier(s),
   affected=require_walkup_affected_components(s),card=require_nat_cardinality(s),
   succ=require_successor(s),add=require_integer_add(s);
 const DefinitionExpr *m=R(X),*z=R(Y),*old=U(family,m),*next=U(family,A(walk,m,z));
 const DefinitionExpr *ordinary=U(card,A(drop,old,A(comp,m,z))),*k=U(card,A(affected,m,z));
 return E(IMP(AND(U(valid,m),IN(z,V0)),AND(EQ(U(card,old),U(succ,ordinary)),EQ(U(card,next),A(add,ordinary,k)))));
}
static Symbol walkup_dart_count(DefinitionState *s,Symbol walk){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),
   dart=require_map_darts(s),card=require_nat_cardinality(s),succ=require_successor(s);
 const DefinitionExpr *m=R(X),*z=R(Y),*before=U(card,U(dart,m)),*after=U(card,U(dart,A(walk,m,z)));
 return E(IMP(AND(U(valid,m),IN(z,V0)),EQ(U(succ,after),before)));
}
static Symbol walkup_e_dart_count(DefinitionState *s){return walkup_dart_count(s,require_map_walkup_edge(s));}
static Symbol walkup_n_dart_count(DefinitionState *s){return walkup_dart_count(s,require_map_walkup_node(s));}
static Symbol walkup_f_dart_count(DefinitionState *s){return walkup_dart_count(s,require_map_walkup_face(s));}
static Symbol walkup_e_euler_accounting(DefinitionState *s,unsigned side){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),walk=require_map_walkup_edge(s),
   correction=require_walkup_correction(s),disc=require_walkup_disconnected(s),cross=require_walkup_cross_edge(s),
   add=require_integer_add(s),mul=require_integer_mul(s),le=require_integer_le(s),two=definition_symbol(s,"set.Two");
 Symbol euler=side?require_map_euler_right(s):require_map_euler_left(s);
 const DefinitionExpr *m=R(X),*z=R(Y),*args=PAIR(m,z),*out=A(walk,m,z);
 const DefinitionExpr *c=A(correction,args,A(cross,m,z)),*d=A(correction,args,A(disc,m,z));
 const DefinitionExpr *eq=EQ(A(add,A(mul,R(two),side?c:d),U(euler,out)),A(add,U(euler,m),ONE));
 return E(IMP(AND(U(valid,m),IN(z,V0)),side?eq:AND(eq,A(le,c,d))));
}
static Symbol walkup_e_euler_left(DefinitionState *s){return walkup_e_euler_accounting(s,0);}
static Symbol walkup_e_euler_right(DefinitionState *s){return walkup_e_euler_accounting(s,1);}
static Symbol map_euler_empty(DefinitionState *s){
 Operations o=operations(s);Symbol left=require_map_euler_left(s),right=require_map_euler_right(s),
   darts=require_map_darts(s);
 return E(IMP(EQ(U(darts,R(X)),ZERO),AND(EQ(U(left,R(X)),ZERO),EQ(U(right,R(X)),ZERO))));
}
static Symbol walkup_e_euler_order(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),walk=require_map_walkup_edge(s),
   left=require_map_euler_left(s),right=require_map_euler_right(s),le=require_integer_le(s);
 const DefinitionExpr *m=R(X),*z=R(Y),*out=A(walk,m,z),*l=U(left,m),*r=U(right,m),*ln=U(left,out),*rn=U(right,out);
 const DefinitionExpr *grow=IMP(A(le,rn,ln),A(le,r,l)),*shrink=IMP(EQ(r,l),A(le,ln,rn));
 return E(IMP(AND(U(valid,m),IN(z,V0)),AND(grow,shrink)));
}
static Symbol map_euler_inequality(DefinitionState *s){
 Operations o=operations(s);Symbol left=require_map_euler_left(s),right=require_map_euler_right(s),
   valid=require_is_finite_map(s),le=require_integer_le(s);
 return E(IMP(U(valid,R(X)),A(le,U(right,R(X)),U(left,R(X)))));
}
static Symbol map_planarity_euler(DefinitionState *s){
 Operations o=operations(s);Symbol left=require_map_euler_left(s),right=require_map_euler_right(s),
   planar=require_map_planar(s);
 return E(EQ(U(planar,R(X)),EQ(U(right,R(X)),U(left,R(X)))));
}
static Symbol walkup_planarity(DefinitionState *s,Symbol walk){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s);
 const DefinitionExpr *m=R(X),*z=R(Y),*p=U(planar,m);
 return E(IMP(AND(AND(U(valid,m),p),IN(z,V0)),U(planar,A(walk,m,z))));
}
static Symbol walkup_e_planar(DefinitionState *s){return walkup_planarity(s,require_map_walkup_edge(s));}
static Symbol walkup_n_planar(DefinitionState *s){return walkup_planarity(s,require_map_walkup_node(s));}
static Symbol walkup_f_planar(DefinitionState *s){return walkup_planarity(s,require_map_walkup_face(s));}
static Symbol walkup_f_face_surgery(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),walk=require_map_walkup_face(s),face=require_map_face(s),
    at=require_graph_apply(s),inv=require_inverse(s),drop=require_delete_dart_carrier(s),
    skip=require_permutation_skip(s),orbit=require_finite_orbit(s),swap=require_permutation_successor_swap(s);
  const DefinitionExpr *m=R(X),*z=R(Y),*d=V0,*e=P0(V1),*n=P0(P1(V1)),*f=P1(P1(V1));
  const DefinitionExpr *b=A(at,e,z),*a=A(at,U(inv,f),z),*fx=A(at,f,z),*nx=A(at,n,z);
  const DefinitionExpr *live=A(drop,d,z),*p=A(skip,PAIR(d,f),z),*q=U(face,A(walk,m,z));
  const DefinitionExpr *loop=OR(EQ(fx,z),OR(EQ(b,z),EQ(nx,z))),*space=PAIR(live,p);
  const DefinitionExpr *cross=IN(z,A(orbit,PAIR(d,f),b)),*same=EQ(A(orbit,space,a),A(orbit,space,b));
  const DefinitionExpr *ends=AND(IN(a,live),AND(IN(b,live),NOT(EQ(a,b))));
  const DefinitionExpr *change=A(swap,PAIR(live,PAIR(p,q)),PAIR(a,b));
  const DefinitionExpr *nonloop=AND(ends,AND(change,EQ(cross,same)));
  return E(IMP(AND(U(valid,m),IN(z,d)),AND(IMP(loop,EQ(q,p)),IMP(NOT(loop),nonloop))));
}
static Symbol contract_edge_law(DefinitionState *s,unsigned kind){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),plan=require_map_planar(s),
    at=require_graph_apply(s),darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),
    drop=require_delete_dart_carrier(s),card=require_nat_cardinality(s),succ=require_successor(s),
    orbit=require_finite_orbit(s),contract=require_map_contract_edge(s);
  bool hasSurvivor=kind==1||kind==2;
  const DefinitionExpr *m=hasSurvivor?V0:R(X),*x=hasSurvivor?V1:R(Y),*u=R(Y);
  const DefinitionExpr *d=U(darts,m),*es=U(edge,m),*z=A(at,es,x),*h=A(contract,m,x),*dh=U(darts,h);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(plain,m),IN(x,d)));
  if(!kind){
    const DefinitionExpr *live=A(drop,A(drop,d,x),z);
    const DefinitionExpr *count=EQ(U(succ,U(succ,U(card,dh))),U(card,d));
    return E(IMP(guard,AND(U(valid,h),AND(EQ(dh,live),AND(count,IMP(U(plan,m),U(plan,h)))))));
  }
  if(kind==3){
    Symbol precubic=require_map_precubic(s);
    return E(IMP(guard,AND(U(plain,h),IMP(U(precubic,m),U(precubic,h)))));
  }
  const DefinitionExpr *survivor=AND(guard,IN(u,dh));
  if(kind==1)return E(IMP(survivor,EQ(A(at,U(edge,h),u),A(at,es,u))));
  const DefinitionExpr *oldE=A(orbit,PAIR(d,es),u),*oldN=A(orbit,PAIR(d,U(node,m)),u);
  const DefinitionExpr *newE=A(orbit,PAIR(dh,U(edge,h)),u),*newN=A(orbit,PAIR(dh,U(node,h)),u);
  return E(IMP(survivor,AND(EQ(newE,A(drop,A(drop,oldE,x),z)),EQ(newN,A(drop,A(drop,oldN,x),z)))));
}
static Symbol contract_edge_valid(DefinitionState *s){return contract_edge_law(s,0);}
static Symbol contract_edge_inherited(DefinitionState *s){return contract_edge_law(s,1);}
static Symbol contract_edge_orbits(DefinitionState *s){return contract_edge_law(s,2);}
static Symbol contract_edge_geometry(DefinitionState *s){return contract_edge_law(s,3);}
static Symbol contract_edge_face_relation(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),bridge=require_map_bridgeless(s),
    edge=require_map_edge(s),darts=require_map_darts(s),at=require_graph_apply(s),face=require_map_face(s),
    contract=require_map_contract_edge(s),orbit=require_finite_orbit(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *m=V0,*x=V1,*u=P0(R(Y)),*w=P1(R(Y));
  const DefinitionExpr *d=U(darts,m),*z=A(at,U(edge,m),x),*h=A(contract,m,x),*dh=U(darts,h);
  const DefinitionExpr *old=PAIR(d,U(face,m)),*next=PAIR(dh,U(face,h));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(plain,m),IN(x,d)));
  const DefinitionExpr *extra=AND(U(bridge,m),AND(IN(u,dh),IN(w,dh)));
  const DefinitionExpr *area=A(join,A(orbit,old,x),A(orbit,old,z));
  const DefinitionExpr *now=IN(w,A(orbit,next,u)),*before=IN(w,A(orbit,old,u));
  return E(IMP(AND(guard,extra),EQ(now,OR(before,AND(IN(u,area),IN(w,area))))));
}
static Symbol contract_edge_eligible(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),eligible=require_map_eligible(s),darts=require_map_darts(s),
    cut=require_map_contract_edge(s),cons=require_list_cons(s),noRing=require_map_no_contract_ring(s),card=require_nat_cardinality(s);
  const DefinitionExpr *m=V0,*x=V1,*h=A(cut,m,x),*cc=A(cons,x,R(Y)),*d=U(darts,m),*dh=U(darts,h);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(eligible,m),AND(IN(x,d),A(noRing,m,cc))));
  return E(IMP(guard,AND(U(valid,h),AND(U(eligible,h),IN(U(card,dh),U(card,d))))));
}
static Symbol contract_residual_word(DefinitionState *s){
  Operations o=operations(s);
  Symbol res=require_map_contract_residual(s),cut=require_map_contract_edge(s),len=require_list_length(s),
    cons=require_list_cons(s),list=require_is_list(s),normal=require_to_list(s),darts=require_map_darts(s),
    image=require_function_image(s),select=require_select(s);
  const DefinitionExpr *word=A(res,R(X),R(Y)),*n=U(len,word),
    *survivors=U(darts,A(cut,V0,V1)),*tail=U(image,U(normal,R(Y))),
    *support=A(select,tail,IN(B,L(survivors)));
  return E(AND(U(list,word),AND(SUBSET(n,U(len,R(Y))),
    AND(IN(n,U(len,A(cons,V1,R(Y)))),EQ(U(image,word),support)))));
}
static Symbol contract_residual_endpoints(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),darts=require_map_darts(s),
    at=require_graph_apply(s),edge=require_map_edge(s),cut=require_map_contract_edge(s),
    res=require_map_contract_residual(s),ends=require_map_contract_darts(s),image=require_function_image(s),
    cons=require_list_cons(s),normal=require_to_list(s);
  const DefinitionExpr *m=V0,*x=V1,*h=A(cut,m,x),*d=U(darts,m),*dh=U(darts,h);
  const DefinitionExpr *word=A(res,R(X),R(Y)),*z=A(at,U(edge,m),x),*cc=A(cons,x,R(Y));
  const DefinitionExpr *old=U(image,A(ends,m,cc)),*next=U(image,A(ends,h,word));
  const DefinitionExpr *roots=U(image,U(normal,R(Y))),*kept=U(image,U(normal,word));
  const DefinitionExpr *support=AI(IN(B,L(d)),EQ(IN(B,L(old)),OR(EQ(B,L(x)),OR(EQ(B,L(z)),IN(B,L(next))))));
  const DefinitionExpr *base=AND(U(valid,m),AND(U(plain,m),IN(x,d)));
  return E(IMP(AND(base,SUBSET(roots,d)),AND(SUBSET(kept,dh),support)));
}
static Symbol contract_edge_rlink(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),bridge=require_map_bridgeless(s),
    darts=require_map_darts(s),edge=require_map_edge(s),at=require_graph_apply(s),cut=require_map_contract_edge(s),
    face=require_map_face_orbit(s),link=require_map_rlink(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *m=V0,*x=V1,*u=P0(R(Y)),*w=P1(R(Y)),*e=U(edge,m),*z=A(at,e,x),*eu=A(at,e,u);
  const DefinitionExpr *h=A(cut,m,x),*d=U(darts,m),*dh=U(darts,h);
  const DefinitionExpr *base=AND(U(valid,m),AND(U(plain,m),IN(x,d)));
  const DefinitionExpr *guard=AND(base,AND(U(bridge,m),AND(IN(u,dh),IN(w,dh))));
  const DefinitionExpr *merged=A(join,A(face,m,x),A(face,m,z));
  return E(IMP(guard,EQ(A(link,h,R(Y)),OR(A(link,m,R(Y)),AND(IN(eu,merged),IN(w,merged))))));
}
static Symbol contract_edge_ring_labels(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),bridge=require_map_bridgeless(s),
    darts=require_map_darts(s),cut=require_map_contract_edge(s),face=require_map_face_orbit(s),
    simple=require_map_simple_rlink_ring(s),listMap=require_list_map(s),normal=require_to_list(s),
    inj=require_injective_function(s),image=require_function_image(s);
  const DefinitionExpr *m=V0,*x=V1,*h=A(cut,m,x),*d=U(darts,m),*w=R(Y);
  const DefinitionExpr *base=AND(U(valid,m),AND(U(plain,m),IN(x,d)));
  const DefinitionExpr *guard=AND(base,AND(U(bridge,m),A(simple,h,w)));
  const DefinitionExpr *labels=U(normal,A(listMap,w,A(face,L(m),B)));
  return E(IMP(guard,AND(SUBSET(U(image,U(normal,w)),d),U(inj,labels))));
}
static Symbol contract_residual_no_ring(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),eligible=require_map_eligible(s),darts=require_map_darts(s),
    cut=require_map_contract_edge(s),residual=require_map_contract_residual(s),noRing=require_map_no_contract_ring(s),
    cons=require_list_cons(s),image=require_function_image(s),normal=require_to_list(s);
  const DefinitionExpr *m=V0,*x=V1,*h=A(cut,m,x),*d=U(darts,m),*word=A(residual,R(X),R(Y)),*cc=A(cons,x,R(Y));
  const DefinitionExpr *cover=SUBSET(U(image,U(normal,R(Y))),d);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(eligible,m),AND(IN(x,d),AND(cover,A(noRing,m,cc)))));
  return E(IMP(guard,A(noRing,h,word)));
}
static Symbol contract_joined_face_class(DefinitionState *s){
  Operations o=operations(s);
  Symbol cls=require_map_contract_face_class(s),face=require_map_face_orbit(s),edge=require_map_edge(s),
    darts=require_map_darts(s),at=require_graph_apply(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *m=V0,*x=V1,*u=P0(R(Y)),*w=P1(R(Y)),*z=A(at,U(edge,m),x);
  const DefinitionExpr *area=A(join,A(face,m,x),A(face,m,z));
  const DefinitionExpr *inside=IN(w,A(cls,R(X),u)),*old=IN(w,A(face,m,u));
  return E(IMP(IN(u,U(darts,m)),EQ(inside,OR(old,AND(IN(u,area),IN(w,area))))));
}
static Symbol contract_endpoint_shape(DefinitionState *s,unsigned kind){
  Operations o=operations(s);
  Symbol ends=require_map_contract_darts(s),cons=require_list_cons(s),cat=require_list_concat(s),
    edge=require_map_edge(s),at=require_graph_apply(s),image=require_function_image(s);
  Symbol norm=require_to_list(s);
  if(kind==1)return E(U(require_is_list(s),A(ends,R(X),R(Y))));
  if(kind==3)return E(EQ(A(ends,R(X),U(norm,R(Y))),A(ends,R(X),R(Y))));
  if(kind==4){
    Symbol join=definition_symbol(s,"set.Union2"),setImage=definition_symbol(s,"set.Image");
    const DefinitionExpr *domain=U(image,U(norm,R(Y))),*mates=A(setImage,domain,A(at,L(U(edge,R(X))),B));
    return E(EQ(U(image,A(ends,R(X),R(Y))),A(join,domain,mates)));
  }
  const DefinitionExpr *h=P0(R(Y)),*t=P1(R(Y)),*m=A(at,U(edge,R(X)),h);
  const DefinitionExpr *full=A(ends,R(X),A(cons,h,t)),*suffix=A(ends,R(X),t);
  if(!kind)return E(EQ(full,A(cat,A(cons,h,A(cons,m,ZERO)),suffix)));
  Symbol join=definition_symbol(s,"set.Union2"),upair=definition_symbol(s,"set.Upair");
  return E(EQ(U(image,full),A(join,A(upair,h,m),U(image,suffix))));
}
static Symbol contract_endpoints_cons(DefinitionState *s){return contract_endpoint_shape(s,0);}
static Symbol contract_endpoints_list(DefinitionState *s){return contract_endpoint_shape(s,1);}
static Symbol contract_endpoints_range(DefinitionState *s){return contract_endpoint_shape(s,2);}
static Symbol contract_endpoints_normalized(DefinitionState *s){return contract_endpoint_shape(s,3);}
static Symbol contract_endpoints_support(DefinitionState *s){return contract_endpoint_shape(s,4);}
static Symbol contract_endpoints_edge(DefinitionState *s){
  Operations o=operations(s);
  Symbol plain=require_map_plain(s),darts=require_map_darts(s),img=require_function_image(s),norm=require_to_list(s),
    at=require_graph_apply(s),edge=require_map_edge(s),ends=require_map_contract_darts(s);
  const DefinitionExpr *d=U(darts,V0),*u=R(Y),*mate=A(at,U(edge,V0),u);
  const DefinitionExpr *roots=U(img,U(norm,V1)),*endpoints=U(img,A(ends,V0,V1));
  const DefinitionExpr *guard=AND(U(plain,V0),AND(SUBSET(roots,d),IN(u,d)));
  const DefinitionExpr *on=IN(u,endpoints),*support=OR(IN(u,roots),IN(mate,roots));
  return E(IMP(guard,AND(EQ(on,support),EQ(IN(mate,endpoints),on))));
}
static Symbol contract_endpoints_map(DefinitionState *s){
  Operations o=operations(s);
  Symbol edge=require_map_edge(s),typed=require_is_list(s),norm=require_to_list(s),at=require_graph_apply(s),
    map=require_list_map(s),ends=require_map_contract_darts(s),image=require_function_image(s);
  const DefinitionExpr *m=P0(V0),*n=P1(V0),*h=V1,*w=R(Y);
  const DefinitionExpr *source=A(at,L(U(edge,m)),B),*value=A(at,L(h),B),*dest=A(at,L(U(edge,n)),value);
  const DefinitionExpr *rows=AI(IN(B,L(U(image,U(norm,w)))),EQ(A(at,L(h),source),dest));
  const DefinitionExpr *left=A(ends,n,A(map,w,value)),*right=A(map,A(ends,m,w),value);
  return E(IMP(AND(U(typed,w),rows),EQ(left,right)));
}
static Symbol contract_sparse_law(DefinitionState *s,bool indices){
  Operations o=operations(s);
  Symbol sparse=require_map_sparse(s),len=require_list_length(s),range=require_function_image(s),to=require_to_list(s),
    orbit=require_map_node_orbit(s),at=require_graph_apply(s);
  const DefinitionExpr *m=V0,*word=V1,*a=P0(R(Y)),*b=P1(R(Y)),*normal=U(to,word);
  const DefinitionExpr *carrier=indices?U(len,word):U(range,normal);
  const DefinitionExpr *guard=AND(A(sparse,m,word),AND(IN(a,carrier),IN(b,carrier)));
  if(indices)return E(IMP(guard,EQ(EQ(A(orbit,m,A(at,normal,a)),A(orbit,m,A(at,normal,b))),EQ(a,b))));
  return E(IMP(guard,EQ(IN(b,A(orbit,m,a)),EQ(a,b))));
}
static Symbol contract_sparse_index(DefinitionState *s){return contract_sparse_law(s,true);}
static Symbol contract_sparse_separated(DefinitionState *s){return contract_sparse_law(s,false);}
static Symbol contract_ring_interior(DefinitionState *s,bool descend){
  Operations o=operations(s);
  Symbol minimal=require_map_minimal_counterexample(s),sparse=require_map_contract_sparse(s),ends=require_map_contract_darts(s),
    norm=require_to_list(s),range=require_function_image(s),darts=require_map_darts(s),len=require_list_length(s),
    simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),cons=require_list_cons(s),
    disk=require_map_disk_node_region(s),strict=require_map_disk_face_interior(s),typed=require_is_list(s);
  const DefinitionExpr *m=V0,*cc=V1,*x=P0(R(Y)),*p=P1(R(Y)),*w=A(cons,x,p),*support=U(range,A(ends,m,cc));
  const DefinitionExpr *q=P1(B),*child=A(cons,P0(B),q),*lm=L(m),*d=U(darts,m);
  const DefinitionExpr *empty=EQ(A(strict,m,w),ZERO),*supported=SUBSET(U(range,U(norm,p)),support);
  const DefinitionExpr *bounds=descend?AND(supported,empty):supported;
  const DefinitionExpr *parent=AND(U(typed,p),AND(A(simple,m,w),AND(A(proper,m,w),bounds)));
  const DefinitionExpr *guard=AND(AND(U(minimal,m),A(sparse,m,cc)),parent);
  const DefinitionExpr *smaller=IN(U(len,child),L(U(len,w)));
  const DefinitionExpr *region=AND(SUBSET(A(disk,lm,child),L(d)),AND(EQ(A(strict,lm,child),ZERO),smaller));
  const DefinitionExpr *fields=AND(A(proper,lm,child),AND(SUBSET(U(range,U(norm,q)),L(support)),region));
  return E(IMP(guard,descend?EX(AND(U(typed,q),AND(A(simple,lm,child),fields))):NOT(empty)));
}
static Symbol contract_ring_empty_child(DefinitionState *s){return contract_ring_interior(s,true);}
static Symbol contract_ring_rooted_interior(DefinitionState *s){return contract_ring_interior(s,false);}
static Symbol contract_ring_nontrivial(DefinitionState *s){
  Operations o=operations(s);
  Symbol minimal=require_map_minimal_counterexample(s),sparse=require_map_contract_sparse(s),
    ring=require_map_contract_ring(s),nontrivial=require_map_nontrivial_ring(s);
  const DefinitionExpr *base=AND(U(minimal,V0),A(sparse,V0,V1));
  return E(IMP(AND(base,A(ring,R(X),R(Y))),A(nontrivial,PAIR(V0,R(Y)),ZERO)));
}
static Symbol contract_ring_length_statement(DefinitionState *s,bool witness){
  Operations o=operations(s);
  Symbol plain=require_map_plain(s),darts=require_map_darts(s),ring=require_map_contract_ring(s),
    norms=require_to_list(s),len=require_list_length(s),image=require_function_image(s),tail=require_list_tail(s),
    at=require_graph_apply(s),edge=require_map_edge(s),inj=require_injective_function(s),dom=require_function_domain(s);
  const DefinitionExpr *m=V0,*word=U(norms,V1),*q=U(norms,U(tail,R(Y))),*n=U(len,q),*k=U(len,V1);
  const DefinitionExpr *typed=SUBSET(U(image,word),U(darts,m));
  const DefinitionExpr *base=AND(U(plain,m),AND(typed,A(ring,R(X),R(Y))));
  if(!witness)return E(IMP(base,SUBSET(U(len,R(Y)),U(require_successor(s),k))));
  const DefinitionExpr *j=A(at,L(B),B),*x=A(at,L(L(q)),B);
  const DefinitionExpr *y=A(at,L(L(word)),j),*mate=A(at,L(L(U(edge,m))),x);
  const DefinitionExpr *rows=AI(IN(B,L(L(n))),OR(EQ(y,x),EQ(y,mate)));
  const DefinitionExpr *record=AND(EQ(U(dom,B),L(n)),AND(SUBSET(U(image,B),L(k)),rows));
  return E(IMP(base,EA(U(inj,B),record)));
}
static Symbol contract_ring_tail_injection(DefinitionState *s){return contract_ring_length_statement(s,true);}
static Symbol contract_ring_length(DefinitionState *s){return contract_ring_length_statement(s,false);}
static Symbol contract_ring_small_statement(DefinitionState *s,bool exceptional){
  Operations o=operations(s);
  Symbol minimal=require_map_minimal_counterexample(s),sparse=require_map_contract_sparse(s),len=require_list_length(s);
  Symbol four=four_color_replacement_ordinal(s,4),five=four_color_replacement_ordinal(s,5);
  const DefinitionExpr *m=V0,*cc=V1,*selected=U(len,cc);
  const DefinitionExpr *base=AND(U(minimal,m),A(sparse,m,cc));
  if(!exceptional)return E(IMP(AND(base,IN(selected,R(four))),A(require_map_no_contract_ring(s),m,cc)));
  Symbol ring=require_map_contract_ring(s),inner=require_map_disk_face_interior(s),outer=require_map_disk_face_exterior(s);
  Symbol image=definition_symbol(s,"set.Image"),face=require_map_face_orbit(s),card=require_nat_cardinality(s);
  const DefinitionExpr *r=R(Y),*body=A(face,L(m),B);
  const DefinitionExpr *inside=U(card,A(image,A(inner,m,r),body)),*outside=U(card,A(image,A(outer,m,r),body));
  const DefinitionExpr *small=OR(NOT(IN(ONE,inside)),NOT(IN(ONE,outside)));
  const DefinitionExpr *guard=AND(base,AND(IN(selected,R(five)),A(ring,R(X),r)));
  return E(IMP(guard,AND(EQ(U(len,r),R(five)),AND(EQ(selected,R(four)),small))));
}
static Symbol contract_ring_five(DefinitionState *s){return contract_ring_small_statement(s,true);}
static Symbol short_contract_no_ring(DefinitionState *s){return contract_ring_small_statement(s,false);}
static Symbol contract_ring_endpoint_band(DefinitionState *s){
  Operations o=operations(s);
  Symbol minimal=require_map_minimal_counterexample(s),sparse=require_map_contract_sparse(s),len=require_list_length(s),
    succ=require_successor(s),ends=require_map_contract_darts(s),image=require_function_image(s),
    ring=require_map_contract_ring(s),band=require_map_face_band(s);
  const DefinitionExpr *m=V0,*cc=V1,*r=R(Y);
  const DefinitionExpr *base=AND(U(minimal,m),A(sparse,m,cc));
  const DefinitionExpr *guard=AND(base,AND(A(ring,R(X),r),EQ(U(len,r),U(succ,U(len,cc)))));
  return E(IMP(guard,SUBSET(U(image,A(ends,m,cc)),A(band,m,r))));
}
static Symbol contract_triad_band_impossible(DefinitionState *s){
  Operations o=operations(s);
  Symbol minimal=require_map_minimal_counterexample(s),ends=require_map_contract_darts(s),triad=require_map_contract_triad(s),
    darts=require_map_darts(s),band=require_map_face_band(s),spoke=require_map_spoke_ring(s),image=require_function_image(s);
  const DefinitionExpr *m=V0,*word=A(ends,m,V1),*x=P0(R(Y)),*c=P1(R(Y)),*d=U(darts,m);
  const DefinitionExpr *contains=SUBSET(U(image,word),A(band,m,A(spoke,m,c)));
  const DefinitionExpr *shape=AND(IN(x,d),AND(IN(c,d),AND(A(triad,PAIR(m,word),x),contains)));
  return E(IMP(AND(U(minimal,m),shape),ZERO));
}
static Symbol four_contract_no_ring(DefinitionState *s){
  Operations o=operations(s);
  Symbol minimal=require_map_minimal_counterexample(s),sparse=require_map_contract_sparse(s),len=require_list_length(s),
    ends=require_map_contract_darts(s),triad=require_map_contract_triad(s),darts=require_map_darts(s),
    noRing=require_map_no_contract_ring(s),four=four_color_replacement_ordinal(s,4);
  const DefinitionExpr *m=V0,*cc=V1,*x=R(Y),*word=A(ends,m,cc);
  const DefinitionExpr *witness=AND(IN(x,U(darts,m)),A(triad,PAIR(m,word),x));
  const DefinitionExpr *shape=AND(A(sparse,m,cc),AND(EQ(U(len,cc),R(four)),witness));
  return E(IMP(AND(U(minimal,m),shape),A(noRing,m,cc)));
}
static Symbol valid_contract_no_ring(DefinitionState *s){
  Operations o=operations(s);
  Symbol minimal=require_map_minimal_counterexample(s),valid=require_map_valid_contract(s),noRing=require_map_no_contract_ring(s);
  const DefinitionExpr *guard=AND(U(minimal,V0),A(valid,R(X),R(Y)));
  return E(IMP(guard,A(noRing,V0,R(Y))));
}
static Symbol contract_coloring_under_bound(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),eligible=require_map_eligible(s),colorable=require_map_colorable(s),
    color=require_map_contract_coloring(s),darts=require_map_darts(s),card=require_nat_cardinality(s),
    natural=require_natural(s),noRing=require_map_no_contract_ring(s),normal=require_to_list(s),
    image=require_function_image(s),length=require_list_length(s);
  const DefinitionExpr *bound=V0,*m=V1,*word=R(Y),*d=U(darts,m),*size=U(card,d);
  const DefinitionExpr *smaller=AI(AND(U(eligible,B),IN(U(card,U(darts,B)),L(bound))),U(colorable,B));
  const DefinitionExpr *base=AND(U(natural,bound),smaller),*cover=SUBSET(U(image,U(normal,word)),d);
  const DefinitionExpr *sizes=AND(SUBSET(size,bound),IMP(EQ(U(length,word),ZERO),IN(size,bound)));
  const DefinitionExpr *fields=AND(U(valid,m),AND(U(eligible,m),AND(cover,AND(A(noRing,m,word),sizes))));
  return E(IMP(AND(base,fields),EX(A(color,L(PAIR(m,word)),B))));
}
static Symbol valid_contract_coloring(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),contract=require_map_valid_contract(s),
    coloring=require_map_contract_coloring(s);
  const DefinitionExpr *m=V0,*word=R(Y);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),A(contract,R(X),word)));
  return E(IMP(guard,EX(A(coloring,L(PAIR(m,word)),B))));
}
static Symbol contract_sparse_map(DefinitionState *s){
  Operations o=operations(s);
  Symbol sparse=require_map_sparse(s),range=require_function_image(s),norm=require_to_list(s),darts=require_map_darts(s),
    orbit=require_map_node_orbit(s),at=require_graph_apply(s),map=require_list_map(s);
  const DefinitionExpr *m=P0(V0),*a=P1(V0),*h=V1,*w=R(Y),*source=U(range,U(norm,w));
  const DefinitionExpr *x=P0(B),*y=P1(B),*hx=A(at,L(h),x),*hy=A(at,L(h),y),*body=A(at,L(h),B);
  const DefinitionExpr *inside=AI(IN(B,L(source)),IN(body,L(U(darts,a))));
  const DefinitionExpr *same=EQ(A(orbit,L(a),hx),A(orbit,L(a),hy));
  const DefinitionExpr *reflect=AI(AND(IN(x,L(source)),IN(y,L(source))),
    IMP(same,EQ(A(orbit,L(m),x),A(orbit,L(m),y))));
  return E(IMP(AND(A(sparse,m,w),AND(inside,reflect)),A(sparse,a,A(map,w,body))));
}
static Symbol contract_lift_coloring(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),bridge=require_map_bridgeless(s),darts=require_map_darts(s),
    at=require_graph_apply(s),edge=require_map_edge(s),contract=require_map_contract_edge(s),ends=require_map_contract_darts(s),
    image=require_function_image(s),cons=require_list_cons(s),color=require_map_contract_coloring(s),lift=require_map_contract_lift(s);
  const DefinitionExpr *m=P0(V0),*x=P1(V0),*k=R(Y),*tail=P0(V1),*residual=P1(V1);
  const DefinitionExpr *d=U(darts,m),*z=A(at,U(edge,m),x),*h=A(contract,m,x);
  const DefinitionExpr *cc=A(cons,x,tail),*old=U(image,A(ends,m,cc)),*next=U(image,A(ends,h,residual));
  const DefinitionExpr *support=AI(IN(B,L(d)),EQ(IN(B,L(old)),OR(EQ(B,L(x)),OR(EQ(B,L(z)),IN(B,L(next))))));
  const DefinitionExpr *base=AND(U(valid,m),AND(U(plain,m),IN(x,d)));
  const DefinitionExpr *fields=AND(U(bridge,m),AND(A(color,PAIR(h,residual),k),support));
  return E(IMP(AND(base,fields),A(color,PAIR(m,cc),A(lift,V0,k))));
}
static Symbol map_cycle_component(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),cycle=require_map_cycle_once(s),
   comp=require_map_component(s),darts=require_map_darts(s);
 const DefinitionExpr *m=R(X),*x=R(Y),*next=U(cycle,m);
 return E(IMP(AND(U(valid,m),IN(x,U(darts,m))),EQ(A(comp,next,x),A(comp,m,x))));
}
static Symbol map_cycle_components(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),cycle=require_map_cycle_once(s),
   comp=require_map_components(s);
 return E(IMP(U(valid,R(X)),EQ(U(comp,U(cycle,R(X))),U(comp,R(X)))));
}
static Symbol map_cycle_planar(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),cycle=require_map_cycle_once(s),
   planar=require_map_planar(s);
 return E(IMP(U(valid,R(X)),EQ(U(planar,U(cycle,R(X))),U(planar,R(X)))));
}
/* X is the ordered pair of maps for the pointed version. In each equation
 * the second map is on the left, as in the cyclic transport laws. */
static Symbol map_same_fields_statement(DefinitionState *s,unsigned kind){
  Operations o=operations(s);Symbol darts=require_map_darts(s),edge=require_map_edge(s),
    node=require_map_node(s),face=require_map_face(s),component=require_map_component(s),
    family=require_map_components(s),planar=require_map_planar(s);
  const DefinitionExpr *m=kind==0?V0:R(X),*h=kind==0?V1:R(Y);
  const DefinitionExpr *fields=AND(EQ(U(darts,h),U(darts,m)),AND(EQ(U(edge,h),U(edge,m)),
    AND(EQ(U(node,h),U(node,m)),EQ(U(face,h),U(face,m)))));
  if(kind==0)return E(IMP(AND(fields,IN(R(Y),U(darts,m))),EQ(A(component,h,R(Y)),A(component,m,R(Y)))));
  if(kind==1)return E(IMP(fields,EQ(U(family,h),U(family,m))));
  return E(IMP(fields,EQ(U(planar,h),U(planar,m))));
}
static Symbol map_same_fields_component(DefinitionState *s){return map_same_fields_statement(s,0);}
static Symbol map_same_fields_components(DefinitionState *s){return map_same_fields_statement(s,1);}
static Symbol map_same_fields_planar(DefinitionState *s){return map_same_fields_statement(s,2);}
static Symbol map_paired_walkup_law(DefinitionState *s,unsigned kind){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),planar=require_map_planar(s),
   walk=require_map_paired_walkup(s),at=require_graph_apply(s),drop=require_delete_dart_carrier(s),
   darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s);
 bool point=kind==1||kind==2||kind==5;
 const DefinitionExpr *m=point?V0:R(X),*z=point?V1:R(Y),*x=R(Y);
 const DefinitionExpr *d=P0(m),*e=U(edge,m),*n=U(node,m),*ez=A(at,e,z),*out=A(walk,m,z);
 const DefinitionExpr *base=AND(AND(U(valid,m),U(plain,m)),IN(z,d));
 const DefinitionExpr *live=A(drop,A(drop,d,z),ez);
 if(kind==0){
  const DefinitionExpr *fields=AND(EQ(U(darts,out),live),EQ(P0(out),live));
  return E(IMP(base,AND(U(valid,out),AND(fields,IMP(U(planar,m),U(planar,out))))));
 }
 if(kind==1)return E(IMP(AND(base,IN(x,live)),EQ(A(at,U(edge,out),x),A(at,e,x))));
 if(kind==2){
  const DefinitionExpr *nz=A(at,n,z),*nez=A(at,n,ez),*nx=A(at,n,x);
  const DefinitionExpr *noFix=AND(NOT(EQ(nz,z)),NOT(EQ(nez,ez)));
  const DefinitionExpr *step=ITE(EQ(nx,z),nez,ITE(EQ(nx,ez),nz,nx));
  return E(IMP(AND(AND(base,noFix),IN(x,live)),EQ(A(at,U(node,out),x),step)));
 }
 if(kind==3)return E(IMP(base,U(plain,out)));
 if(kind==5){
  Symbol orbit=require_map_node_orbit(s);
  const DefinitionExpr *nz=A(at,n,z),*nez=A(at,n,ez),*old=A(orbit,m,x);
  const DefinitionExpr *nonfixed=AND(NOT(EQ(nz,z)),NOT(EQ(nez,ez)));
  const DefinitionExpr *off=AND(NOT(IN(z,old)),NOT(IN(ez,old)));
  const DefinitionExpr *guard=AND(AND(base,nonfixed),AND(IN(x,live),off));
  return E(IMP(guard,EQ(A(orbit,out,x),old)));
 }
 Symbol card=require_nat_cardinality(s),succ=require_successor(s);
 return E(IMP(base,EQ(U(succ,U(succ,U(card,U(darts,out)))),U(card,U(darts,m)))));
}
static Symbol map_paired_walkup_valid(DefinitionState *s){return map_paired_walkup_law(s,0);}
static Symbol map_paired_walkup_edge(DefinitionState *s){return map_paired_walkup_law(s,1);}
static Symbol map_paired_walkup_node(DefinitionState *s){return map_paired_walkup_law(s,2);}
static Symbol map_paired_walkup_plain(DefinitionState *s){return map_paired_walkup_law(s,3);}
static Symbol map_paired_walkup_size(DefinitionState *s){return map_paired_walkup_law(s,4);}
static Symbol map_paired_walkup_node_orbit(DefinitionState *s){return map_paired_walkup_law(s,5);}
static Symbol map_paired_perimeter_geometry(DefinitionState *s,unsigned kind){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
   walk=require_map_paired_walkup(s),reduced=require_map_paired_perimeter(s),at=require_graph_apply(s),
   drop=require_delete_dart_carrier(s),darts=require_map_darts(s),edge=require_map_edge(s),
   node=require_map_node(s),face=require_map_face(s),cons=require_list_cons(s),list=require_to_list(s),
   range= require_function_image(s),inj=require_injective_function(s),typed=require_is_list(s),
   perimeter=require_map_node_perimeter(s),quasi=require_map_quasicubic(s);
 const DefinitionExpr *m=V0,*z=V1,*tail=R(Y),*n=U(node,m),*ez=A(at,U(edge,m),z),*fz=A(at,U(face,m),z);
 const DefinitionExpr *nz=A(at,n,z),*nez=A(at,n,ez),*old=A(cons,z,A(cons,nz,tail));
 const DefinitionExpr *h=A(walk,m,z),*r=A(reduced,R(X),tail),*rSet=U(range,U(list,r)),*oldSet=U(range,U(list,old));
 const DefinitionExpr *base=AND(AND(U(valid,m),U(plain,m)),IN(z,P0(m)));
 const DefinitionExpr *nonfixed=AND(NOT(EQ(nz,z)),NOT(EQ(nez,ez)));
 const DefinitionExpr *geometry=AND(U(typed,tail),AND(A(perimeter,m,old),A(quasi,m,old)));
 const DefinitionExpr *fixed=EQ(fz,z),*external=NOT(IN(fz,oldSet));
 const DefinitionExpr *selected=kind==2?fixed:kind==3?external:OR(fixed,external);
 const DefinitionExpr *guard=AND(AND(base,AND(nonfixed,geometry)),selected);
 if(kind==0){
  const DefinitionExpr *survivors=A(drop,A(drop,oldSet,z),ez);
  const DefinitionExpr *valid=AND(U(typed,r),U(inj,U(list,r)));
  return E(IMP(guard,AND(valid,AND(SUBSET(rSet,U(darts,h)),SUBSET(survivors,rSet)))));
 }
 if(kind==2){
  const DefinitionExpr *last=A(require_list_last_or(s),tail,nz);
  return E(IMP(guard,AND(EQ(r,tail),AND(EQ(nz,ez),EQ(A(at,n,last),z)))));
 }
 if(kind==3){
  const DefinitionExpr *word=A(cons,nez,A(cons,fz,A(cons,nz,tail)));
  const DefinitionExpr *last=A(require_list_last_or(s),r,ZERO),*nH=U(node,h),*d=U(darts,h);
  const DefinitionExpr *front=AND(IN(fz,d),EQ(A(at,nH,fz),nz));
  const DefinitionExpr *back=AND(IN(last,d),EQ(A(at,nH,last),nez));
  return E(IMP(guard,AND(EQ(r,word),AND(front,AND(back,IN(nez,d))))));
 }
 return E(IMP(guard,AND(U(typed,r),AND(A(perimeter,h,r),A(quasi,h,r)))));
}
static Symbol map_paired_perimeter_vertices(DefinitionState *s){return map_paired_perimeter_geometry(s,0);}
static Symbol map_paired_perimeter_properties(DefinitionState *s){return map_paired_perimeter_geometry(s,1);}
static Symbol map_paired_perimeter_fixed_links(DefinitionState *s){return map_paired_perimeter_geometry(s,2);}
static Symbol map_paired_perimeter_external_links(DefinitionState *s){return map_paired_perimeter_geometry(s,3);}
static Symbol permutation_swap_law(DefinitionState *s,unsigned kind){
 Operations o=operations(s);Symbol swap=require_permutation_successor_swap(s),perm=require_permutation_on(s),
   orb=require_finite_orbit(s),finite=require_finite(s);
 const DefinitionExpr *d=V0,*p=P0(V1),*q=P1(V1),*cuts=kind==1||kind==4?P0(R(Y)):R(Y),*a=P0(cuts),*b=P1(cuts);
 const DefinitionExpr *typed=AND(U(finite,d),AND(A(perm,d,p),A(perm,d,q)));
 const DefinitionExpr *ends=AND(IN(a,d),AND(IN(b,d),NOT(EQ(a,b))));
 const DefinitionExpr *equation=A(swap,PAIR(d,PAIR(p,q)),PAIR(a,b));
 const DefinitionExpr *old=PAIR(d,p),*next=PAIR(d,q);
 const DefinitionExpr *same=EQ(A(orb,old,a),A(orb,old,b)),*joined=EQ(A(orb,next,a),A(orb,next,b));
 const DefinitionExpr *guard=AND(typed,AND(ends,equation));
 if(kind==0)return E(IMP(guard,AND(IMP(same,NOT(joined)),IMP(NOT(same),joined))));
 if(kind==5){
  Symbol graph=require_function_graph(s), ite=definition_symbol(s,"ite.Ite"),at=require_graph_apply(s);
  const DefinitionExpr *stops=OR(EQ(B,L(a)),EQ(B,L(b)));
  const DefinitionExpr *step=A(ite,stops,PAIR(B,A(at,L(p),B))),*stopped=A(graph,d,step);
  return E(IMP(AND(guard,same),
    EQ(A(orb,next,b),A(orb,PAIR(d,stopped),A(at,p,a)))));
 }
 if(kind==1){
  const DefinitionExpr *x=P1(R(Y)),*op=A(orb,old,x),*oq=A(orb,next,x),*before=NOT(OR(IN(a,op),IN(b,op)));
  const DefinitionExpr *after=NOT(OR(IN(a,oq),IN(b,oq))),*match=EQ(op,oq);
  return E(IMP(AND(guard,IN(x,d)),AND(IMP(before,match),IMP(after,match))));
 }
 if(kind==3||kind==4){
  Symbol join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *unioned=A(join,A(orb,old,a),A(orb,old,b));
  const DefinitionExpr *merge=AND(guard,NOT(same));
  if(kind==3)return E(IMP(merge,EQ(A(orb,next,a),unioned)));
  const DefinitionExpr *u=P0(P1(R(Y))),*v=P1(P1(R(Y)));
  const DefinitionExpr *before=IN(v,A(orb,old,u)),*after=IN(v,A(orb,next,u));
  return E(IMP(AND(merge,IN(u,d)),EQ(after,OR(before,AND(IN(u,unioned),IN(v,unioned))))));
 }
 Symbol family=require_orbit_family(s),card=require_nat_cardinality(s),succ=require_successor(s);
 const DefinitionExpr *op=U(card,A(family,d,p)),*oq=U(card,A(family,d,q));
 return E(IMP(guard,AND(IMP(same,EQ(U(succ,op),oq)),IMP(NOT(same),EQ(U(succ,oq),op)))));
}
static Symbol permutation_swap_orbits(DefinitionState *s){return permutation_swap_law(s,0);}
static Symbol permutation_swap_unaffected(DefinitionState *s){return permutation_swap_law(s,1);}
static Symbol permutation_swap_count(DefinitionState *s){return permutation_swap_law(s,2);}
static Symbol permutation_swap_merged_orbit(DefinitionState *s){return permutation_swap_law(s,3);}
static Symbol permutation_swap_merge_relation(DefinitionState *s){return permutation_swap_law(s,4);}
static Symbol permutation_swap_split_orbit(DefinitionState *s){return permutation_swap_law(s,5);}

static Symbol patch_partition(DefinitionState *s,bool overlap) {
 Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),
   disk=four_color_patch_require(s,PATCH_DISK_INJECTION),mapped=four_color_patch_require(s,PATCH_DISK_IMAGE_BOUNDARY),
   rem=four_color_patch_require(s,PATCH_REMAINDER_INJECTION),ambient=four_color_patch_require(s,PATCH_AMBIENT),
   image=require_function_image(s),darts=require_map_darts(s),join=definition_symbol(s,"set.Union2"),
   meet=require_intersection(s);
 const DefinitionExpr *d=U(image,U(disk,R(X))),*j=U(image,U(rem,R(X))),*b=U(image,U(mapped,R(X))),
   *carrier=U(darts,U(ambient,R(X)));
 const DefinitionExpr *result=overlap?AND(EQ(A(join,d,j),carrier),EQ(A(meet,d,j),b)):SUBSET(b,d);
 return E(IMP(U(valid,R(X)),result));
}
static Symbol patch_boundary_subset(DefinitionState *s){return patch_partition(s,false);}
static Symbol patch_cover_overlap(DefinitionState *s){return patch_partition(s,true);}
static Symbol patch_dart_count(DefinitionState *s){
  Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),darts=require_map_darts(s),
    card=require_nat_cardinality(s),add=require_integer_add(s),len=require_list_length(s);
  Symbol disk=four_color_patch_require(s,PATCH_DISK_MAP),rem=four_color_patch_require(s,PATCH_REMAINDER_MAP),
    ambient=four_color_patch_require(s,PATCH_AMBIENT),boundary=four_color_patch_require(s,PATCH_DISK_BOUNDARY);
  const DefinitionExpr *d=U(card,U(darts,U(disk,R(X)))),*r=U(card,U(darts,U(rem,R(X)))),
    *m=U(card,U(darts,U(ambient,R(X)))),*n=U(len,U(boundary,R(X)));
  return E(IMP(U(valid,R(X)),EQ(A(add,d,r),A(add,n,m))));
}
static Symbol patch_replacement_smaller(DefinitionState *s){
  Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),darts=require_map_darts(s),
    card=require_nat_cardinality(s),len=require_list_length(s),disk=four_color_patch_require(s,PATCH_DISK_MAP),
    rem=four_color_patch_require(s,PATCH_REMAINDER_MAP),ambient=four_color_patch_require(s,PATCH_AMBIENT),
    boundary=four_color_patch_require(s,PATCH_DISK_BOUNDARY);
  const DefinitionExpr *p=R(X),*q=R(Y),*pd=U(card,U(darts,U(disk,p))),*qd=U(card,U(darts,U(disk,q)));
  const DefinitionExpr *pr=U(card,U(darts,U(rem,p))),*qr=U(card,U(darts,U(rem,q)));
  const DefinitionExpr *pm=U(card,U(darts,U(ambient,p))),*qm=U(card,U(darts,U(ambient,q)));
  const DefinitionExpr *same=AND(EQ(qd,pd),EQ(U(len,U(boundary,q)),U(len,U(boundary,p))));
  const DefinitionExpr *guard=AND(U(valid,p),AND(U(valid,q),AND(same,IN(qr,pr))));
  return E(IMP(guard,IN(qm,pm)));
}
static Symbol patch_plain(DefinitionState *s){
  Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),plain=require_map_plain(s),
    ambient=four_color_patch_require(s,PATCH_AMBIENT),disk=four_color_patch_require(s,PATCH_DISK_MAP),
    rem=four_color_patch_require(s,PATCH_REMAINDER_MAP),boundary=four_color_patch_require(s,PATCH_DISK_BOUNDARY),
    image=require_function_image(s),normal=require_to_list(s),darts=require_map_darts(s),edge=require_map_edge(s),at=require_graph_apply(s);
  const DefinitionExpr *patch=R(X),*d=U(disk,patch),*ring=U(image,U(normal,U(boundary,patch))),*e=U(edge,d);
  const DefinitionExpr *y=A(at,L(e),B),*out=AND(IN(B,L(U(darts,d))),NOT(IN(B,L(ring))));
  const DefinitionExpr *local=AI(out,AND(EQ(A(at,L(e),y),B),NOT(EQ(y,B))));
  return E(IMP(AND(U(valid,patch),AND(U(plain,U(rem,patch)),local)),U(plain,U(ambient,patch))));
}
static Symbol patch_precubic(DefinitionState *s){
  Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),precubic=require_map_precubic(s),
    quasi=require_map_quasicubic(s),ambient=four_color_patch_require(s,PATCH_AMBIENT),disk=four_color_patch_require(s,PATCH_DISK_MAP),
    rem=four_color_patch_require(s,PATCH_REMAINDER_MAP),boundary=four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY);
  const DefinitionExpr *p=R(X);
  return E(IMP(AND(U(valid,p),AND(U(precubic,U(disk,p)),A(quasi,U(rem,p),U(boundary,p)))),U(precubic,U(ambient,p))));
}
static Symbol patch_bridgeless_transport(DefinitionState *s,bool fromSides){
  Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),bridge=require_map_bridgeless(s),
    ambient=four_color_patch_require(s,PATCH_AMBIENT),disk=four_color_patch_require(s,PATCH_DISK_MAP),
    rem=four_color_patch_require(s,PATCH_REMAINDER_MAP),boundary=four_color_patch_require(s,PATCH_DISK_BOUNDARY),
    chord=require_map_chordless_edge_boundary(s);
  const DefinitionExpr *p=R(X),*A0=U(bridge,U(ambient,p)),*d=U(disk,p),*D=U(bridge,d),*R0=U(bridge,U(rem,p));
  if(fromSides){
    const DefinitionExpr *areas=AND(D,AND(R0,A(chord,d,U(boundary,p))));
    return E(IMP(AND(U(valid,p),areas),A0));
  }
  return E(IMP(AND(U(valid,p),A0),AND(D,R0)));
}
static Symbol patch_bridgeless_from_sides(DefinitionState *s){return patch_bridgeless_transport(s,true);}
static Symbol patch_bridgeless_sides(DefinitionState *s){return patch_bridgeless_transport(s,false);}
static Symbol patch_reverse_list(DefinitionState *s,unsigned kind) {
 Operations o=operations(s);Symbol rev=four_color_patch_require(s,PATCH_REVERSE_LIST),
   list=require_to_list(s),len=require_list_length(s),valid=require_is_list(s),
   image=require_function_image(s),at=require_graph_apply(s),index=require_color_reverse_index(s);
 const DefinitionExpr *old=U(list,R(X)),*n=U(len,old),*word=U(rev,R(X));
 if(kind==0)return E(AND(U(valid,word),EQ(U(len,word),n)));
 if(kind==1)return E(IMP(IN(R(Y),n),EQ(A(at,word,R(Y)),A(at,old,A(index,n,R(Y))))));
 return E(EQ(U(image,word),U(image,old)));
}
static Symbol patch_reverse_shape(DefinitionState *s){return patch_reverse_list(s,0);}
static Symbol patch_reverse_value(DefinitionState *s){return patch_reverse_list(s,1);}
static Symbol patch_reverse_range(DefinitionState *s){return patch_reverse_list(s,2);}
static Symbol patch_reverse_involution(DefinitionState *s){
  Operations o=operations(s);Symbol reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),typed=require_is_list(s);
  return E(IMP(U(typed,R(X)),EQ(U(reverse,U(reverse,R(X))),R(X))));
}
static Symbol patch_boundary_images(DefinitionState *s) {
 Operations o=operations(s);Symbol image=require_function_image(s),list=require_to_list(s),
   at=require_graph_apply(s),setImage=definition_symbol(s,"set.Image");
 Symbol bd=four_color_patch_require(s,PATCH_DISK_BOUNDARY),br=four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY),
   hd=four_color_patch_require(s,PATCH_DISK_INJECTION),hr=four_color_patch_require(s,PATCH_REMAINDER_INJECTION),
   md=four_color_patch_require(s,PATCH_DISK_IMAGE_BOUNDARY),mr=four_color_patch_require(s,PATCH_REMAINDER_IMAGE_BOUNDARY);
 const DefinitionExpr *disk=EQ(U(image,U(md,R(X))),
   A(setImage,U(image,U(list,U(bd,R(X)))),A(at,L(U(hd,R(X))),B)));
 const DefinitionExpr *rem=EQ(U(image,U(mr,R(X))),
   A(setImage,U(image,U(list,U(br,R(X)))),A(at,L(U(hr,R(X))),B)));
 return E(AND(disk,rem));
}
static Symbol patch_seam_member(DefinitionState *s,bool remainder) {
 Operations o=operations(s);Symbol image=require_function_image(s),list=require_to_list(s),
   at=require_graph_apply(s),darts=require_map_darts(s),valid=four_color_patch_require(s,PATCH_VALID);
 Symbol word=four_color_patch_require(s,remainder?PATCH_REMAINDER_BOUNDARY:PATCH_DISK_BOUNDARY);
 Symbol map=four_color_patch_require(s,remainder?PATCH_REMAINDER_MAP:PATCH_DISK_MAP);
 Symbol h=four_color_patch_require(s,remainder?PATCH_REMAINDER_INJECTION:PATCH_DISK_INJECTION);
 Symbol other=four_color_patch_require(s,remainder?PATCH_DISK_INJECTION:PATCH_REMAINDER_INJECTION);
 const DefinitionExpr *typed=IN(R(Y),U(darts,U(map,R(X))));
 const DefinitionExpr *thisImage=IN(A(at,U(h,R(X)),R(Y)),U(image,U(other,R(X))));
 return E(IMP(AND(U(valid,R(X)),typed),EQ(thisImage,IN(R(Y),U(image,U(list,U(word,R(X))))))));
}
static Symbol patch_disk_seam(DefinitionState *s){return patch_seam_member(s,false);}
static Symbol patch_remainder_seam(DefinitionState *s){return patch_seam_member(s,true);}
static Symbol patch_boundary_lengths(DefinitionState *s) {
 Operations o=operations(s);
 Symbol valid=four_color_patch_require(s,PATCH_VALID),len=require_list_length(s);
 Symbol bd=four_color_patch_require(s,PATCH_DISK_BOUNDARY),br=four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY);
 return E(IMP(U(valid,R(X)),EQ(U(len,U(br,R(X))),U(len,U(bd,R(X))))));
}
static Symbol patch_boundary_match(DefinitionState *s) {
 Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),norm=require_to_list(s),
   len=require_list_length(s),rev=require_color_reverse_index(s),at=require_graph_apply(s),darts=require_map_darts(s);
 Symbol bd=four_color_patch_require(s,PATCH_DISK_BOUNDARY),br=four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY),
   md=four_color_patch_require(s,PATCH_DISK_MAP),mr=four_color_patch_require(s,PATCH_REMAINDER_MAP),
   hd=four_color_patch_require(s,PATCH_DISK_INJECTION),hr=four_color_patch_require(s,PATCH_REMAINDER_INJECTION);
 const DefinitionExpr *d=U(norm,U(bd,R(X))),*r=U(norm,U(br,R(X))),*n=U(len,d),*i=R(Y),*j=A(rev,n,i);
 const DefinitionExpr *x=A(at,d,j),*y=A(at,r,i),*a=A(at,U(hd,R(X)),x),*b=A(at,U(hr,R(X)),y);
 const DefinitionExpr *typed=AND(IN(x,U(darts,U(md,R(X)))),IN(y,U(darts,U(mr,R(X)))));
 return E(IMP(AND(U(valid,R(X)),IN(i,U(len,r))),AND(IN(j,n),AND(typed,EQ(a,b)))));
}
static Symbol patch_seam_step(DefinitionState *s) {
 Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),norm=require_to_list(s),
   len=require_list_length(s),next=require_natural_successor(s),rev=require_color_reverse_index(s),
   at=require_graph_apply(s),edge=require_map_edge(s),node=require_map_node(s),darts=require_map_darts(s);
 Symbol bd=four_color_patch_require(s,PATCH_DISK_BOUNDARY),br=four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY),
   md=four_color_patch_require(s,PATCH_DISK_MAP),mr=four_color_patch_require(s,PATCH_REMAINDER_MAP),
   hd=four_color_patch_require(s,PATCH_DISK_INJECTION),hr=four_color_patch_require(s,PATCH_REMAINDER_INJECTION);
 const DefinitionExpr *d=U(norm,U(bd,R(X))),*r=U(norm,U(br,R(X))),*n=U(len,d),*i=R(Y);
 const DefinitionExpr *succ=U(next,i),*j=A(rev,n,ITE(EQ(succ,n),ZERO,succ));
 const DefinitionExpr *x=A(at,d,i),*y=A(at,r,j),
   *e=A(at,U(edge,U(md,R(X))),x),*step=A(at,U(node,U(mr,R(X))),y);
 const DefinitionExpr *a=EQ(A(at,U(hd,R(X)),e),A(at,U(hr,R(X)),y));
 const DefinitionExpr *b=EQ(A(at,U(hd,R(X)),x),A(at,U(hr,R(X)),step));
 return E(IMP(AND(U(valid,R(X)),IN(i,n)),AND(IN(y,U(darts,U(mr,R(X)))),AND(a,b))));
}
static Symbol patch_disk_edge_boundary(DefinitionState *s) {
 Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),
   disk=four_color_patch_require(s,PATCH_DISK_MAP),word=four_color_patch_require(s,PATCH_DISK_BOUNDARY),
   list=require_to_list(s),image=require_function_image(s),darts=require_map_darts(s),
   edge=require_map_edge(s),at=require_graph_apply(s);
 const DefinitionExpr *m=U(disk,R(X)),*x=R(Y),*boundary=U(image,U(list,U(word,R(X))));
 return E(IMP(AND(U(valid,R(X)),IN(x,U(darts,m))),
   EQ(IN(A(at,U(edge,m),x),boundary),IN(x,boundary))));
}
static Symbol patch_seam_pair(DefinitionState *s) {
 Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),at=require_graph_apply(s),
   edge=require_map_edge(s),node=require_map_node(s),darts=require_map_darts(s);
 Symbol disk=four_color_patch_require(s,PATCH_DISK_MAP),rem=four_color_patch_require(s,PATCH_REMAINDER_MAP),
   hd=four_color_patch_require(s,PATCH_DISK_INJECTION),hr=four_color_patch_require(s,PATCH_REMAINDER_INJECTION);
 const DefinitionExpr *x=P0(R(Y)),*y=P1(R(Y)),*d=U(disk,R(X)),*r=U(rem,R(X)),
   *h=U(hd,R(X)),*j=U(hr,R(X));
 const DefinitionExpr *typed=AND(IN(x,U(darts,d)),IN(y,U(darts,r)));
 const DefinitionExpr *a=EQ(A(at,h,A(at,U(edge,d),x)),A(at,j,y)),
   *b=EQ(A(at,h,x),A(at,j,A(at,U(node,r),y)));
 return E(IMP(AND(U(valid,R(X)),typed),EQ(a,b)));
}
static Symbol patch_face_transport(DefinitionState *s,unsigned kind) {
 Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),at=require_graph_apply(s),
   face=require_map_face(s),darts=require_map_darts(s),list=require_to_list(s),image=require_function_image(s),
   ambient=four_color_patch_require(s,PATCH_AMBIENT);
 Symbol dm=four_color_patch_require(s,PATCH_DISK_MAP),rm=four_color_patch_require(s,PATCH_REMAINDER_MAP),
   hd=four_color_patch_require(s,PATCH_DISK_INJECTION),hr=four_color_patch_require(s,PATCH_REMAINDER_INJECTION);
 const DefinitionExpr *Amap=U(ambient,R(X)),*d=U(dm,R(X)),*r=U(rm,R(X)),*h=U(hd,R(X)),*j=U(hr,R(X));
 const DefinitionExpr *af=U(face,Amap),*df=U(face,d),*rf=U(face,r);
 if(kind==2){
   const DefinitionExpr *x=P0(R(Y)),*y=P1(R(Y)),*typed=AND(IN(x,U(darts,d)),IN(y,U(darts,r)));
   const DefinitionExpr *first=EQ(A(at,h,A(at,df,x)),A(at,af,A(at,j,y)));
   const DefinitionExpr *second=EQ(A(at,h,x),A(at,j,A(at,rf,y)));
   return E(IMP(AND(U(valid,R(X)),typed),EQ(first,second)));
 }
 Symbol ring=four_color_patch_require(s,kind?PATCH_REMAINDER_BOUNDARY:PATCH_DISK_BOUNDARY);
 const DefinitionExpr *x=R(Y),*side=kind?r:d,*inj=kind?j:h,*f=kind?rf:df,*fx=A(at,f,x);
 const DefinitionExpr *outside=NOT(IN(kind?fx:x,U(image,U(list,U(ring,R(X))))));
 const DefinitionExpr *typed=AND(IN(x,U(darts,side)),outside);
 return E(IMP(AND(U(valid,R(X)),typed),EQ(A(at,inj,fx),A(at,af,A(at,inj,x)))));
}
static Symbol patch_disk_face(DefinitionState *s){return patch_face_transport(s,0);}
static Symbol patch_remainder_face(DefinitionState *s){return patch_face_transport(s,1);}
static Symbol patch_mixed_face(DefinitionState *s){return patch_face_transport(s,2);}
static Symbol patch_disk_face_simple(DefinitionState *s) {
 Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),
   map=four_color_patch_require(s,PATCH_DISK_MAP),word=four_color_patch_require(s,PATCH_DISK_BOUNDARY),
   list=require_to_list(s),image=require_function_image(s),orbit=require_map_face_orbit(s);
 const DefinitionExpr *x=P0(R(Y)),*y=P1(R(Y)),*d=U(map,R(X)),*b=U(image,U(list,U(word,R(X))));
 return E(IMP(AND(U(valid,R(X)),AND(IN(x,b),AND(IN(y,b),IN(y,A(orbit,d,x))))),EQ(x,y)));
}
static Symbol patch_disk_face_orbit_transport(DefinitionState *s,bool step){
  Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),at=require_graph_apply(s),
    orbit=require_map_face_orbit(s),darts=require_map_darts(s),face=require_map_face(s);
  Symbol ambient=four_color_patch_require(s,PATCH_AMBIENT),disk=four_color_patch_require(s,PATCH_DISK_MAP),
    h=four_color_patch_require(s,PATCH_DISK_INJECTION);
  const DefinitionExpr *p=R(X),*m=U(disk,p),*a=U(ambient,p),*inj=U(h,p);
  const DefinitionExpr *x=step?R(Y):P0(R(Y)),*y=step?A(at,U(face,m),x):P1(R(Y));
  const DefinitionExpr *typed=IN(x,U(darts,m)),*local=step?typed:AND(typed,IN(y,A(orbit,m,x)));
  return E(IMP(AND(U(valid,p),local),IN(A(at,inj,y),A(orbit,a,A(at,inj,x)))));
}
static Symbol patch_disk_face_step_orbit(DefinitionState *s){return patch_disk_face_orbit_transport(s,true);}
static Symbol patch_disk_face_orbit(DefinitionState *s){return patch_disk_face_orbit_transport(s,false);}
static Symbol patch_remainder_face_step_orbit(DefinitionState *s){
  Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),at=require_graph_apply(s),
    orbit=require_map_face_orbit(s),darts=require_map_darts(s),face=require_map_face(s);
  Symbol ambient=four_color_patch_require(s,PATCH_AMBIENT),rem=four_color_patch_require(s,PATCH_REMAINDER_MAP),
    h=four_color_patch_require(s,PATCH_REMAINDER_INJECTION);
  const DefinitionExpr *p=R(X),*m=U(rem,p),*a=U(ambient,p),*inj=U(h,p),*x=R(Y),*y=A(at,U(face,m),x);
  return E(IMP(AND(U(valid,p),IN(x,U(darts,m))),IN(A(at,inj,y),A(orbit,a,A(at,inj,x)))));
}
static Symbol patch_remainder_face_orbit(DefinitionState *s){
  Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),at=require_graph_apply(s),
    orbit=require_finite_orbit(s),darts=require_map_darts(s),face=require_map_face(s),
    image=definition_symbol(s,"set.Image"),range=require_function_image(s),meet=require_intersection(s);
  Symbol ambient=four_color_patch_require(s,PATCH_AMBIENT),rem=four_color_patch_require(s,PATCH_REMAINDER_MAP),
    h=four_color_patch_require(s,PATCH_REMAINDER_INJECTION);
  const DefinitionExpr *p=R(X),*m=U(rem,p),*a=U(ambient,p),*inj=U(h,p),*x=R(Y);
  const DefinitionExpr *D=U(darts,m),*A0=U(darts,a);
  const DefinitionExpr *old=A(orbit,PAIR(D,U(face,m)),x),*newOrbit=A(orbit,PAIR(A0,U(face,a)),A(at,inj,x));
  const DefinitionExpr *projection=A(meet,newOrbit,U(range,inj)),*transport=A(image,old,A(at,L(inj),B));
  return E(IMP(AND(U(valid,p),IN(x,D)),EQ(projection,transport)));
}
static Symbol patch_disk_face_interior(DefinitionState *s){
  Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),at=require_graph_apply(s),
    orbit=require_finite_orbit(s),darts=require_map_darts(s),face=require_map_face(s),normal=require_to_list(s),
    image=definition_symbol(s,"set.Image"),range=require_function_image(s),apart=definition_symbol(s,"set.Disjoint");
  Symbol ambient=four_color_patch_require(s,PATCH_AMBIENT),disk=four_color_patch_require(s,PATCH_DISK_MAP),
    boundary=four_color_patch_require(s,PATCH_DISK_BOUNDARY),r=four_color_patch_require(s,PATCH_REMAINDER_INJECTION),
    h=four_color_patch_require(s,PATCH_DISK_INJECTION);
  const DefinitionExpr *p=R(X),*m=U(disk,p),*a=U(ambient,p),*inj=U(h,p),*x=R(Y);
  const DefinitionExpr *D=U(darts,m),*A0=U(darts,a),*rim=U(range,U(normal,U(boundary,p)));
  const DefinitionExpr *old=A(orbit,PAIR(D,U(face,m)),x),*fresh=A(orbit,PAIR(A0,U(face,a)),A(at,inj,x));
  const DefinitionExpr *transport=A(image,old,A(at,L(inj),B)),*J=U(range,U(r,p));
  return E(IMP(AND(U(valid,p),AND(IN(x,D),A(apart,old,rim))),AND(EQ(fresh,transport),A(apart,fresh,J))));
}
static Symbol patch_edge_node_count(DefinitionState *s){
  Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),darts=require_map_darts(s),
    edge=require_map_edge(s),node=require_map_node(s),family=require_orbit_family(s),card=require_nat_cardinality(s),
    add=require_integer_add(s),len=require_list_length(s),normal=require_to_list(s);
  Symbol ambient=four_color_patch_require(s,PATCH_AMBIENT),disk=four_color_patch_require(s,PATCH_DISK_MAP),
    rem=four_color_patch_require(s,PATCH_REMAINDER_MAP),bd=four_color_patch_require(s,PATCH_DISK_BOUNDARY);
  const DefinitionExpr *p=R(X),*m=U(ambient,p),*d=U(disk,p),*r=U(rem,p);
  const DefinitionExpr *E0=U(card,A(family,U(darts,m),U(edge,m))),*Ed=U(card,A(family,U(darts,d),U(edge,d))),
    *Er=U(card,A(family,U(darts,r),U(edge,r)));
  const DefinitionExpr *N0=U(card,A(family,U(darts,m),U(node,m))),*Nd=U(card,A(family,U(darts,d),U(node,d))),
    *Nr=U(card,A(family,U(darts,r),U(node,r)));
  const DefinitionExpr *guard=AND(U(valid,p),IN(ZERO,U(len,U(normal,U(bd,p)))));
  return E(IMP(guard,AND(EQ(A(add,Ed,Er),A(add,E0,ONE)),EQ(A(add,Nd,Nr),A(add,N0,ONE)))));
}
static Symbol patch_planar_from_sides(DefinitionState *s){
  Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),planar=require_map_planar(s),
    connected=require_map_connected(s),normal=require_to_list(s),len=require_list_length(s);
  Symbol ambient=four_color_patch_require(s,PATCH_AMBIENT),disk=four_color_patch_require(s,PATCH_DISK_MAP),
    rem=four_color_patch_require(s,PATCH_REMAINDER_MAP),bd=four_color_patch_require(s,PATCH_DISK_BOUNDARY);
  const DefinitionExpr *p=R(X),*m=U(ambient,p),*d=U(disk,p),*r=U(rem,p);
  const DefinitionExpr *geometry=AND(AND(U(connected,d),U(connected,r)),AND(U(planar,d),U(planar,r)));
  const DefinitionExpr *guard=AND(U(valid,p),AND(IN(ZERO,U(len,U(normal,U(bd,p)))),geometry));
  return E(IMP(guard,U(planar,m)));
}
static Symbol patch_planar_sides(DefinitionState *s){
  Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),planar=require_map_planar(s),
    connected=require_map_connected(s),normal=require_to_list(s),len=require_list_length(s);
  Symbol ambient=four_color_patch_require(s,PATCH_AMBIENT),disk=four_color_patch_require(s,PATCH_DISK_MAP),
    rem=four_color_patch_require(s,PATCH_REMAINDER_MAP),bd=four_color_patch_require(s,PATCH_DISK_BOUNDARY);
  const DefinitionExpr *p=R(X),*m=U(ambient,p),*d=U(disk,p),*r=U(rem,p);
  const DefinitionExpr *geometry=AND(AND(U(connected,d),U(connected,r)),U(planar,m));
  const DefinitionExpr *guard=AND(U(valid,p),AND(IN(ZERO,U(len,U(normal,U(bd,p)))),geometry));
  return E(IMP(guard,AND(U(planar,d),U(planar,r))));
}
static Symbol patch_connected_components(DefinitionState *s){
  Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),darts=require_map_darts(s),
    connected=require_map_connected(s),components=require_map_components(s),normal=require_to_list(s),len=require_list_length(s);
  Symbol ambient=four_color_patch_require(s,PATCH_AMBIENT),disk=four_color_patch_require(s,PATCH_DISK_MAP),
    rem=four_color_patch_require(s,PATCH_REMAINDER_MAP),bd=four_color_patch_require(s,PATCH_DISK_BOUNDARY);
  Symbol singleton=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *p=R(X),*m=U(ambient,p);
  const DefinitionExpr *from=AND(U(valid,p),AND(IN(ZERO,U(len,U(normal,U(bd,p)))),AND(U(connected,U(disk,p)),U(connected,U(rem,p)))));
  return E(IMP(from,EQ(U(components,m),U(singleton,U(darts,m)))));
}
static Symbol patch_face_count(DefinitionState *s){
  Operations o=operations(s);Symbol valid=four_color_patch_require(s,PATCH_VALID),darts=require_map_darts(s),face=require_map_face(s),
    family=require_orbit_family(s),card=require_nat_cardinality(s),add=require_integer_add(s),len=require_list_length(s);
  Symbol ambient=four_color_patch_require(s,PATCH_AMBIENT),disk=four_color_patch_require(s,PATCH_DISK_MAP),
    rem=four_color_patch_require(s,PATCH_REMAINDER_MAP),boundary=four_color_patch_require(s,PATCH_DISK_BOUNDARY);
  const DefinitionExpr *p=R(X),*m=U(ambient,p),*d=U(disk,p),*r=U(rem,p);
  const DefinitionExpr *A0=U(card,A(family,U(darts,m),U(face,m))),*F0=U(card,A(family,U(darts,d),U(face,d))),
    *F1=U(card,A(family,U(darts,r),U(face,r)));
  return E(IMP(U(valid,p),EQ(A(add,F0,F1),A(add,A0,U(len,U(boundary,p))))));
}
static Symbol patch_color_value(DefinitionState *s,bool remainder) {
 Operations o=operations(s);Symbol patch=four_color_patch_require(s,PATCH_VALID),
   agreement=four_color_patch_require(s,PATCH_COLOR_AGREEMENT),glue=four_color_patch_require(s,PATCH_GLUE_COLORING),
   at=require_graph_apply(s),darts=require_map_darts(s),color=require_to_four_color(s);
 Symbol map=four_color_patch_require(s,remainder?PATCH_REMAINDER_MAP:PATCH_DISK_MAP);
 Symbol injection=four_color_patch_require(s,remainder?PATCH_REMAINDER_INJECTION:PATCH_DISK_INJECTION);
 const DefinitionExpr *colors=P0(R(Y)),*x=P1(R(Y)),*selected=remainder?P1(colors):P0(colors);
 const DefinitionExpr *member=IN(x,U(darts,U(map,R(X))));
 const DefinitionExpr *guard=AND(U(patch,R(X)),remainder?AND(A(agreement,R(X),colors),member):member);
 return E(IMP(guard,EQ(U(color,A(at,A(glue,R(X),colors),A(at,U(injection,R(X)),x))),
   U(color,A(at,selected,x)))));
}
static Symbol patch_glue_disk_value(DefinitionState *s){return patch_color_value(s,false);}
static Symbol patch_glue_rem_value(DefinitionState *s){return patch_color_value(s,true);}
static Symbol patch_glue_coloring(DefinitionState *s) {
 Operations o=operations(s);Symbol patch=four_color_patch_require(s,PATCH_VALID),
   agreement=four_color_patch_require(s,PATCH_COLOR_AGREEMENT),glue=four_color_patch_require(s,PATCH_GLUE_COLORING),
   col=require_map_coloring(s),darts=require_map_darts(s),finite=require_finite(s),
   dom=require_function_domain(s),function=require_function(s);
 Symbol ambient=four_color_patch_require(s,PATCH_AMBIENT),disk=four_color_patch_require(s,PATCH_DISK_MAP),
   rem=four_color_patch_require(s,PATCH_REMAINDER_MAP);
 const DefinitionExpr *m=U(ambient,R(X)),*g=A(glue,R(X),R(Y));
 const DefinitionExpr *colorings=AND(A(col,U(disk,R(X)),P0(R(Y))),
   AND(A(col,U(rem,R(X)),P1(R(Y))),A(agreement,R(X),R(Y))));
 return E(IMP(AND(U(patch,R(X)),colorings),AND(U(function,g),
   AND(U(finite,g),AND(EQ(U(dom,g),U(darts,m)),A(col,m,g))))));
}
static Symbol patch_restrict_value(DefinitionState *s,bool remainder) {
 Operations o=operations(s);Symbol patch=four_color_patch_require(s,PATCH_VALID),
   restrictOp=four_color_patch_require(s,remainder?PATCH_RESTRICT_REMAINDER:PATCH_RESTRICT_DISK),
   at=require_graph_apply(s),darts=require_map_darts(s),color=require_to_four_color(s);
 Symbol map=four_color_patch_require(s,remainder?PATCH_REMAINDER_MAP:PATCH_DISK_MAP);
 Symbol injection=four_color_patch_require(s,remainder?PATCH_REMAINDER_INJECTION:PATCH_DISK_INJECTION);
 const DefinitionExpr *k=P0(R(Y)),*x=P1(R(Y)),*graph=A(restrictOp,R(X),k),*img=A(at,U(injection,R(X)),x);
 return E(IMP(AND(U(patch,R(X)),IN(x,U(darts,U(map,R(X))))),
   EQ(U(color,A(at,graph,x)),U(color,A(at,k,img)))));
}
static Symbol patch_restrict_disk_value(DefinitionState *s){return patch_restrict_value(s,false);}
static Symbol patch_restrict_rem_value(DefinitionState *s){return patch_restrict_value(s,true);}
static Symbol patch_disk_color_face(DefinitionState *s) {
 Operations o=operations(s);Symbol patch=four_color_patch_require(s,PATCH_VALID),at=require_graph_apply(s),
   darts=require_map_darts(s),color=require_to_four_color(s),face=require_map_face(s),col=require_map_coloring(s);
 Symbol disk=four_color_patch_require(s,PATCH_DISK_MAP),ambient=four_color_patch_require(s,PATCH_AMBIENT);
 Symbol injection=four_color_patch_require(s,PATCH_DISK_INJECTION);
 const DefinitionExpr *m=U(disk,R(X)),*k=P0(R(Y)),*x=P1(R(Y)),*h=U(injection,R(X)),*fx=A(at,U(face,m),x);
 const DefinitionExpr *premise=AND(A(col,U(ambient,R(X)),k),IN(x,U(darts,m)));
 return E(IMP(AND(U(patch,R(X)),premise),
   EQ(U(color,A(at,k,A(at,h,fx))),U(color,A(at,k,A(at,h,x))))));
}
static Symbol patch_restrict_colorings(DefinitionState *s) {
 Operations o=operations(s);Symbol patch=four_color_patch_require(s,PATCH_VALID),
   agreement=four_color_patch_require(s,PATCH_COLOR_AGREEMENT),col=require_map_coloring(s);
 Symbol ambient=four_color_patch_require(s,PATCH_AMBIENT),disk=four_color_patch_require(s,PATCH_DISK_MAP),
   rem=four_color_patch_require(s,PATCH_REMAINDER_MAP);
 Symbol d=four_color_patch_require(s,PATCH_RESTRICT_DISK),r=four_color_patch_require(s,PATCH_RESTRICT_REMAINDER);
 const DefinitionExpr *kd=A(d,R(X),R(Y)),*kr=A(r,R(X),R(Y));
 const DefinitionExpr *yes=AND(A(col,U(disk,R(X)),kd),AND(A(col,U(rem,R(X)),kr),A(agreement,R(X),PAIR(kd,kr))));
 return E(IMP(AND(U(patch,R(X)),A(col,U(ambient,R(X)),R(Y))),yes));
}
static Symbol map_xor_coloring_value(DefinitionState *s){
 Operations o=operations(s);Symbol shift=require_map_xor_coloring(s),at=require_graph_apply(s),
   color=require_to_four_color(s),xor=require_four_color_xor(s),dart=require_map_darts(s);
 const DefinitionExpr *map=V0,*args=V1,*x=R(Y),*graph=A(shift,map,args);
 const DefinitionExpr *value=A(xor,P0(args),U(color,A(at,P1(args),x)));
 return E(IMP(IN(x,U(dart,map)),EQ(U(color,A(at,graph,x)),value)));
}
static Symbol map_xor_coloring_preserves(DefinitionState *s){
 Operations o=operations(s);Symbol shift=require_map_xor_coloring(s),col=require_map_coloring(s);
 return E(IMP(A(col,R(X),P1(R(Y))),A(col,R(X),A(shift,R(X),R(Y)))));
}
static Symbol boundary_color_word(DefinitionState *s){
 Operations o=operations(s);Symbol op=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),word=require_is_color_word(s),
   len=require_list_length(s);
 const DefinitionExpr *w=A(op,R(X),R(Y));
 return E(AND(U(word,w),EQ(U(len,w),U(len,R(X)))));
}
static Symbol boundary_color_value(DefinitionState *s){
 Operations o=operations(s);Symbol op=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),
   len=require_list_length(s),normal=require_to_list(s),at=require_graph_apply(s),color=require_to_four_color(s);
 const DefinitionExpr *b=U(normal,V0),*i=R(Y);
 return E(IMP(IN(i,U(len,b)),EQ(A(at,A(op,V0,V1),i),U(color,A(at,V1,A(at,b,i))))));
}
static Symbol patch_trace_rule(DefinitionState *s,bool to_trace){
 Operations o=operations(s);Symbol patch=four_color_patch_require(s,PATCH_VALID),
   agreement=four_color_patch_require(s,PATCH_COLOR_AGREEMENT),
   compatible=four_color_patch_require(s,PATCH_TRACE_COMPATIBLE),
   aligned=four_color_patch_require(s,PATCH_ALIGNED_DISK_COLORING);
 const DefinitionExpr *trace=A(compatible,R(X),R(Y));
 const DefinitionExpr *same=A(agreement,R(X),to_trace?R(Y):PAIR(A(aligned,R(X),R(Y)),P1(R(Y))));
 return E(IMP(AND(U(patch,R(X)),to_trace?same:trace),to_trace?trace:same));
}
static Symbol patch_agreement_trace(DefinitionState *s){return patch_trace_rule(s,true);}
static Symbol patch_trace_agreement(DefinitionState *s){return patch_trace_rule(s,false);}
static Symbol patch_colorability(DefinitionState *s){
 Operations o=operations(s);Symbol patch=four_color_patch_require(s,PATCH_VALID),
   compatible=four_color_patch_require(s,PATCH_TRACE_COMPATIBLE),
   col=require_map_coloring(s),colorable=require_map_colorable(s);
 Symbol a=four_color_patch_require(s,PATCH_AMBIENT),d=four_color_patch_require(s,PATCH_DISK_MAP),
   r=four_color_patch_require(s,PATCH_REMAINDER_MAP);
 const DefinitionExpr *disk=A(col,L(U(d,R(X))),P0(B)),*rem=A(col,L(U(r,R(X))),P1(B));
 const DefinitionExpr *rhs=EX(AND(disk,AND(rem,A(compatible,L(R(X)),B))));
 return E(IMP(U(patch,R(X)),EQ(U(colorable,U(a,R(X))),rhs)));
}
static Symbol patch_colorability_trace_families(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=four_color_patch_require(s,PATCH_VALID),family=require_map_trace_family(s),
    colorable=require_map_colorable(s),rev=four_color_patch_require(s,PATCH_REVERSE_LIST),rot=require_list_rotate_once(s);
  Symbol ambient=four_color_patch_require(s,PATCH_AMBIENT),disk=four_color_patch_require(s,PATCH_DISK_MAP),
    rem=four_color_patch_require(s,PATCH_REMAINDER_MAP),bd=four_color_patch_require(s,PATCH_DISK_BOUNDARY),
    br=four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY);
  const DefinitionExpr *p=R(X),*t=P0(B),*u=P1(B);
  const DefinitionExpr *lhs=U(colorable,U(ambient,p)),*S=A(family,U(disk,p),U(bd,p)),*T=A(family,U(rem,p),U(br,p));
  const DefinitionExpr *rhs=EX(AND(IN(t,L(S)),AND(IN(u,L(T)),EQ(u,U(rot,U(rev,t))))));
  return E(IMP(U(valid,p),EQ(lhs,rhs)));
}

static Symbol reflection_rows(DefinitionState *s) {
 Operations o=operations(s);Symbol check=four_color_reflection_require(s,RF_CHECK),
   dart=four_color_reflection_require(s,RF_DART_ROW),ring=four_color_reflection_require(s,RF_RING_ROW),
   len=require_list_length(s);
 const DefinitionExpr *p=P0(R(X)),*q=P1(R(X)),*e=P0(p),*n=P0(P1(p)),*f=P0(P1(P1(p))),
   *qe=P0(q),*qn=P0(P1(q)),*qf=P0(P1(P1(q))),
   *r=P0(P1(P1(P1(p)))),*qr=P0(P1(P1(P1(q)))),*d=U(len,e),*k=U(len,r);
 const DefinitionExpr *shape=AND(EQ(U(len,n),d),AND(EQ(U(len,f),d),AND(EQ(U(len,qe),d),
   AND(EQ(U(len,qn),d),AND(EQ(U(len,qf),d),EQ(U(len,qr),k))))));
 const DefinitionExpr *dartRows=AI(IN(B,L(d)),A(dart,B,L(R(X))));
 const DefinitionExpr *ringRows=AI(IN(B,L(k)),A(ring,B,L(R(X))));
 return E(IMP(U(check,R(X)),AND(shape,AND(dartRows,ringRows))));
}

static Symbol reflection_reverse_index(DefinitionState *s) {
 Operations o=operations(s);Symbol nat=require_natural(s),reverse=require_color_reverse_index(s),
   sub=four_color_structure_require(s,SC_SUB),next=require_natural_successor(s);
 return E(IMP(AND(U(nat,R(X)),IN(R(Y),R(X))),
   EQ(A(sub,R(X),U(next,R(Y))),A(reverse,R(X),R(Y)))));
}

static Symbol reflection_ring(DefinitionState *s) {
 Operations o=operations(s);Symbol check=four_color_reflection_require(s,RF_CHECK),
   map=four_color_structure_require(s,SC_MAP),valid=require_is_finite_map(s),
   norm=require_to_list(s),mirror=require_map_mirror_ring(s);
 const DefinitionExpr *p=P0(R(X)),*q=P1(R(X)),*qm=U(map,q);
 const DefinitionExpr *pr=P0(P1(P1(P1(p)))),*qr=P0(P1(P1(P1(q))));
 return E(IMP(AND(U(check,R(X)),U(valid,qm)),EQ(U(norm,pr),A(mirror,qm,qr))));
}

static Symbol reflection_map(DefinitionState *s) {
 Operations o=operations(s);Symbol check=four_color_reflection_require(s,RF_CHECK),
   map=four_color_structure_require(s,SC_MAP),valid=require_is_finite_map(s),
   plain=require_map_plain(s),mirror=require_map_mirror(s);
 const DefinitionExpr *source=U(map,P0(R(X))),*target=U(map,P1(R(X)));
 return E(IMP(AND(U(check,R(X)),AND(U(valid,target),U(plain,target))),
   EQ(source,U(mirror,target))));
}

static Symbol reflection_patch(DefinitionState *s) {
 Operations o=operations(s);Symbol check=four_color_reflection_require(s,RF_CHECK),
   map=four_color_structure_require(s,SC_MAP),emb=require_map_embeddable(s),
   norm=require_to_list(s),mirror=require_map_mirror(s),ring=require_map_mirror_ring(s);
 const DefinitionExpr *p=P0(R(X)),*q=P1(R(X)),*source=U(map,p),*target=U(map,q);
 const DefinitionExpr *pr=P0(P1(P1(P1(p)))),*qr=P0(P1(P1(P1(q))));
 return E(IMP(AND(U(check,R(X)),A(emb,target,qr)),
   AND(EQ(source,U(mirror,target)),EQ(U(norm,pr),A(ring,target,qr)))));
}

static Symbol reflection_soundness(DefinitionState *s) {
 Operations o=operations(s);Symbol check=four_color_reflection_require(s,RF_CHECK),
   conclusion=four_color_reflection_require(s,RF_CONCLUSION);
 return E(IMP(U(check,R(X)),U(conclusion,R(X))));
}

static Symbol encoding_incidence_exhaustion(DefinitionState*s){
 Operations o=operations(s);Symbol check=four_color_encoding_require(s,AD_CHECK),cond=four_color_encoding_neighbor_condition(s),a=four_color_encoding_oriented_set(s),b=four_color_encoding_neighbor_set(s);
 return E(IMP(AND(U(check,R(X)),U(cond,R(X))),EQ(U(a,R(X)),U(b,R(X)))));
}
static Symbol encoding_complete(DefinitionState*s,bool indexed,bool condition){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),ad=four_color_encoding_require(s,AD_CHECK),conclusion=condition?four_color_encoding_neighbor_condition(s):four_color_encoding_require(s,AD_CONCLUSION);
 const DefinitionExpr*e=indexed?PAIR(P0(P0(P0(R(X)))),P1(R(X))):R(X);
 return E(IMP(AND(U(check,P0(R(X))),U(ad,e)),U(conclusion,e)));
}
static Symbol dense_encoding_neighbor_condition(DefinitionState*s){return encoding_complete(s,false,true);}
static Symbol indexed_encoding_neighbor_condition(DefinitionState*s){return encoding_complete(s,true,true);}
static Symbol dense_encoding_soundness(DefinitionState*s){return encoding_complete(s,false,false);}
static Symbol indexed_encoding_soundness(DefinitionState*s){return encoding_complete(s,true,false);}
static Symbol encoding_group_cardinality(DefinitionState*s){
 Operations o=operations(s);Symbol count=four_color_encoding_require(s,AD_GROUP_MEMBER_COUNT),row=four_color_encoding_require(s,AD_GROUP_MEMBER_ROW),card=require_cardinality(s),sel=require_select(s),nat=require_natural(s);
 return E(IMP(U(nat,R(X)),EQ(A(count,R(X),R(Y)),U(card,A(sel,R(X),A(row,B,L(R(Y))))))));
}
static Symbol encoding_edge_cardinality(DefinitionState*s){
 Operations o=operations(s);Symbol count=four_color_encoding_require(s,AD_EDGE_MATCH_COUNT),row=four_color_encoding_require(s,AD_EDGE_MATCH_ROW),card=require_cardinality(s),sel=require_select(s),nat=require_natural(s);
 return E(IMP(U(nat,R(X)),EQ(A(count,R(X),R(Y)),U(card,A(sel,R(X),A(row,B,L(R(Y))))))));
}
static Symbol encoding_internal_unique(DefinitionState*s){
 Operations o=operations(s);Symbol check=four_color_encoding_require(s,AD_CHECK),len=require_list_length(s),at=four_color_structure_require(s,SC_AT);
 const DefinitionExpr*word=P0(P0(P1(P1(R(X))))),*i=P0(R(Y)),*j=P1(R(Y)),*a=A(at,word,i),*b=A(at,word,j);
 const DefinitionExpr*same=OR(AND(EQ(P0(a),P0(b)),EQ(P1(a),P1(b))),AND(EQ(P0(a),P1(b)),EQ(P1(a),P0(b))));
 return E(IMP(U(check,R(X)),IMP(AND(IN(i,U(len,word)),AND(IN(j,U(len,word)),same)),EQ(i,j))));
}
static Symbol encoding_boundary_unique(DefinitionState*s){
 Operations o=operations(s);Symbol check=four_color_encoding_require(s,AD_CHECK),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),next=require_natural_successor(s);
 const DefinitionExpr*groups=P0(P1(P0(P1(P1(R(X)))))),*n=U(len,groups),*i=P0(R(Y)),*j=P1(R(Y)),*ni=ITE(EQ(U(next,i),n),ZERO,U(next,i)),*nj=ITE(EQ(U(next,j),n),ZERO,U(next,j));
 const DefinitionExpr*a=P0(A(at,groups,i)),*b=P0(A(at,groups,ni)),*c=P0(A(at,groups,j)),*d=P0(A(at,groups,nj)),*same=OR(AND(EQ(a,c),EQ(b,d)),AND(EQ(a,d),EQ(b,c)));
 return E(IMP(U(check,R(X)),IMP(AND(IN(i,n),AND(IN(j,n),same)),EQ(i,j))));
}
static Symbol encoding_degree_cardinality(DefinitionState*s,bool cross){
 Operations o=operations(s);Symbol row=four_color_encoding_require(s,cross?AD_CROSS_DEGREE_ROW:AD_DEGREE_ROW),sum=four_color_encoding_require(s,cross?AD_CROSS_DEGREE_SUM:AD_DEGREE_SUM),nat=require_natural(s),finite=require_finite(s),card=require_cardinality(s),single=definition_symbol(s,"set.Singleton"),product=definition_symbol(s,"set.CartProd"),un=definition_symbol(s,"set.Iunion");
 const DefinitionExpr*d=A(un,R(X),A(product,U(single,B),A(row,B,L(R(Y)))));
 return E(IMP(U(nat,R(X)),AND(U(finite,d),EQ(A(sum,R(X),R(Y)),U(card,d)))));
}
static Symbol encoding_degrees(DefinitionState*s){return encoding_degree_cardinality(s,false);}
static Symbol encoding_cross_degrees(DefinitionState*s){return encoding_degree_cardinality(s,true);}
static Symbol encoding_incidences(DefinitionState*s,bool cross){
 Operations o=operations(s);Symbol check=four_color_encoding_require(s,AD_CHECK),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),row=four_color_encoding_require(s,cross?AD_CROSS_DEGREE_ROW:AD_DEGREE_ROW),sum=four_color_encoding_require(s,cross?AD_CROSS_DEGREE_SUM:AD_DEGREE_SUM),un=definition_symbol(s,"set.Iunion"),single=definition_symbol(s,"set.Singleton"),prod=definition_symbol(s,"set.CartProd"),image=definition_symbol(s,"set.Image"),card=require_cardinality(s),finite=require_finite(s);
 Symbol ns=E(P0(R(X)));for(unsigned j=0;j<SC_NEIGHBORS;++j)ns=E(P1(R(ns)));ns=E(P0(R(ns)));
 const DefinitionExpr*groups=P0(P1(P0(P1(P1(R(X)))))),*n=cross?U(len,groups):U(len,P0(P1(R(X)))),*domain=A(un,n,A(prod,U(single,B),A(row,B,L(R(X))))),*group=A(at,L(groups),P0(B)),*body=cross?PAIR(P0(group),A(at,P1(group),P1(B))):PAIR(P0(B),A(at,A(at,L(R(ns)),P0(B)),P1(B))),*incidences=A(image,domain,body);
 return E(IMP(U(check,R(X)),AND(U(finite,incidences),EQ(A(sum,n,R(X)),U(card,incidences)))));
}
static Symbol encoding_neighbor_incidences(DefinitionState*s){return encoding_incidences(s,false);}
static Symbol encoding_cross_incidences(DefinitionState*s){return encoding_incidences(s,true);}

static Symbol encoding_vertices(DefinitionState*s){
 Operations o=operations(s);Symbol check=four_color_encoding_require(s,AD_CHECK),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),vertices=require_diagram_code_vertices(s),image=definition_symbol(s,"set.Image");
 const DefinitionExpr*names=P0(P1(R(X))),*code=P0(P1(P1(P1(R(X)))));
 return E(IMP(U(check,R(X)),EQ(U(vertices,code),A(image,U(len,names),A(at,L(names),B)))));
}
static Symbol encoding_edges_subset(DefinitionState*s){
 Operations o=operations(s);Symbol check=four_color_encoding_require(s,AD_CHECK),graph=four_color_structure_require(s,SC_GRAPH),decoded=require_diagram_code_graph(s),relabel=require_graph_relabel(s),norm=require_to_list(s);
 const DefinitionExpr*names=P0(P1(R(X))),*code=P0(P1(P1(P1(R(X)))));
 return E(IMP(U(check,R(X)),A(o.subset,P1(U(decoded,code)),P1(A(relabel,U(graph,P0(R(X))),U(norm,names))))));
}
static Symbol encoding_edges_equal(DefinitionState*s){
 Operations o=operations(s);Symbol check=four_color_encoding_require(s,AD_CHECK),cond=four_color_encoding_neighbor_condition(s),graph=four_color_structure_require(s,SC_GRAPH),decoded=require_diagram_code_graph(s),relabel=require_graph_relabel(s),norm=require_to_list(s);
 const DefinitionExpr*names=P0(P1(R(X))),*code=P0(P1(P1(P1(R(X)))));
 return E(IMP(AND(U(check,R(X)),U(cond,R(X))),EQ(P1(U(decoded,code)),P1(A(relabel,U(graph,P0(R(X))),U(norm,names))))));
}
static Symbol encoding_group_unique(DefinitionState*s){
 Operations o=operations(s);Symbol check=four_color_encoding_require(s,AD_CHECK),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),graph=require_function_graph(s),inj=require_injective_function(s);
 const DefinitionExpr*groups=P0(P1(P0(P1(P1(R(X))))));
 return E(IMP(U(check,R(X)),U(inj,A(graph,U(len,groups),P0(A(at,L(groups),B))))));
}
static Symbol structure_count_injective(DefinitionState*s){
 Operations o=operations(s);Symbol len=require_list_length(s),at=four_color_structure_require(s,SC_AT),count=four_color_structure_require(s,SC_COUNT),norm=require_to_list(s),inj=require_injective_function(s);
 return E(IMP(AI(IN(B,L(U(len,R(X)))),EQ(A(count,L(U(len,R(X))),PAIR(L(R(X)),A(at,L(R(X)),B))),ONE)),U(inj,U(norm,R(X)))));
}
static Symbol encoding_row_injective(DefinitionState*s,bool cross){
 Operations o=operations(s);Symbol check=four_color_encoding_require(s,AD_CHECK),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),norm=require_to_list(s),inj=require_injective_function(s);
 Symbol table=cross?E(P0(P1(P0(P1(P1(R(X))))))):E(P0(R(X)));
 if(!cross){for(unsigned j=0;j<SC_NEIGHBORS;++j)table=E(P1(R(table)));table=E(P0(R(table)));}
 const DefinitionExpr*n=cross?U(len,R(table)):U(len,P0(P1(R(X))));
 const DefinitionExpr*row=cross?P1(A(at,L(R(table)),B)):A(at,L(R(table)),B);
 return E(IMP(U(check,R(X)),AI(IN(B,L(n)),U(inj,U(norm,row)))));
}
static Symbol encoding_neighbors_injective(DefinitionState*s){return encoding_row_injective(s,false);}
static Symbol encoding_cross_injective(DefinitionState*s){return encoding_row_injective(s,true);}
static Symbol structural_contract_bounds(DefinitionState*s,bool indexed){
 Operations o=operations(s);Symbol data=indexed?E(P0(P0(R(X)))):X,tail=data,fields[SC_FIELDS],p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
 for(unsigned i=0;i<SC_FIELDS;++i){fields[i]=definition_unary(s,p0,tail);tail=definition_unary(s,p1,tail);}
 Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),len=require_list_length(s),at=four_color_structure_require(s,SC_AT);
 const DefinitionExpr*c=A(at,L(R(fields[SC_CONTRACT_LABELS])),B),*n=L(U(len,R(fields[SC_REPS])));
 return E(IMP(U(check,R(X)),AI(IN(B,L(U(len,R(fields[SC_CONTRACT_LABELS])))),AND(IN(P0(c),n),IN(P1(c),n)))));
}
static Symbol dense_contract_bounds(DefinitionState*s){return structural_contract_bounds(s,false);}
static Symbol indexed_contract_bounds(DefinitionState*s){return structural_contract_bounds(s,true);}
static Symbol encoding_contract(DefinitionState*s,bool indexed){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),ad=four_color_encoding_require(s,AD_CHECK),cset=four_color_encoding_require(s,AD_CONTRACT_SET),relabel=require_graph_relabel(s),norm=require_to_list(s),len=require_list_length(s);
 Symbol data=indexed?E(P0(P0(P0(R(X))))):E(P0(R(X))),e=indexed?E(PAIR(R(data),P1(R(X)))):X,tail=data,p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
 for(unsigned i=0;i<SC_CONTRACT_LABELS;++i)tail=definition_unary(s,p1,tail);
 Symbol cc=definition_unary(s,p0,tail);
 const DefinitionExpr*names=P0(P1(R(e))),*contracts=P1(P1(P1(P1(R(e)))));
 return E(IMP(AND(U(check,P0(R(X))),U(ad,R(e))),EQ(U(cset,contracts),P1(A(relabel,PAIR(U(len,names),U(cset,R(cc))),U(norm,names))))));
}
static Symbol dense_encoding_contract(DefinitionState*s){return encoding_contract(s,false);}
static Symbol indexed_encoding_contract(DefinitionState*s){return encoding_contract(s,true);}
static Symbol encoding_names(DefinitionState*s){
 Operations o=operations(s);Symbol check=four_color_encoding_require(s,AD_CHECK),norm=require_to_list(s),inj=require_injective_function(s),domain=require_function_domain(s),len=require_list_length(s);
 const DefinitionExpr*names=P0(P1(R(X)));
 return E(IMP(U(check,R(X)),AND(U(inj,U(norm,names)),EQ(U(domain,U(norm,names)),U(len,names)))));
}
static Symbol encoding_ring_labels(DefinitionState*s){
 Operations o=operations(s);Symbol check=four_color_encoding_require(s,AD_CHECK),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),fn=require_function_graph(s),ring=require_diagram_code_ring(s);
 Symbol ds=E(P0(R(X))),names=E(P0(P1(R(X)))),code=E(P0(P1(P1(P1(R(X)))))),tail=ds,p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
 for(unsigned j=0;j<SC_RING_LABELS;++j)tail=definition_unary(s,p1,tail);
 Symbol labels=definition_unary(s,p0,tail);
 return E(IMP(U(check,R(X)),EQ(U(ring,R(code)),A(fn,U(len,R(labels)),A(at,L(R(names)),A(at,L(R(labels)),B))))));
}
static Symbol structural_label_equation(DefinitionState*s,bool indexed,unsigned part){
 Operations o=operations(s);Symbol data=indexed?E(P0(P0(R(X)))):X;
 Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK);
 Symbol len=require_list_length(s),at=four_color_structure_require(s,SC_AT),fn=require_function_graph(s),image=definition_symbol(s,"set.Image"),range=require_function_image(s),upair=definition_symbol(s,"set.Upair");
 Symbol fields[18],tail=data,p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
 for(unsigned i=0;i<18;++i){fields[i]=definition_unary(s,p0,tail);tail=definition_unary(s,p1,tail);}
 const DefinitionExpr*label=R(fields[SC_LABEL]),*ring=R(fields[SC_RING]),*word=R(fields[SC_CONTRACT]),*edges=R(fields[SC_EDGE]);
 if(part>=2){
  Symbol graph=four_color_structure_require(s,SC_GRAPH),constructor=part==3?o.pair:upair,un=definition_symbol(s,"set.Iunion"),norm=require_to_list(s);
  const DefinitionExpr*n=U(len,R(fields[SC_REPS]));
  Symbol left=part==3?E(PAIR(n,A(un,n,A(image,U(range,U(norm,A(at,L(R(fields[SC_NEIGHBORS])),B))),PAIR(L(B),B))))):E(U(graph,R(data)));
  return E(IMP(U(check,R(X)),EQ(R(left),PAIR(n,A(image,U(len,edges),A(constructor,A(at,L(label),B),A(at,L(label),A(at,L(edges),B))))))));
 }
 if(part==0)return E(IMP(U(check,R(X)),EQ(A(fn,U(len,ring),A(at,L(label),A(at,L(ring),B))),R(fields[SC_RING_LABELS]))));
 return E(IMP(U(check,R(X)),EQ(A(image,U(len,word),A(upair,A(at,L(label),A(at,L(word),B)),A(at,L(label),A(at,L(edges),A(at,L(word),B))))),A(image,U(range,R(fields[SC_CONTRACT_LABELS])),A(upair,P0(B),P1(B))))));
}
static Symbol dense_ring_labels(DefinitionState*s){return structural_label_equation(s,false,0);}
static Symbol indexed_ring_labels(DefinitionState*s){return structural_label_equation(s,true,0);}
static Symbol dense_contract_labels(DefinitionState*s){return structural_label_equation(s,false,1);}
static Symbol indexed_contract_labels(DefinitionState*s){return structural_label_equation(s,true,1);}
static Symbol indexed_graph_labels(DefinitionState*s){return structural_label_equation(s,true,2);}
static Symbol dense_graph_labels(DefinitionState*s){return structural_label_equation(s,false,2);}
static Symbol indexed_directed_labels(DefinitionState*s){return structural_label_equation(s,true,3);}
static Symbol dense_directed_labels(DefinitionState*s){return structural_label_equation(s,false,3);}
static Symbol structure_cyclic_no_two_cycle(DefinitionState*s){
 Operations o=operations(s);Symbol len=require_list_length(s),next=require_natural_successor(s);
 const DefinitionExpr*n=U(len,R(X)),*si=U(next,R(Y)),*j=ITE(EQ(si,n),ZERO,si),*sj=U(next,j);
 return E(IMP(AND(IN(U(next,U(next,ZERO)),n),IN(R(Y),n)),NOT(EQ(ITE(EQ(sj,n),ZERO,sj),R(Y)))));
}
static Symbol structure_neighbor_symmetry(DefinitionState*s,bool indexed,bool distinct){
 Operations o=operations(s);Symbol data=indexed?E(P0(P0(R(X)))):X,fields[SC_FIELDS],tail=data;
 for(unsigned j=0;j<SC_FIELDS;++j){fields[j]=E(P0(R(tail)));tail=E(P1(R(tail)));}
 Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),norm=require_to_list(s),range=require_function_image(s);
 const DefinitionExpr*u=P0(R(Y)),*v=P1(R(Y)),*n=U(len,R(fields[SC_REPS]));
 return E(IMP(U(check,R(X)),IMP(AND(IN(u,n),IN(v,U(range,U(norm,A(at,R(fields[SC_NEIGHBORS]),u))))),(distinct?NOT(EQ(u,v)):AND(IN(v,n),IN(u,U(range,U(norm,A(at,R(fields[SC_NEIGHBORS]),v)))))))));
}
static Symbol dense_neighbor_symmetry(DefinitionState*s){return structure_neighbor_symmetry(s,false,false);}
static Symbol indexed_neighbor_symmetry(DefinitionState*s){return structure_neighbor_symmetry(s,true,false);}
static Symbol dense_neighbor_distinct(DefinitionState*s){return structure_neighbor_symmetry(s,false,true);}
static Symbol indexed_neighbor_distinct(DefinitionState*s){return structure_neighbor_symmetry(s,true,true);}
static Symbol structure_edge_distinct(DefinitionState*s,bool indexed){
 Operations o=operations(s);Symbol data=indexed?E(P0(P0(R(X)))):X,fields[SC_FIELDS],tail=data;
 for(unsigned j=0;j<SC_FIELDS;++j){fields[j]=E(P0(R(tail)));tail=E(P1(R(tail)));}
 Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),len=require_list_length(s),at=four_color_structure_require(s,SC_AT);
 return E(IMP(U(check,R(X)),AI(IN(B,L(U(len,R(fields[SC_EDGE])))),NOT(EQ(A(at,L(R(fields[SC_LABEL])),B),A(at,L(R(fields[SC_LABEL])),A(at,L(R(fields[SC_EDGE])),B)))))));
}
static Symbol dense_edge_distinct(DefinitionState*s){return structure_edge_distinct(s,false);}
static Symbol indexed_edge_distinct(DefinitionState*s){return structure_edge_distinct(s,true);}
static Symbol structure_face_labels(DefinitionState*s){
 Operations o=operations(s);Symbol check=four_color_structure_require(s,SC_CHECK),at=four_color_structure_require(s,SC_AT),len=require_list_length(s),norm=require_to_list(s),orbit=require_finite_orbit(s),fields[SC_FIELDS],tail=X,p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
 for(unsigned j=0;j<SC_FIELDS;++j){fields[j]=definition_unary(s,p0,tail);tail=definition_unary(s,p1,tail);}
 const DefinitionExpr*d=U(len,R(fields[SC_EDGE])),*f=U(norm,R(fields[SC_FACE])),*labels=R(fields[SC_LABEL]);
 return E(IMP(AND(U(check,R(X)),IN(R(Y),d)),AI(IN(B,A(orbit,PAIR(L(d),L(f)),L(R(Y)))),EQ(A(at,L(labels),B),L(A(at,labels,R(Y)))))));
}
static Symbol structure_diagram_label_rows(DefinitionState *s){
  Operations o=operations(s);Symbol check=four_color_structure_require(s,SC_CHECK),mapOp=four_color_structure_require(s,SC_MAP),read=four_color_structure_require(s,SC_AT),
    darts=require_map_darts(s),edge=require_map_edge(s),face=require_map_face(s),at=require_graph_apply(s),len=require_list_length(s);
  Symbol fields[SC_FIELDS],d=X,left=definition_symbol(s,"bool.P0"),right=definition_symbol(s,"bool.P1");
  for(unsigned i=0;i<SC_FIELDS;++i){fields[i]=definition_unary(s,left,d);d=definition_unary(s,right,d);}
  const DefinitionExpr *m=U(mapOp,R(X)),*D=U(darts,m),*labels=R(fields[SC_LABEL]),*x=A(read,L(labels),B);
  const DefinitionExpr *f=A(at,L(U(face,m)),B),*e=A(at,L(U(edge,m)),B),*e0=A(read,L(R(fields[SC_EDGE])),B);
  const DefinitionExpr *values=AND(IN(x,L(U(len,R(fields[SC_REPS])))),AND(EQ(A(read,L(labels),f),x),EQ(e,e0)));
  return E(IMP(U(check,R(X)),AND(EQ(D,U(len,R(fields[SC_EDGE]))),AI(IN(B,L(D)),values))));
}
static Symbol structure_diagram_face_representatives(DefinitionState *s){
  Operations o=operations(s);
  Symbol check=four_color_structure_require(s,SC_CHECK),mapOp=four_color_structure_require(s,SC_MAP),
    read=four_color_structure_require(s,SC_AT),darts=require_map_darts(s),orbit=require_map_face_orbit(s);
  Symbol left=definition_symbol(s,"bool.P0"),right=definition_symbol(s,"bool.P1"),fields[SC_FIELDS],rest=X;
  for(unsigned i=0;i<SC_FIELDS;++i){
    fields[i]=definition_unary(s,left,rest);rest=definition_unary(s,right,rest);
  }
  const DefinitionExpr *m=U(mapOp,R(X)),*x=A(read,L(R(fields[SC_LABEL])),B);
  const DefinitionExpr *rep=A(read,L(R(fields[SC_REPS])),x);
  return E(IMP(U(check,R(X)),AI(IN(B,L(U(darts,m))),IN(rep,A(orbit,L(m),B)))));
}
static Symbol adjacency_cardinality(DefinitionState*s){
 Operations o=operations(s);Symbol count=four_color_structure_require(s,SC_ADJ_COUNT),row=four_color_structure_require(s,SC_ADJ_ROW),card=require_cardinality(s),sel=require_select(s),nat=require_natural(s);
 return E(IMP(U(nat,R(X)),EQ(A(count,R(X),R(Y)),U(card,A(sel,R(X),A(row,B,L(R(Y))))))));
}
static Symbol indexed_structure_soundness(DefinitionState*s){
 Operations o=operations(s);Symbol check=four_color_orbit_structure_require(s,OC_CHECK),out=four_color_structure_require(s,SC_CONCLUSION);
 return E(IMP(U(check,R(X)),U(out,P0(P0(R(X))))));
}
static Symbol dense_structure_soundness(DefinitionState*s){
 Operations o=operations(s);Symbol check=four_color_structure_require(s,SC_CHECK),out=four_color_structure_require(s,SC_CONCLUSION);
 return E(IMP(U(check,R(X)),U(out,R(X))));
}
static Symbol face_band_complement(DefinitionState*s){
 Operations o=operations(s);Symbol orbit=require_map_face_orbit(s),band=require_map_face_band(s),image=require_function_image(s),normal=require_to_list(s),dis=definition_symbol(s,"set.Disjoint");
 return E(EQ(NOT(IN(R(Y),A(band,V0,V1))),A(dis,A(orbit,V0,R(Y)),U(image,U(normal,V1)))));
}
static Symbol structure_radius(DefinitionState*s,bool indexed){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),map=four_color_structure_require(s,SC_MAP),radius=require_map_radius_two(s),kernel=require_map_ring_kernel(s);const DefinitionExpr*data=indexed?P0(P0(R(X))):R(X),*m=U(map,data),*ring=P0(P1(P1(P1(data))));
 return E(IMP(U(check,R(X)),A(radius,m,A(kernel,m,ring))));
}
static Symbol dense_radius(DefinitionState*s){return structure_radius(s,false);}
static Symbol indexed_radius(DefinitionState*s){return structure_radius(s,true);}
static Symbol structure_embeddable(DefinitionState*s,bool indexed){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),map=four_color_structure_require(s,SC_MAP),emb=require_map_embeddable(s);const DefinitionExpr*data=indexed?P0(P0(R(X))):R(X);
 return E(IMP(U(check,R(X)),A(emb,U(map,data),P0(P1(P1(P1(data)))))));
}
static Symbol dense_embeddable(DefinitionState*s){return structure_embeddable(s,false);}
static Symbol indexed_embeddable(DefinitionState*s){return structure_embeddable(s,true);}
static Symbol structure_endpoints(DefinitionState*s,bool indexed){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),map=four_color_structure_require(s,SC_MAP),ends=require_map_contract_darts(s),normal=require_to_list(s);const DefinitionExpr*data=indexed?P0(P0(R(X))):R(X),*c=P0(P1(P1(P1(P1(data))))),*e=P0(P1(P1(P1(P1(P1(data))))));
 return E(IMP(U(check,R(X)),EQ(A(ends,U(map,data),c),U(normal,e))));
}
static Symbol dense_endpoints(DefinitionState*s){return structure_endpoints(s,false);}
static Symbol indexed_endpoints(DefinitionState*s){return structure_endpoints(s,true);}
static Symbol structure_endpoint_sparse(DefinitionState*s,bool indexed){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),map=four_color_structure_require(s,SC_MAP),sparse=require_map_sparse(s);const DefinitionExpr*data=indexed?P0(P0(R(X))):R(X),*c=P0(P1(P1(P1(P1(data))))),*e=P0(P1(P1(P1(P1(P1(data))))));
 (void)c;return E(IMP(U(check,R(X)),A(sparse,U(map,data),e)));
}
static Symbol dense_endpoint_sparse(DefinitionState*s){return structure_endpoint_sparse(s,false);}
static Symbol indexed_endpoint_sparse(DefinitionState*s){return structure_endpoint_sparse(s,true);}
static Symbol structure_contract(DefinitionState*s,bool indexed,bool triad){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),map=four_color_structure_require(s,SC_MAP),op=triad?require_map_contract_triad_exists(s):require_map_valid_contract(s);const DefinitionExpr*data=indexed?P0(P0(R(X))):R(X),*ring=P0(P1(P1(P1(data)))),*c=P0(P1(P1(P1(P1(data)))));
 const DefinitionExpr*result=A(op,PAIR(U(map,data),ring),c);
 if(triad){Symbol len=require_list_length(s),four=require_four_colors(s);return E(IMP(U(check,R(X)),IMP(EQ(U(len,c),R(four)),result)));}
 return E(IMP(U(check,R(X)),result));
}
static Symbol dense_triad(DefinitionState*s){return structure_contract(s,false,true);}
static Symbol indexed_triad(DefinitionState*s){return structure_contract(s,true,true);}
static Symbol dense_contract(DefinitionState*s){return structure_contract(s,false,false);}
static Symbol indexed_contract(DefinitionState*s){return structure_contract(s,true,false);}
static Symbol structure_map_valid(DefinitionState*s,bool indexed){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),map=four_color_structure_require(s,SC_MAP),valid=require_is_finite_map(s);
 return E(IMP(U(check,R(X)),U(valid,U(map,indexed?P0(P0(R(X))):R(X)))));
}
static Symbol dense_map_valid(DefinitionState*s){return structure_map_valid(s,false);}
static Symbol indexed_map_valid(DefinitionState*s){return structure_map_valid(s,true);}
static Symbol structure_patch_geometry(DefinitionState*s,bool indexed){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),map=four_color_structure_require(s,SC_MAP),geometry=require_map_patch_geometry(s);
 const DefinitionExpr*data=indexed?P0(P0(R(X))):R(X);
 return E(IMP(U(check,R(X)),A(geometry,U(map,data),P0(P1(P1(P1(data)))))));
}
static Symbol dense_patch_geometry(DefinitionState*s){return structure_patch_geometry(s,false);}
static Symbol indexed_patch_geometry(DefinitionState*s){return structure_patch_geometry(s,true);}
static Symbol structure_simple_ring(DefinitionState*s,bool indexed){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),map=four_color_structure_require(s,SC_MAP),simple=require_map_simple_ring(s);
 const DefinitionExpr*data=indexed?P0(P0(R(X))):R(X);
 return E(IMP(U(check,R(X)),A(simple,U(map,data),P0(P1(P1(P1(data)))))));
}
static Symbol dense_simple_ring(DefinitionState*s){return structure_simple_ring(s,false);}
static Symbol indexed_simple_ring(DefinitionState*s){return structure_simple_ring(s,true);}
static Symbol structure_arities(DefinitionState*s,bool indexed){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),map=four_color_structure_require(s,SC_MAP),quasi=require_map_quasicubic(s),arities=require_map_ring_arities(s);
 const DefinitionExpr*data=indexed?P0(P0(R(X))):R(X),*m=U(map,data),*ring=P0(P1(P1(P1(data))));
 return E(IMP(U(check,R(X)),AND(A(quasi,m,ring),A(arities,m,ring))));
}
static Symbol dense_arities(DefinitionState*s){return structure_arities(s,false);}
static Symbol indexed_arities(DefinitionState*s){return structure_arities(s,true);}
static Symbol structure_bridgeless(DefinitionState*s,bool indexed){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),map=four_color_structure_require(s,SC_MAP),bridge=require_map_bridgeless(s);
 return E(IMP(U(check,R(X)),U(bridge,U(map,indexed?P0(P0(R(X))):R(X)))));
}
static Symbol dense_bridgeless(DefinitionState*s){return structure_bridgeless(s,false);}
static Symbol indexed_bridgeless(DefinitionState*s){return structure_bridgeless(s,true);}
static Symbol structure_plain_connected(DefinitionState*s,bool indexed){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),map=four_color_structure_require(s,SC_MAP),plain=require_map_plain(s),connected=require_map_connected(s);const DefinitionExpr*m=U(map,indexed?P0(P0(R(X))):R(X));
 return E(IMP(U(check,R(X)),AND(U(plain,m),U(connected,m))));
}
static Symbol dense_plain_connected(DefinitionState*s){return structure_plain_connected(s,false);}
static Symbol indexed_plain_connected(DefinitionState*s){return structure_plain_connected(s,true);}
static Symbol structure_map_planar(DefinitionState*s,bool indexed){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),map=four_color_structure_require(s,SC_MAP),valid=require_is_finite_map(s),planar=require_map_planar(s);const DefinitionExpr*m=U(map,indexed?P0(P0(R(X))):R(X));
 return E(IMP(U(check,R(X)),AND(U(valid,m),U(planar,m))));
}
static Symbol dense_map_planar(DefinitionState*s){return structure_map_planar(s,false);}
static Symbol indexed_map_planar(DefinitionState*s){return structure_map_planar(s,true);}
static Symbol structure_orbit_count(DefinitionState*s,bool indexed,unsigned kind){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),map=four_color_structure_require(s,SC_MAP),count=four_color_structure_require(s,kind==2?SC_NODE_HEAD_COUNT:kind==1?SC_FACE_HEAD_COUNT:SC_EDGE_HEAD_COUNT),len=require_list_length(s),family=require_orbit_family(s),card=require_cardinality(s);
 const DefinitionExpr*data=indexed?P0(P0(R(X))):R(X);Symbol m=E(U(map,data));
 return E(IMP(U(check,R(X)),EQ(A(count,U(len,P0(data)),data),U(card,A(family,P0(R(m)),kind==2?P0(P1(P1(R(m)))):kind==1?P1(P1(P1(R(m)))):P0(P1(R(m))))))));
}
static Symbol dense_node_count(DefinitionState*s){return structure_orbit_count(s,false,2);}
static Symbol dense_face_count(DefinitionState*s){return structure_orbit_count(s,false,1);}
static Symbol indexed_node_count(DefinitionState*s){return structure_orbit_count(s,true,2);}
static Symbol indexed_face_count(DefinitionState*s){return structure_orbit_count(s,true,1);}
static Symbol dense_edge_count(DefinitionState*s){return structure_orbit_count(s,false,0);}
static Symbol indexed_edge_count(DefinitionState*s){return structure_orbit_count(s,true,0);}
static Symbol structure_connected(DefinitionState*s,bool indexed){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),map=four_color_structure_require(s,SC_MAP),component=require_map_component(s),darts=require_map_darts(s);
 const DefinitionExpr*m=U(map,indexed?P0(P0(R(X))):R(X));
 return E(IMP(U(check,R(X)),EQ(A(component,m,ZERO),U(darts,m))));
}
static Symbol dense_connected(DefinitionState*s){return structure_connected(s,false);}
static Symbol indexed_connected(DefinitionState*s){return structure_connected(s,true);}
static Symbol structure_count_cardinality(DefinitionState*s,unsigned count,unsigned row){
 Operations o=operations(s);Symbol op=four_color_structure_require(s,count),test=four_color_structure_require(s,row),nat=require_natural(s),card=require_cardinality(s),sel=require_select(s);
 return E(IMP(U(nat,R(X)),EQ(A(op,R(X),R(Y)),U(card,A(sel,R(X),A(test,B,L(R(Y))))))));
}
static Symbol intersection_disjoint(DefinitionState*s){
 Operations o=operations(s);Symbol inter=four_color_structure_require(s,SC_INTER),len=require_list_length(s),image=require_function_image(s),normal=require_to_list(s),dis=definition_symbol(s,"set.Disjoint");
 return E(EQ(EQ(A(inter,U(len,R(X)),PAIR(R(X),R(Y))),ZERO),A(dis,U(image,U(normal,R(X))),U(image,U(normal,R(Y))))));
}
static Symbol intersection_cardinality(DefinitionState*s){
 Operations o=operations(s);Symbol count=four_color_structure_require(s,SC_INTER),at=four_color_structure_require(s,SC_AT),image=require_function_image(s),normal=require_to_list(s),card=require_cardinality(s),select=require_select(s),nat=require_natural(s);
 return E(IMP(U(nat,R(X)),EQ(A(count,R(X),R(Y)),U(card,A(select,R(X),IN(A(at,L(P0(R(Y))),B),U(image,U(normal,L(P1(R(Y)))))))))));
}
static Symbol occurrence_membership(DefinitionState*s){
 Operations o=operations(s);Symbol count=four_color_structure_require(s,SC_COUNT),len=require_list_length(s),image=require_function_image(s),normal=require_to_list(s);
 return E(EQ(NOT(EQ(A(count,U(len,R(X)),PAIR(R(X),R(Y))),ZERO)),IN(R(Y),U(image,U(normal,R(X))))));
}
static Symbol occurrence_cardinality(DefinitionState*s){return structure_count_cardinality(s,SC_COUNT,SC_COUNT_ROW);}
static Symbol incidence_cardinality(DefinitionState*s){return structure_count_cardinality(s,SC_INCIDENCE_COUNT,SC_INCIDENCE_ROW);}
static Symbol node_head_cardinality(DefinitionState*s){return structure_count_cardinality(s,SC_NODE_HEAD_COUNT,SC_NODE_HEAD_ROW);}
static Symbol face_head_cardinality(DefinitionState*s){return structure_count_cardinality(s,SC_FACE_HEAD_COUNT,SC_FACE_HEAD_ROW);}
static Symbol edge_head_cardinality(DefinitionState*s){return structure_count_cardinality(s,SC_EDGE_HEAD_COUNT,SC_EDGE_HEAD_ROW);}
static Symbol cycle_index_orbit(DefinitionState*s){
 Operations o=operations(s);Symbol cycle=four_color_structure_require(s,SC_CYCLE),at=four_color_structure_require(s,SC_AT),len=require_list_length(s),normal=require_to_list(s),cl=require_closed_under(s),orb=require_finite_orbit(s);
 const DefinitionExpr*d=U(len,V1),*p=U(normal,V1);
 return E(IMP(AND(A(cycle,V0,V1),AND(A(cl,d,p),IN(R(Y),U(len,V0)))),IN(A(at,V0,R(Y)),A(orb,PAIR(d,p),A(at,V0,ZERO)))));
}
static Symbol cycle_member_orbit(DefinitionState*s){
 Operations o=operations(s);Symbol cycle=four_color_structure_require(s,SC_CYCLE),at=four_color_structure_require(s,SC_AT),count=four_color_structure_require(s,SC_COUNT),len=require_list_length(s),normal=require_to_list(s),cl=require_closed_under(s),orb=require_finite_orbit(s);
 const DefinitionExpr*d=U(len,V1),*p=U(normal,V1),*has=NOT(EQ(A(count,U(len,V0),PAIR(V0,R(Y))),ZERO));
 return E(IMP(AND(A(cycle,V0,V1),AND(A(cl,d,p),has)),IN(R(Y),A(orb,PAIR(d,p),A(at,V0,ZERO)))));
}
static Symbol cycle_orbit_image(DefinitionState*s){
 Operations o=operations(s);Symbol cycle=four_color_structure_require(s,SC_CYCLE),at=four_color_structure_require(s,SC_AT),len=require_list_length(s),normal=require_to_list(s),image=require_function_image(s),cl=require_closed_under(s),orb=require_finite_orbit(s);
 const DefinitionExpr*d=U(len,V1),*p=U(normal,V1);return E(IMP(AND(A(cycle,V0,V1),A(cl,d,p)),EQ(U(image,U(normal,V0)),A(orb,PAIR(d,p),A(at,V0,ZERO)))));
}
static Symbol indexed_cycle_property(DefinitionState*s,unsigned kind){
 Operations o=operations(s);Symbol check=four_color_orbit_structure_require(s,OC_TABLE_CHECK),at=four_color_structure_require(s,SC_AT),len=require_list_length(s),normal=require_to_list(s),perm=require_permutation_on(s),orb=require_finite_orbit(s);
 const DefinitionExpr*d=U(len,V0),*p=U(normal,V0),*head=A(at,A(at,P0(V1),R(Y)),ZERO);
 const DefinitionExpr*member=IN(head,A(orb,PAIR(d,p),R(Y)));
 const DefinitionExpr*result=kind==0?member:kind==1?AND(member,EQ(A(at,P1(V1),head),ZERO)):kind==3?AI(IN(B,L(U(len,A(at,P0(V1),R(Y))))),AND(IN(A(at,L(A(at,P0(V1),R(Y))),B),A(orb,PAIR(L(d),L(p)),L(R(Y)))),EQ(A(at,L(P1(V1)),A(at,L(A(at,P0(V1),R(Y))),B)),B))):AI(IN(B,A(orb,PAIR(L(d),L(p)),L(R(Y)))),EQ(A(at,L(P0(V1)),B),L(A(at,P0(V1),R(Y)))));
 return E(IMP(AND(U(check,R(X)),AND(A(perm,d,p),IN(R(Y),d))),result));
}
static Symbol indexed_head_orbit(DefinitionState*s){return indexed_cycle_property(s,0);}
static Symbol indexed_head_position(DefinitionState*s){return indexed_cycle_property(s,1);}
static Symbol indexed_cycle_invariant(DefinitionState*s){return indexed_cycle_property(s,2);}
static Symbol indexed_cycle_enumeration(DefinitionState*s){return indexed_cycle_property(s,3);}
static Symbol cycle_bijection(DefinitionState*s,bool indexed){
 Operations o=operations(s);Symbol check=four_color_orbit_structure_require(s,OC_TABLE_CHECK),cycle=four_color_structure_require(s,SC_CYCLE),at=four_color_structure_require(s,SC_AT),len=require_list_length(s),normal=require_to_list(s),image=require_function_image(s),cl=require_closed_under(s),perm=require_permutation_on(s),orb=require_finite_orbit(s),inj=require_injective_function(s),card=require_cardinality(s);
 const DefinitionExpr*c=indexed?A(at,P0(V1),R(Y)):V0,*table=indexed?V0:V1,*d=U(len,table),*p=U(normal,table),*root=indexed?R(Y):A(at,c,ZERO),*orbit=A(orb,PAIR(d,p),root);
 const DefinitionExpr*guard=indexed?AND(U(check,R(X)),AND(A(perm,d,p),IN(R(Y),d))):AND(A(cycle,c,table),A(cl,d,p));
 return E(IMP(guard,AND(U(inj,U(normal,c)),AND(EQ(U(image,U(normal,c)),orbit),EQ(U(card,orbit),U(len,c))))));
}
static Symbol dense_cycle_bijection(DefinitionState*s){return cycle_bijection(s,false);}
static Symbol indexed_cycle_bijection(DefinitionState*s){return cycle_bijection(s,true);}
static Symbol indexed_cycle_valid(DefinitionState *s){
 Operations o=operations(s);Symbol check=four_color_orbit_structure_require(s,OC_TABLE_CHECK),
  cycle=four_color_structure_require(s,SC_CYCLE),at=four_color_structure_require(s,SC_AT),
  len=require_list_length(s),norm=require_to_list(s),perm=require_permutation_on(s);
 const DefinitionExpr *n=U(len,V0),*c=A(at,P0(V1),R(Y));
 return E(IMP(AND(U(check,R(X)),AND(A(perm,n,U(norm,V0)),IN(R(Y),n))),A(cycle,c,V0)));
}
static Symbol indexed_cycle_membership(DefinitionState *s){
 Operations o=operations(s);Symbol check=four_color_orbit_structure_require(s,OC_TABLE_CHECK),
  count=four_color_structure_require(s,SC_COUNT),at=four_color_structure_require(s,SC_AT),
  len=require_list_length(s),norm=require_to_list(s),perm=require_permutation_on(s);
 const DefinitionExpr *i=P0(R(Y)),*j=P1(R(Y)),*n=U(len,V0),*c=A(at,P0(V1),i);
 const DefinitionExpr *test=NOT(EQ(A(count,U(len,c),PAIR(c,j)),ZERO));
 const DefinitionExpr *head=EQ(A(at,c,ZERO),A(at,A(at,P0(V1),j),ZERO));
 return E(IMP(AND(U(check,R(X)),AND(A(perm,n,U(norm,V0)),AND(IN(i,n),IN(j,n)))),EQ(test,head)));
}
static Symbol indexed_structure_dense(DefinitionState *s){
 Operations o=operations(s);Symbol checked=four_color_orbit_structure_require(s,OC_CHECK),
  dense=four_color_structure_require(s,SC_CHECK);
 return E(IMP(U(checked,R(X)),U(dense,P0(V0))));
}
static Symbol table_cycle_bijections(DefinitionState*s,bool indexed,unsigned kind){
 Operations o=operations(s);Symbol check=indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),at=four_color_structure_require(s,SC_AT),len=require_list_length(s),normal=require_to_list(s),image=require_function_image(s),orb=require_finite_orbit(s),inj=require_injective_function(s),card=require_cardinality(s);
 const DefinitionExpr*data=indexed?P0(P0(R(X))):R(X);Symbol tail=E(data);for(unsigned i=0;i<(kind==2?SC_NODE_ORBITS:SC_FACE_ORBITS);++i)tail=E(P1(R(tail)));
 const DefinitionExpr*cycles=P0(R(tail)),*table=kind==2?P0(P1(data)):P0(P1(P1(data))),*d=U(len,P0(data)),*c=A(at,L(cycles),B),*orbit=A(orb,PAIR(L(d),U(normal,L(table))),B);
 return E(IMP(U(check,R(X)),AI(IN(B,L(d)),AND(U(inj,U(normal,c)),AND(EQ(U(image,U(normal,c)),orbit),EQ(U(card,orbit),U(len,c)))))));
}
static Symbol dense_node_cycles(DefinitionState*s){return table_cycle_bijections(s,false,2);}
static Symbol dense_face_cycles(DefinitionState*s){return table_cycle_bijections(s,false,1);}
static Symbol indexed_node_cycles(DefinitionState*s){return table_cycle_bijections(s,true,2);}
static Symbol indexed_face_cycles(DefinitionState*s){return table_cycle_bijections(s,true,1);}
/* Y=(root,(parent,rank)); the parent is one forward map step. */
static Symbol component_ranked_cover(DefinitionState*s){
 Operations o=operations(s);Symbol darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),at=require_graph_apply(s),comp=require_map_component(s);
 const DefinitionExpr*d=U(darts,R(X)),*root=P0(R(Y)),*parent=P0(P1(R(Y))),*rank=P1(P1(R(Y))),*p=A(at,L(parent),B);
 const DefinitionExpr*adj=OR(EQ(p,A(at,L(U(edge,R(X))),B)),OR(EQ(p,A(at,L(U(node,R(X))),B)),EQ(p,A(at,L(U(face,R(X))),B))));
 const DefinitionExpr*row=OR(EQ(B,L(root)),AND(IN(A(at,L(rank),p),A(at,L(rank),B)),adj));
 return E(IMP(AND(IN(root,d),AI(IN(B,L(d)),row)),EQ(A(comp,R(X),root),d)));
}
/* A finite function system with n(f(e(x)))=x is already a finite map.
 * This is the semantic table interface, before orbit or geometry arguments. */
static Symbol map_from_functions(DefinitionState*s){
 Operations o=operations(s);Symbol fin=require_finite(s),fn=require_function(s),dom=require_function_domain(s),cl=require_closed_under(s),at=require_graph_apply(s),valid=require_is_finite_map(s);
 const DefinitionExpr*d=V0,*e=P0(V1),*n=P0(P1(V1)),*f=P1(P1(V1));
 const DefinitionExpr*ep=AND(U(fn,e),AND(EQ(U(dom,e),d),A(cl,d,e))),
  *np=AND(U(fn,n),AND(EQ(U(dom,n),d),A(cl,d,n))),
  *fp=AND(U(fn,f),AND(EQ(U(dom,f),d),A(cl,d,f))),
  *law=AI(IN(B,L(d)),EQ(A(at,L(n),A(at,L(f),A(at,L(e),B))),B));
 return E(IMP(AND(U(fin,d),AND(ep,AND(fp,AND(np,law)))),U(valid,R(X))));
}
static Symbol map_from_edge_node(DefinitionState *s){
  Operations o=operations(s);Symbol ctor=require_map_from_edge_node(s),fin=require_finite(s),valid=require_is_finite_map(s),
    perm=require_permutation_on(s),darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),
    face=require_map_face(s),at=require_graph_apply(s),inv=require_inverse(s);
  const DefinitionExpr *d=V0,*e=P0(V1),*n=P1(V1),*m=U(ctor,R(X));
  const DefinitionExpr *value=A(at,L(U(inv,n)),A(at,L(U(inv,e)),B));
  const DefinitionExpr *rows=AI(IN(B,L(d)),EQ(A(at,L(U(face,m)),B),value));
  const DefinitionExpr *guard=AND(U(fin,d),AND(A(perm,d,e),A(perm,d,n)));
  return E(IMP(guard,AND(U(valid,m),AND(EQ(U(darts,m),d),AND(EQ(U(edge,m),e),AND(EQ(U(node,m),n),rows))))));
}
static Symbol replacement_map_fields(DefinitionState *s,FourColorReplacementMap which){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),
    edge=require_map_edge(s),node=require_map_node(s);
  Symbol m=four_color_replacement_map(s,which),fields=four_color_replacement_fields(s,which);
  const DefinitionExpr *M=R(m),*data=R(fields);
  return E(AND(U(valid,M),AND(EQ(U(darts,M),P0(data)),
    AND(EQ(U(edge,M),P0(P1(data))),EQ(U(node,M),P1(P1(data)))))));
}
static Symbol replacement_edge_fields(DefinitionState *s){return replacement_map_fields(s,REPLACEMENT_EDGE);}
static Symbol replacement_triangle_fields(DefinitionState *s){return replacement_map_fields(s,REPLACEMENT_TRIANGLE);}
static Symbol replacement_four_fields(DefinitionState *s){return replacement_map_fields(s,REPLACEMENT_FOUR);}
static Symbol replacement_five_fields(DefinitionState *s){return replacement_map_fields(s,REPLACEMENT_FIVE);}
static Symbol replacement_wheel_fields(DefinitionState *s){return replacement_map_fields(s,REPLACEMENT_WHEEL);}
static Symbol replacement_map_face_table(DefinitionState *s,FourColorReplacementMap which){
  Operations o=operations(s);Symbol face=require_map_face(s),darts=require_map_darts(s),
    card=require_nat_cardinality(s),m=four_color_replacement_map(s,which);
  Symbol table=four_color_replacement_face_table(s,which);
  Symbol size=four_color_replacement_ordinal(s,four_color_replacement_data(which)->size);
  return E(AND(EQ(U(face,R(m)),R(table)),EQ(U(card,U(darts,R(m))),R(size))));
}
static Symbol replacement_edge_face_table(DefinitionState *s){return replacement_map_face_table(s,REPLACEMENT_EDGE);}
static Symbol replacement_triangle_face_table(DefinitionState *s){return replacement_map_face_table(s,REPLACEMENT_TRIANGLE);}
static Symbol replacement_four_face_table(DefinitionState *s){return replacement_map_face_table(s,REPLACEMENT_FOUR);}
static Symbol replacement_five_face_table(DefinitionState *s){return replacement_map_face_table(s,REPLACEMENT_FIVE);}
static Symbol replacement_wheel_face_table(DefinitionState *s){return replacement_map_face_table(s,REPLACEMENT_WHEEL);}
static Symbol replacement_map_component(DefinitionState *s,FourColorReplacementMap which){
  Operations o=operations(s);
  Symbol plain=require_map_plain(s),components=require_map_components(s),darts=require_map_darts(s),
    connected=require_map_connected(s),m=four_color_replacement_map(s,which),
    singleton=definition_symbol(s,"set.Singleton");
  return E(AND(U(plain,R(m)),AND(U(connected,R(m)),EQ(U(components,R(m)),U(singleton,U(darts,R(m)))))));
}
static Symbol replacement_edge_component(DefinitionState *s){return replacement_map_component(s,REPLACEMENT_EDGE);}
static Symbol replacement_triangle_component(DefinitionState *s){return replacement_map_component(s,REPLACEMENT_TRIANGLE);}
static Symbol replacement_four_component(DefinitionState *s){return replacement_map_component(s,REPLACEMENT_FOUR);}
static Symbol replacement_five_component(DefinitionState *s){return replacement_map_component(s,REPLACEMENT_FIVE);}
static Symbol replacement_wheel_component(DefinitionState *s){return replacement_map_component(s,REPLACEMENT_WHEEL);}
static Symbol replacement_map_orbit_counts(DefinitionState *s,FourColorReplacementMap which){
  Operations o=operations(s);Symbol m=four_color_replacement_map(s,which),d=require_map_darts(s),
    e=require_map_edge(s),n=require_map_node(s),f=require_map_face(s),family=require_orbit_family(s),
    card=require_nat_cardinality(s),bridgeless=require_map_bridgeless(s);
  static const unsigned char counts[][3]={{1,1,2},{3,2,3},{2,1,3},{4,2,4},{10,6,6}};
  const DefinitionExpr *M=R(m),*D=U(d,M);
  const DefinitionExpr *es=EQ(U(card,A(family,D,U(e,M))),R(four_color_replacement_ordinal(s,counts[which][0])));
  const DefinitionExpr *ns=EQ(U(card,A(family,D,U(n,M))),R(four_color_replacement_ordinal(s,counts[which][1])));
  const DefinitionExpr *fs=EQ(U(card,A(family,D,U(f,M))),R(four_color_replacement_ordinal(s,counts[which][2])));
  return E(AND(es,AND(ns,AND(fs,U(bridgeless,M)))));
}
static Symbol replacement_edge_orbit_counts(DefinitionState *s){return replacement_map_orbit_counts(s,REPLACEMENT_EDGE);}
static Symbol replacement_triangle_orbit_counts(DefinitionState *s){return replacement_map_orbit_counts(s,REPLACEMENT_TRIANGLE);}
static Symbol replacement_four_orbit_counts(DefinitionState *s){return replacement_map_orbit_counts(s,REPLACEMENT_FOUR);}
static Symbol replacement_five_orbit_counts(DefinitionState *s){return replacement_map_orbit_counts(s,REPLACEMENT_FIVE);}
static Symbol replacement_wheel_orbit_counts(DefinitionState *s){return replacement_map_orbit_counts(s,REPLACEMENT_WHEEL);}
static Symbol replacement_map_geometry(DefinitionState *s,FourColorReplacementMap which){
  Operations o=operations(s);Symbol m=four_color_replacement_map(s,which),q=require_map_quasicubic(s);
  Symbol result=E(ONE);
  for(unsigned n=5;n>=2;--n){
    unsigned count=four_color_replacement_basis_count(n);
    for(unsigned i=count;i>0;--i){
      const FourColorReplacementRim *rim=four_color_replacement_rim(n,i-1);
      if(rim->map!=which)continue;
      Symbol word=four_color_replacement_boundary(s,rim);
      result=E(AND(A(q,R(m),R(word)),R(result)));
    }
  }
  return E(AND(U(require_map_planar(s),R(m)),R(result)));
}
static Symbol replacement_edge_geometry(DefinitionState *s){return replacement_map_geometry(s,REPLACEMENT_EDGE);}
static Symbol replacement_triangle_geometry(DefinitionState *s){return replacement_map_geometry(s,REPLACEMENT_TRIANGLE);}
static Symbol replacement_four_geometry(DefinitionState *s){return replacement_map_geometry(s,REPLACEMENT_FOUR);}
static Symbol replacement_five_geometry(DefinitionState *s){return replacement_map_geometry(s,REPLACEMENT_FIVE);}
static Symbol replacement_wheel_geometry(DefinitionState *s){return replacement_map_geometry(s,REPLACEMENT_WHEEL);}
static Symbol replacement_repeat_trace(DefinitionState *s,FourColorReplacementMap which,unsigned n){
  Operations o=operations(s);
  Symbol map=four_color_replacement_map(s,which),color=require_map_coloring(s),at=require_graph_apply(s),
    boundary=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),trace=require_color_trace(s);
  Symbol result=E(ONE);
  unsigned basis=four_color_replacement_basis_count(n);
  for(unsigned i=basis;i>0;--i){
    const FourColorReplacementRim *rim=four_color_replacement_rim(n,i-1);
    if(rim->map!=which)continue;
    Symbol w=four_color_replacement_boundary(s,rim);
    const DefinitionExpr *t=U(trace,A(boundary,R(w),R(X)));
    Symbol position[5];
    for(unsigned j=0;j<n;++j)position[j]=four_color_replacement_ordinal(s,(j+n-rim->start)%n);
    if(n==4)result=E(AND(AND(EQ(A(at,t,R(position[0])),A(at,t,R(position[1]))),
      EQ(A(at,t,R(position[2])),A(at,t,R(position[3])))),R(result)));
    else result=E(AND(EQ(A(at,t,R(position[3])),A(at,t,R(position[4]))),R(result)));
  }
  return E(IMP(A(color,R(map),R(X)),R(result)));
}
static Symbol replacement_four_trace(DefinitionState *s){return replacement_repeat_trace(s,REPLACEMENT_FOUR,4);}
static Symbol replacement_five_trace(DefinitionState *s){return replacement_repeat_trace(s,REPLACEMENT_FIVE,5);}
static Symbol replacement_wheel_trace(DefinitionState *s){
  Operations o=operations(s);
  Symbol map=four_color_replacement_map(s,REPLACEMENT_WHEEL),color=require_map_coloring(s),at=require_graph_apply(s),
    boundary=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),trace=require_color_trace(s);
  Symbol rim=four_color_replacement_boundary(s,four_color_replacement_rim(5,5)),result=E(ZERO);
  const DefinitionExpr *t=U(trace,A(boundary,R(rim),R(X)));
  for(unsigned i=5;i>0;--i){
    Symbol a=four_color_replacement_ordinal(s,i-1),b=four_color_replacement_ordinal(s,i%5),
      c=four_color_replacement_ordinal(s,(i+1)%5);
    result=E(OR(AND(EQ(A(at,t,R(a)),A(at,t,R(b))),EQ(A(at,t,R(b)),A(at,t,R(c)))),R(result)));
  }
  return E(IMP(A(color,R(map),R(X)),R(result)));
}
static Symbol short_trace_shape(DefinitionState *s,unsigned n){
  Operations o=operations(s);Symbol space=require_trace_space(s),size=four_color_replacement_ordinal(s,n);
  unsigned char patterns[SHORT_TRACE_PATTERNS][SHORT_TRACE_PORTS];
  unsigned count=four_color_short_trace_patterns(n,patterns);
  Symbol result=E(ZERO);
  for(unsigned i=count;i>0;--i){
    Symbol pattern=four_color_short_trace_pattern(s,X,n,patterns[i-1]);
    result=E(OR(R(pattern),R(result)));
  }
  return E(IMP(IN(R(X),U(space,R(size))),R(result)));
}
static Symbol short_trace_two_shape(DefinitionState *s){return short_trace_shape(s,2);}
static Symbol short_trace_three_shape(DefinitionState *s){return short_trace_shape(s,3);}
static Symbol short_trace_four_shape(DefinitionState *s){return short_trace_shape(s,4);}
static Symbol short_trace_five_shape(DefinitionState *s){return short_trace_shape(s,5);}
static Symbol short_trace_family_compatibility(DefinitionState *s,unsigned n){
  Operations o=operations(s);
  Symbol k=require_kempe_closed(s),reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),
    size=four_color_replacement_ordinal(s,n);
  const DefinitionExpr *a=R(X),*b=R(Y),*x=P0(B),*y=P1(B);
  const DefinitionExpr *input=AND(A(k,R(size),a),AND(A(k,R(size),b),AND(NOT(EQ(a,ZERO)),NOT(EQ(b,ZERO)))));
  const DefinitionExpr *exists=EX(AND(IN(x,L(a)),AND(IN(y,L(b)),EQ(x,U(reverse,y)))));
  return E(IMP(input,exists));
}
static Symbol short_trace_two_compatibility(DefinitionState *s){return short_trace_family_compatibility(s,2);}
static Symbol short_trace_three_compatibility(DefinitionState *s){return short_trace_family_compatibility(s,3);}
static Symbol four_constant_switch(DefinitionState *s){
  Operations o=operations(s);Symbol closed=require_kempe_closed(s),N=four_color_replacement_ordinal(s,4);
  const unsigned char constant[]={1,1,1,1},first[]={3,3,1,1},second[]={3,1,1,3};
  Symbol t=four_color_replacement_trace_literal(s,constant,4),a=four_color_replacement_trace_literal(s,first,4),
    b=four_color_replacement_trace_literal(s,second,4);
  return E(IMP(AND(A(closed,R(N),R(X)),IN(R(t),R(X))),OR(IN(R(a),R(X)),IN(R(b),R(X)))));
}
static Symbol replacement_trace_hits(DefinitionState *s,Symbol S,unsigned n){
  Operations o=operations(s);
  Symbol family=require_map_trace_family(s),reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),rotate=require_list_rotate_once(s);
  const DefinitionExpr *t=P0(B),*u=P1(B);
  Symbol result=E(ONE);
  for(unsigned i=four_color_replacement_basis_count(n);i>0;--i){
    const FourColorReplacementRim *basis=four_color_replacement_rim(n,i-1);
    Symbol M=four_color_replacement_map(s,basis->map),w=four_color_replacement_boundary(s,basis);
    const DefinitionExpr *T=A(family,R(M),R(w));
    const DefinitionExpr *hit=EX(AND(IN(t,L(R(S))),AND(IN(u,L(T)),EQ(u,U(rotate,U(reverse,t))))));
    result=E(AND(hit,R(result)));
  }
  return result;
}
static Symbol replacement_four_basis_palettes(DefinitionState *s){
  Operations o=operations(s);Symbol closed=require_kempe_closed(s),N=four_color_replacement_ordinal(s,4);
  const unsigned char constant[]={1,1,1,1},first[]={3,3,1,1},second[]={3,1,1,3},back[]={1,1,3,3};
  Symbol t=four_color_replacement_trace_literal(s,constant,4),a=four_color_replacement_trace_literal(s,first,4),
    b=four_color_replacement_trace_literal(s,second,4),r=four_color_replacement_trace_literal(s,back,4);
  const DefinitionExpr *in=AND(A(closed,R(N),R(X)),R(replacement_trace_hits(s,X,4)));
  return E(IMP(in,OR(IN(R(t),R(X)),AND(IN(R(a),R(X)),AND(IN(R(b),R(X)),IN(R(r),R(X)))))));
}
static Symbol replacement_checked_trace_compatibility(DefinitionState *s,unsigned n){
  Operations o=operations(s);
  Symbol closed=require_kempe_closed(s),N=four_color_replacement_ordinal(s,n),
    reverse=four_color_patch_require(s,PATCH_REVERSE_LIST);
  Symbol left=replacement_trace_hits(s,X,n),right=replacement_trace_hits(s,Y,n);
  const DefinitionExpr *guard=AND(A(closed,R(N),R(X)),AND(A(closed,R(N),R(Y)),AND(R(left),R(right))));
  const DefinitionExpr *x=P0(B),*y=P1(B);
  return E(IMP(guard,EX(AND(IN(x,L(R(X))),AND(IN(y,L(R(Y))),EQ(x,U(reverse,y)))))));
}
static Symbol replacement_four_trace_compatibility(DefinitionState *s){return replacement_checked_trace_compatibility(s,4);}
static Symbol replacement_five_trace_compatibility(DefinitionState *s){return replacement_checked_trace_compatibility(s,5);}

/* Each basis excludes one adjacent pair from the singleton positions.
 * The wheel instead requires a cyclic adjacent singleton pair. */
static Symbol replacement_five_support_clause(DefinitionState *s,Symbol family,unsigned excluded){
  Operations o=operations(s);
  Symbol result=E(ZERO);
  for(unsigned b=5;b>1;--b)
    for(unsigned a=b-1;a>0;--a){
      unsigned i=a-1,j=b-1,next=(excluded+1)%5;
      bool allowed=excluded==5?j==i+1||(i==0&&j==4):(i!=excluded&&i!=next&&j!=excluded&&j!=next);
      if(allowed)result=E(OR(R(four_color_five_support_edge(s,family,i,j)),R(result)));
    }
  return result;
}
static Symbol replacement_five_support_bases(DefinitionState *s,Symbol family){
  Operations o=operations(s);
  Symbol result=E(ONE);
  for(unsigned i=6;i>0;--i)
    result=E(AND(R(replacement_five_support_clause(s,family,i-1)),R(result)));
  return result;
}
static Symbol replacement_five_basis_support(DefinitionState *s){
  Operations o=operations(s);
  Symbol close=require_kempe_closed(s),N=four_color_replacement_ordinal(s,5);
  Symbol result=replacement_five_support_bases(s,X);
  return E(IMP(AND(A(close,R(N),R(X)),R(replacement_trace_hits(s,X,5))),R(result)));
}
static Symbol replacement_five_support_moves(DefinitionState *s,Symbol family){
  Operations o=operations(s);
  Symbol result=E(ONE);
  for(unsigned i=5;i>0;--i)
    for(unsigned j=5;j>0;--j){
      unsigned fixed=i-1,moving=j-1;
      if(fixed==moving)continue;
      unsigned a=four_color_five_support_neighbor(fixed,moving,true);
      unsigned b=four_color_five_support_neighbor(fixed,moving,false);
      Symbol from=four_color_five_support_edge(s,family,fixed,moving);
      Symbol left=four_color_five_support_edge(s,family,fixed,a),right=four_color_five_support_edge(s,family,fixed,b);
      result=E(AND(IMP(R(from),OR(R(left),R(right))),R(result)));
    }
  return result;
}
static Symbol replacement_five_support_switch(DefinitionState *s){
  Operations o=operations(s);Symbol close=require_kempe_closed(s),N=four_color_replacement_ordinal(s,5);
  return E(IMP(A(close,R(N),R(X)),R(replacement_five_support_moves(s,X))));
}
static Symbol replacement_five_support_overlap(DefinitionState *s){
  Operations o=operations(s);
  Symbol left=replacement_five_support_bases(s,X),right=replacement_five_support_bases(s,Y);
  Symbol leftMoves=replacement_five_support_moves(s,X),rightMoves=replacement_five_support_moves(s,Y);
  Symbol result=E(ZERO);
  for(unsigned i=5;i>0;--i)
    for(unsigned j=5;j>i;--j){
      Symbol a=four_color_five_support_edge(s,X,i-1,j-1),b=four_color_five_support_edge(s,Y,5-i,5-j);
      result=E(OR(AND(R(a),R(b)),R(result)));
    }
  return E(IMP(AND(R(left),AND(R(leftMoves),AND(R(right),R(rightMoves)))),R(result)));
}
static Symbol replacement_basis_hits(DefinitionState *s,unsigned n){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
    simple=require_map_simple_rlink_ring(s),disk=require_map_snip_disk(s),chord=require_map_chordless_edge_boundary(s),
    norm=require_to_list(s),length=require_list_length(s),nontrivial=require_map_nontrivial_ring(s),
    family=require_map_trace_family(s);
  Symbol N=four_color_replacement_ordinal(s,n),threshold=four_color_replacement_ordinal(s,n==5?1:0);
  const DefinitionExpr *m=V0,*r=V1,*D=A(disk,m,r),*rim=EQ(U(length,U(norm,r)),R(N));
  const DefinitionExpr *bounds=AND(A(nontrivial,R(X),R(threshold)),A(chord,D,r));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),AND(A(simple,m,r),AND(rim,bounds))));
  Symbol S=E(A(family,D,r)),result=replacement_trace_hits(s,S,n);
  return E(IMP(guard,R(result)));
}
static Symbol replacement_two_basis_hits(DefinitionState *s){return replacement_basis_hits(s,2);}
static Symbol replacement_three_basis_hits(DefinitionState *s){return replacement_basis_hits(s,3);}
static Symbol replacement_four_basis_hits(DefinitionState *s){return replacement_basis_hits(s,4);}
static Symbol replacement_five_basis_hits(DefinitionState *s){return replacement_basis_hits(s,5);}
static Symbol short_edge_boundary_chordless(DefinitionState *s,unsigned n){
  Operations o=operations(s);Symbol bridge=require_map_bridgeless(s),cycle=require_map_simple_edge_cycle(s),
    chordless=require_map_chordless_edge_boundary(s),list=require_to_list(s),length=require_list_length(s);
  Symbol N=four_color_replacement_ordinal(s,n);
  const DefinitionExpr *m=V0,*r=V1,*size=U(length,U(list,r));
  return E(IMP(AND(U(bridge,m),AND(A(cycle,m,r),EQ(size,R(N)))),A(chordless,m,r)));
}
static Symbol short_two_edge_boundary_chordless(DefinitionState *s){return short_edge_boundary_chordless(s,2);}
static Symbol short_three_edge_boundary_chordless(DefinitionState *s){return short_edge_boundary_chordless(s,3);}
static Symbol replacement_map_perimeters(DefinitionState *s,FourColorReplacementMap which){
  Operations o=operations(s);Symbol isList=require_is_list(s),len=require_list_length(s),
    perimeter=require_map_node_perimeter(s),m=four_color_replacement_map(s,which);
  Symbol result=E(ONE);
  for(unsigned n=5;n>=2;--n){
    Symbol length=four_color_replacement_ordinal(s,n);
    unsigned count=four_color_replacement_basis_count(n);
    for(unsigned i=count;i>0;--i){
      const FourColorReplacementRim *rim=four_color_replacement_rim(n,i-1);
      if(rim->map!=which)continue;
      Symbol word=four_color_replacement_boundary(s,rim);
      Symbol data=E(AND(U(isList,R(word)),AND(EQ(U(len,R(word)),R(length)),A(perimeter,R(m),R(word)))));
      result=E(AND(R(data),R(result)));
    }
  }
  return result;
}
static Symbol replacement_edge_perimeters(DefinitionState *s){return replacement_map_perimeters(s,REPLACEMENT_EDGE);}
static Symbol replacement_triangle_perimeters(DefinitionState *s){return replacement_map_perimeters(s,REPLACEMENT_TRIANGLE);}
static Symbol replacement_four_perimeters(DefinitionState *s){return replacement_map_perimeters(s,REPLACEMENT_FOUR);}
static Symbol replacement_five_perimeters(DefinitionState *s){return replacement_map_perimeters(s,REPLACEMENT_FIVE);}
static Symbol replacement_wheel_perimeters(DefinitionState *s){return replacement_map_perimeters(s,REPLACEMENT_WHEEL);}
static Symbol replacement_matching_four_ports(DefinitionState *s){
  Operations o=operations(s);Symbol match=require_noncrossing_matching(s),at=require_graph_apply(s);
  Symbol two=four_color_replacement_ordinal(s,2),three=four_color_replacement_ordinal(s,3),
    four=four_color_replacement_ordinal(s,4);
  const DefinitionExpr *m=R(X),*a=A(at,m,ZERO),*b=A(at,m,ONE),*c=A(at,m,R(two)),*d=A(at,m,R(three));
  const DefinitionExpr *adjacent=AND(EQ(a,ONE),AND(EQ(b,ZERO),AND(EQ(c,R(three)),EQ(d,R(two)))));
  const DefinitionExpr *nested=AND(EQ(a,R(three)),AND(EQ(b,R(two)),AND(EQ(c,ONE),EQ(d,ZERO))));
  return E(IMP(A(match,R(four),m),OR(adjacent,nested)));
}
/* Orbit laws use X=(carrier,permutation); the start is Y, or p0(Y)
 * when p1(Y) supplies a comparison point/closed set. */
static Symbol orbit_subset(DefinitionState*s){Operations o=operations(s);Symbol orb=require_finite_orbit(s);return E(SUBSET(A(orb,R(X),R(Y)),V0));}
static Symbol orbit_self(DefinitionState*s){Operations o=operations(s);Symbol orb=require_finite_orbit(s);return E(IMP(IN(R(Y),V0),IN(R(Y),A(orb,R(X),R(Y)))));}
static Symbol orbit_outside(DefinitionState*s){Operations o=operations(s);Symbol orb=require_finite_orbit(s);return E(IMP(NOT(IN(R(Y),V0)),EQ(A(orb,R(X),R(Y)),ZERO)));}
static Symbol orbit_least(DefinitionState*s){Operations o=operations(s);Symbol orb=require_finite_orbit(s),cl=require_closed_under(s);return E(IMP(AND(SUBSET(P1(R(Y)),V0),AND(IN(P0(R(Y)),P1(R(Y))),A(cl,P1(R(Y)),V1))),SUBSET(A(orb,R(X),P0(R(Y))),P1(R(Y)))));}
/* X=((D,f),(C,g)), Y is the start in C. */
static Symbol orbit_first_return(DefinitionState *s){
  Operations o=operations(s);Symbol orbit=require_finite_orbit(s),closed=require_closed_under(s),
    returns=require_finite_orbit_first_returns(s),meet=require_intersection(s);
  const DefinitionExpr *old=V0,*cut=V1,*d=P0(old),*f=P1(old),*c=P0(cut),*g=P1(cut),*x=R(Y);
  const DefinitionExpr *guard=AND(SUBSET(c,d),AND(A(closed,d,f),AND(A(closed,c,g),AND(A(returns,old,cut),IN(x,c)))));
  return E(IMP(guard,EQ(A(orbit,cut,x),A(meet,A(orbit,old,x),c))));
}
static Symbol orbit_projected_family_count(DefinitionState *s){
  Operations o=operations(s);Symbol orbit=require_finite_orbit(s),family=require_orbit_family(s),meet=require_intersection(s),
    image=definition_symbol(s,"set.Image"),finite=require_finite(s),perm=require_permutation_on(s),card=require_nat_cardinality(s);
  const DefinitionExpr *d=P0(V0),*f=P1(V0),*c=P0(V1),*g=P1(V1);
  const DefinitionExpr *old=A(orbit,L(PAIR(d,f)),B),*sub=A(orbit,L(PAIR(c,g)),B);
  const DefinitionExpr *rows=AI(IN(B,L(c)),EQ(sub,A(meet,old,L(c))));
  const DefinitionExpr *guard=AND(U(finite,d),AND(A(perm,d,f),AND(SUBSET(c,d),rows)));
  return E(IMP(guard,EQ(U(card,A(family,c,g)),U(card,A(image,c,old)))));
}
/* X=((D,f),(A,g)), Y=(h,x). A pointwise morphism maps an entire orbit onto its target orbit. */
static Symbol orbit_image_transport(DefinitionState *s){
  Operations o=operations(s);Symbol orbit=require_finite_orbit(s),closed=require_closed_under(s),
    at=require_graph_apply(s),image=definition_symbol(s,"set.Image");
  const DefinitionExpr *d=V0,*a=V1,*h=P0(R(Y)),*x=P1(R(Y)),*f=P1(d),*g=P1(a);
  const DefinitionExpr *v=A(at,L(h),B),*left=A(at,L(h),A(at,L(f),B)),*right=A(at,L(g),v);
  const DefinitionExpr *rows=AI(IN(B,L(P0(d))),AND(IN(v,L(P0(a))),EQ(left,right)));
  const DefinitionExpr *guard=AND(A(closed,P0(d),f),AND(A(closed,P0(a),g),AND(rows,IN(x,P0(d)))));
  return E(IMP(guard,EQ(A(orbit,a,A(at,h,x)),A(image,A(orbit,d,x),v))));
}
static Symbol orbit_closed_agreement(DefinitionState *s){
  Operations o=operations(s);Symbol orbit=require_finite_orbit(s),closed=require_closed_under(s),at=require_graph_apply(s);
  const DefinitionExpr *old=V0,*cut=V1,*d=P0(old),*f=P1(old),*c=P0(cut),*g=P1(cut),*x=R(Y);
  const DefinitionExpr *rows=AI(IN(B,L(c)),EQ(A(at,L(f),B),A(at,L(g),B)));
  const DefinitionExpr *guard=AND(A(closed,d,f),AND(SUBSET(c,d),AND(A(closed,c,f),AND(rows,IN(x,c)))));
  return E(IMP(guard,EQ(A(orbit,old,x),A(orbit,cut,x))));
}
/* X=(D,f), Y=((A,g),(B,h)), where A and B partition D. */
static Symbol orbit_closed_block_count(DefinitionState *s){
  Operations o=operations(s);Symbol family=require_orbit_family(s),closed=require_closed_under(s),at=require_graph_apply(s),
    finite=require_finite(s),join=definition_symbol(s,"set.Union2"),disjoint=definition_symbol(s,"set.Disjoint"),
    card=require_nat_cardinality(s),add=require_integer_add(s);
  const DefinitionExpr *d=V0,*f=V1,*a=P0(P0(R(Y))),*g=P1(P0(R(Y))),*b=P0(P1(R(Y))),*h=P1(P1(R(Y)));
  const DefinitionExpr *old=A(at,L(f),B),*left=A(at,L(g),B),*right=A(at,L(h),B);
  const DefinitionExpr *A0=AND(A(closed,a,f),AI(IN(B,L(a)),EQ(old,left)));
  const DefinitionExpr *B0=AND(A(closed,b,f),AI(IN(B,L(b)),EQ(old,right)));
  const DefinitionExpr *parts=AND(EQ(A(join,a,b),d),AND(A(disjoint,a,b),AND(A0,B0)));
  const DefinitionExpr *guard=AND(U(finite,d),AND(A(closed,d,f),parts));
  return E(IMP(guard,EQ(U(card,A(family,d,f)),A(add,U(card,A(family,a,g)),U(card,A(family,b,h))))));
}
static Symbol orbit_simple_path_within(DefinitionState *s,bool restrict_range){
  Operations o=operations(s);Symbol orbit=require_finite_orbit(s),closed=require_closed_under(s),path=require_finite_orbit_path(s);
  const DefinitionExpr *domain=V0,*graph=V1,*start=P0(R(Y)),*end=P1(R(Y)),*data=PAIR(domain,graph);
  const DefinitionExpr *support=A(orbit,data,start);
  const DefinitionExpr *guard=AND(A(closed,domain,graph),AND(IN(start,domain),IN(end,support)));
  const DefinitionExpr *space=restrict_range?PAIR(support,graph):data;
  const DefinitionExpr *witness=A(path,L(space),PAIR(L(start),PAIR(L(end),B)));
  return E(IMP(guard,EA(witness,ONE)));
}
static Symbol orbit_simple_path(DefinitionState *s){return orbit_simple_path_within(s,false);}
static Symbol orbit_path_in_orbit(DefinitionState *s){return orbit_simple_path_within(s,true);}
static Symbol orbit_list_cycle_range(DefinitionState *s){
  Operations o=operations(s);Symbol orbit=require_finite_orbit(s),closed=require_closed_under(s),
    normal=require_to_list(s),length=require_list_length(s),range=require_function_image(s),
    at=require_graph_apply(s),successor=require_natural_successor(s);
  const DefinitionExpr *d=V0,*f=V1,*w=U(normal,R(Y)),*n=U(length,w),*image=U(range,w),*head=A(at,w,ZERO);
  const DefinitionExpr *next=U(successor,B),*j=ITE(EQ(next,L(n)),ZERO,next),*entry=A(at,L(w),B);
  const DefinitionExpr *rows=AI(IN(B,L(n)),EQ(A(at,L(f),entry),A(at,L(w),j)));
  const DefinitionExpr *guard=AND(A(closed,d,f),AND(IN(ZERO,n),AND(SUBSET(image,d),rows)));
  return E(IMP(guard,EQ(image,A(orbit,PAIR(d,f),head))));
}
/* X=(carrier,step), Y=(first,(last,word)). */
static Symbol orbit_simple_cycle_range(DefinitionState *s){
  Operations o=operations(s);Symbol orbit=require_finite_orbit(s),closed=require_closed_under(s),path=require_finite_orbit_path(s),
    at=require_graph_apply(s),range=require_function_image(s),normal=require_to_list(s);
  const DefinitionExpr *d=V0,*f=V1,*data=PAIR(d,f),*start=P0(R(Y)),*end=P0(P1(R(Y))),*w=P1(P1(R(Y)));
  const DefinitionExpr *word=PAIR(start,PAIR(end,w)),*back=EQ(A(at,f,end),start);
  const DefinitionExpr *guard=AND(A(closed,d,f),AND(A(path,data,word),back));
  return E(IMP(guard,EQ(U(range,U(normal,w)),A(orbit,data,start))));
}
/* X=(carrier,step), Y=((first,(last,word)),point). */
static Symbol orbit_simple_path_step(DefinitionState *s){
  Operations o=operations(s);Symbol path=require_finite_orbit_path(s),at=require_graph_apply(s),
    range=require_function_image(s),normal=require_to_list(s);
  const DefinitionExpr *data=P0(R(Y)),*x=P1(R(Y)),*end=P0(P1(data)),*w=P1(P1(data)),*points=U(range,U(normal,w));
  const DefinitionExpr *given=AND(A(path,PAIR(V0,V1),data),AND(IN(x,points),NOT(EQ(x,end))));
  return E(IMP(given,IN(A(at,V1,x),points)));
}
static Symbol orbit_simple_path_predecessor(DefinitionState *s){
  Operations o=operations(s);Symbol path=require_finite_orbit_path(s),at=require_graph_apply(s),
    range=require_function_image(s),normal=require_to_list(s);
  const DefinitionExpr *data=P0(R(Y)),*x=P1(R(Y)),*start=P0(data),*end=P0(P1(data)),*w=P1(P1(data));
  const DefinitionExpr *points=U(range,U(normal,w)),*f=V1;
  const DefinitionExpr *given=AND(A(path,PAIR(V0,f),data),AND(IN(x,points),NOT(EQ(x,start))));
  const DefinitionExpr *row=AND(NOT(EQ(B,L(end))),EQ(A(at,L(f),B),L(x)));
  return E(IMP(given,EA(IN(B,L(points)),row)));
}
/* X=(ambient carrier,step), Y=(path carrier,(path data,predecessor)). */
static Symbol orbit_simple_path_backward(DefinitionState *s){
  Operations o=operations(s);Symbol path=require_finite_orbit_path(s),at=require_graph_apply(s),perm=require_permutation_on(s),
    range=require_function_image(s),normal=require_to_list(s);
  const DefinitionExpr *d=V0,*f=V1,*a=P0(R(Y)),*data=P0(P1(R(Y))),*x=P1(P1(R(Y)));
  const DefinitionExpr *start=P0(data),*end=P0(P1(data)),*points=U(range,U(normal,P1(P1(data)))),*next=A(at,f,x);
  const DefinitionExpr *entry=AND(IN(x,d),AND(IN(next,points),NOT(EQ(next,start))));
  const DefinitionExpr *given=AND(A(perm,d,f),AND(SUBSET(a,d),AND(A(path,PAIR(a,f),data),entry)));
  return E(IMP(given,AND(IN(x,points),NOT(EQ(x,end)))));
}
/* X=(ambient carrier,step), Y=(path carrier,(first segment data,(outside start,approach word))). */
static Symbol orbit_simple_path_approach(DefinitionState *s){
  Operations o=operations(s);Symbol path=require_finite_orbit_path(s),perm=require_permutation_on(s),
    range=require_function_image(s),normal=require_to_list(s),select=require_select(s),
    single=definition_symbol(s,"set.Singleton"),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *d=V0,*f=V1,*a=P0(R(Y)),*data=P0(P1(R(Y))),*second=P1(P1(R(Y)));
  const DefinitionExpr *head=P0(data),*u=P0(second),*w=P1(second),*points=U(range,U(normal,P1(P1(data))));
  const DefinitionExpr *outer=A(select,d,NOT(IN(B,L(points)))),*allowed=A(join,outer,U(single,head));
  const DefinitionExpr *first=A(path,PAIR(a,f),data),*approach=A(path,PAIR(a,f),PAIR(u,PAIR(head,w)));
  const DefinitionExpr *given=AND(A(perm,d,f),AND(SUBSET(a,d),AND(first,AND(approach,NOT(IN(u,points))))));
  return E(IMP(given,SUBSET(U(range,U(normal,w)),allowed)));
}
static Symbol orbit_transitive(DefinitionState*s){Operations o=operations(s);Symbol orb=require_finite_orbit(s);return E(IMP(IN(P1(R(Y)),A(orb,R(X),P0(R(Y)))),SUBSET(A(orb,R(X),P1(R(Y))),A(orb,R(X),P0(R(Y))))));}
static Symbol orbit_closed(DefinitionState*s){Operations o=operations(s);Symbol orb=require_finite_orbit(s),cl=require_closed_under(s);return E(IMP(A(cl,V0,V1),A(cl,A(orb,R(X),R(Y)),V1)));}
static Symbol orbit_finite(DefinitionState*s){Operations o=operations(s);Symbol orb=require_finite_orbit(s),fin=require_finite(s);return E(IMP(U(fin,V0),U(fin,A(orb,R(X),R(Y)))));}
static Symbol orbit_fixed_singleton(DefinitionState *s){
 Operations o=operations(s);Symbol orb=require_finite_orbit(s),cl=require_closed_under(s),
   at=require_graph_apply(s),single=definition_symbol(s,"set.Singleton");
 const DefinitionExpr *z=R(Y),*fixed=EQ(A(at,V1,z),z),*one=EQ(A(orb,PAIR(V0,V1),z),U(single,z));
 return E(IMP(AND(A(cl,V0,V1),IN(z,V0)),EQ(one,fixed)));
}
static Symbol orbit_step_decomposition(DefinitionState *s){
 Operations o=operations(s);Symbol orbit=require_finite_orbit(s),cl=require_closed_under(s),
   at=require_graph_apply(s),single=definition_symbol(s,"set.Singleton"),join=definition_symbol(s,"set.Union2");
 const DefinitionExpr *x=R(Y),*data=PAIR(V0,V1),*next=A(at,V1,x);
 const DefinitionExpr *parts=A(join,A(orbit,data,next),U(single,x));
 return E(IMP(AND(A(cl,V0,V1),IN(x,V0)),EQ(A(orbit,data,x),parts)));
}
static Symbol orbit_comparable_points(DefinitionState *s){
 Operations o=operations(s);Symbol orbit=require_finite_orbit(s),cl=require_closed_under(s);
 const DefinitionExpr *data=PAIR(V0,V1),*root=P0(R(Y)),*ends=P1(R(Y)),*a=P0(ends),*b=P1(ends);
 const DefinitionExpr *oRoot=A(orbit,data,root);
 const DefinitionExpr *guard=AND(A(cl,V0,V1),AND(IN(root,V0),AND(IN(a,oRoot),IN(b,oRoot))));
 return E(IMP(guard,OR(IN(b,A(orbit,data,a)),IN(a,A(orbit,data,b)))));
}
static Symbol permutation_closed_restriction(DefinitionState*s){Operations o=operations(s);Symbol fin=require_finite(s),perm=require_permutation_on(s),cl=require_closed_under(s),res=require_graph_restrict(s),im=require_function_image(s);return E(IMP(AND(U(fin,V0),AND(A(perm,V0,V1),AND(SUBSET(R(Y),V0),A(cl,R(Y),V1)))),EQ(U(im,A(res,V1,R(Y))),R(Y))));}
static Symbol permutation_restrict_closed(DefinitionState *s){
  Operations o=operations(s);Symbol fin=require_finite(s),perm=require_permutation_on(s),cl=require_closed_under(s),
    restrictGraph=require_graph_restrict(s),at=require_graph_apply(s);
  const DefinitionExpr *d=V0,*f=V1,*a=R(Y),*g=A(restrictGraph,f,a);
  const DefinitionExpr *values=AI(IN(B,L(a)),EQ(A(at,L(g),B),A(at,L(f),B)));
  const DefinitionExpr *guard=AND(U(fin,d),AND(A(perm,d,f),AND(SUBSET(a,d),A(cl,a,f))));
  return E(IMP(guard,AND(A(perm,a,g),values)));
}
/* X=((first carrier, first permutation),(second carrier, second permutation)). */
static Symbol permutation_disjoint_union(DefinitionState *s){
  Operations o=operations(s);Symbol perm=require_permutation_on(s),at=require_graph_apply(s),join=definition_symbol(s,"set.Union2"),
    disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a=P0(V0),*b=P0(V1),*f=P1(V0),*h=P1(V1),*u=A(join,f,h),*d=A(join,a,b);
  const DefinitionExpr *left=AI(IN(B,L(a)),EQ(A(at,L(u),B),A(at,L(f),B)));
  const DefinitionExpr *right=AI(IN(B,L(b)),EQ(A(at,L(u),B),A(at,L(h),B)));
  const DefinitionExpr *guard=AND(A(disjoint,a,b),AND(A(perm,a,f),A(perm,b,h)));
  return E(IMP(guard,AND(A(perm,d,u),AND(left,right))));
}
static Symbol permutation_closed_complement(DefinitionState*s){Operations o=operations(s);Symbol fin=require_finite(s),perm=require_permutation_on(s),cl=require_closed_under(s),select=require_select(s);return E(IMP(AND(U(fin,V0),AND(A(perm,V0,V1),AND(SUBSET(R(Y),V0),A(cl,R(Y),V1)))),A(cl,A(select,V0,NOT(IN(B,L(R(Y))))),V1)));}
static Symbol permutation_closed_carrier(DefinitionState*s){Operations o=operations(s);Symbol perm=require_permutation_on(s),cl=require_closed_under(s);return E(IMP(A(perm,R(X),R(Y)),A(cl,R(X),R(Y))));}
static Symbol permutation_inverse(DefinitionState *s){
 Operations o=operations(s);Symbol perm=require_permutation_on(s),inv=require_inverse(s);
 return E(IMP(A(perm,R(X),R(Y)),A(perm,R(X),U(inv,R(Y)))));
}
static Symbol permutation_closed_inverse(DefinitionState *s){
  Operations o=operations(s);Symbol fin=require_finite(s),perm=require_permutation_on(s),
    closed=require_closed_under(s),inv=require_inverse(s);
  const DefinitionExpr *d=V0,*p=V1,*a=R(Y);
  return E(IMP(AND(U(fin,d),AND(A(perm,d,p),AND(SUBSET(a,d),A(closed,a,p)))),A(closed,a,U(inv,p))));
}
static Symbol orbit_inverse_statement(DefinitionState *s,bool family){
  Operations o=operations(s);Symbol fin=require_finite(s),perm=require_permutation_on(s),inv=require_inverse(s),
    orbit=require_finite_orbit(s),orbits=require_orbit_family(s);
  const DefinitionExpr *d=V0,*p=V1,*q=U(inv,p),*guard=AND(U(fin,d),A(perm,d,p));
  if(family)return E(IMP(guard,EQ(A(orbits,d,q),A(orbits,d,p))));
  return E(IMP(guard,EQ(A(orbit,PAIR(d,q),R(Y)),A(orbit,PAIR(d,p),R(Y)))));
}
static Symbol orbit_inverse(DefinitionState *s){return orbit_inverse_statement(s,false);}
static Symbol orbit_family_inverse(DefinitionState *s){return orbit_inverse_statement(s,true);}
static Symbol orbit_symmetric(DefinitionState*s){Operations o=operations(s);Symbol fin=require_finite(s),perm=require_permutation_on(s),orb=require_finite_orbit(s);return E(IMP(AND(U(fin,V0),AND(A(perm,V0,V1),IN(P1(R(Y)),A(orb,R(X),P0(R(Y)))))),IN(P0(R(Y)),A(orb,R(X),P1(R(Y))))));}
static Symbol orbit_equal(DefinitionState*s){Operations o=operations(s);Symbol fin=require_finite(s),perm=require_permutation_on(s),orb=require_finite_orbit(s);return E(IMP(AND(U(fin,V0),AND(A(perm,V0,V1),IN(P1(R(Y)),A(orb,R(X),P0(R(Y)))))),EQ(A(orb,R(X),P0(R(Y))),A(orb,R(X),P1(R(Y))))));}
static Symbol orbit_predecessor(DefinitionState*s){Operations o=operations(s);Symbol fin=require_finite(s),perm=require_permutation_on(s),orb=require_finite_orbit(s),at=require_graph_apply(s);const DefinitionExpr*orbit=A(orb,PAIR(V0,V1),P0(R(Y)));return E(IMP(AND(U(fin,V0),AND(A(perm,V0,V1),IN(P1(R(Y)),orbit))),EA(IN(B,L(orbit)),EQ(A(at,L(V1),B),L(P1(R(Y)))))));}
static Symbol orbit_disjoint(DefinitionState*s){Operations o=operations(s);Symbol fin=require_finite(s),perm=require_permutation_on(s),orb=require_finite_orbit(s),dis=definition_symbol(s,"set.Disjoint");const DefinitionExpr*a=A(orb,R(X),P0(R(Y))),*b=A(orb,R(X),P1(R(Y)));return E(IMP(AND(U(fin,V0),A(perm,V0,V1)),OR(EQ(a,b),A(dis,a,b))));}
static Symbol orbit_family_finite(DefinitionState*s){Operations o=operations(s);Symbol fam=require_orbit_family(s),fin=require_finite(s);return E(IMP(U(fin,R(X)),U(fin,A(fam,R(X),R(Y)))));}
static Symbol orbit_uniform_count(DefinitionState *s){
  Operations o=operations(s);Symbol finite=require_finite(s),perm=require_permutation_on(s),
    orbit=require_finite_orbit(s),family=require_orbit_family(s),card=require_nat_cardinality(s),mul=require_integer_mul(s);
  const DefinitionExpr *d=V0,*f=V1,*k=R(Y),*space=PAIR(d,f);
  const DefinitionExpr *rows=AI(IN(B,L(d)),EQ(U(card,A(orbit,L(space),B)),L(k)));
  const DefinitionExpr *guard=AND(U(finite,d),AND(A(perm,d,f),rows));
  return E(IMP(guard,EQ(U(card,d),A(mul,U(card,A(family,d,f)),k))));
}
static Symbol orbit_family_union(DefinitionState*s){Operations o=operations(s);Symbol fam=require_orbit_family(s),un=definition_symbol(s,"set.Bigunion");return E(EQ(U(un,A(fam,R(X),R(Y))),R(X)));}
static Symbol orbit_family_members(DefinitionState*s){Operations o=operations(s);Symbol fam=require_orbit_family(s);return E(IMP(IN(R(Y),A(fam,V0,V1)),AND(SUBSET(R(Y),V0),NOT(EQ(R(Y),ZERO)))));}
static Symbol orbit_cardinality(DefinitionState*s){Operations o=operations(s);Symbol orb=require_finite_orbit(s),fin=require_finite(s),card=require_cardinality(s);return E(IMP(U(fin,V0),SUBSET(U(card,A(orb,R(X),R(Y))),U(card,V0))));}
static Symbol orbit_family_cardinality(DefinitionState*s){Operations o=operations(s);Symbol fam=require_orbit_family(s),fin=require_finite(s),card=require_cardinality(s);return E(IMP(U(fin,R(X)),SUBSET(U(card,A(fam,R(X),R(Y))),U(card,R(X)))));}
static Symbol orbit_invariant(DefinitionState*s){
 Operations o=operations(s);Symbol cl=require_closed_under(s),at=require_graph_apply(s),orb=require_finite_orbit(s);
 const DefinitionExpr*h=P0(R(Y)),*a=P1(R(Y)),*value=A(at,L(h),B),*initial=A(at,h,a);
 const DefinitionExpr*invariant=AI(IN(B,L(V0)),EQ(A(at,L(h),A(at,L(V1),B)),value));
 return E(IMP(AND(A(cl,V0,V1),AND(IN(a,V0),invariant)),AI(IN(B,A(orb,PAIR(L(V0),L(V1)),L(a))),EQ(value,L(initial)))));
}
static Symbol orbit_sequence(DefinitionState*s){
 Operations o=operations(s);Symbol cl=require_closed_under(s),at=require_graph_apply(s),orb=require_finite_orbit(s),nat=require_natural(s),succ=require_successor(s);
 const DefinitionExpr*k=P0(R(Y)),*h=P1(R(Y)),*initial=A(at,h,ZERO);
 const DefinitionExpr*steps=AI(IN(B,L(k)),EQ(A(at,L(V1),A(at,L(h),B)),A(at,L(h),U(succ,B))));
 return E(IMP(AND(U(nat,k),AND(A(cl,V0,V1),AND(IN(initial,V0),steps))),IN(A(at,h,k),A(orb,PAIR(V0,V1),initial))));
}
static Symbol orbit_representative_cardinality(DefinitionState*s){
 Operations o=operations(s);Symbol fin=require_finite(s),perm=require_permutation_on(s),at=require_graph_apply(s),orb=require_finite_orbit(s),fam=require_orbit_family(s),card=require_cardinality(s),sel=require_select(s);
 const DefinitionExpr*hx=A(at,L(R(Y)),B),*representatives=A(sel,V0,EQ(hx,B));
 const DefinitionExpr*member=AI(IN(B,L(V0)),IN(hx,A(orb,PAIR(L(V0),L(V1)),B))),
  *invariant=AI(IN(B,L(V0)),EQ(A(at,L(R(Y)),A(at,L(V1),B)),hx));
 return E(IMP(AND(U(fin,V0),AND(A(perm,V0,V1),AND(member,invariant))),EQ(U(card,A(fam,V0,V1)),U(card,representatives))));
}
static Symbol map_empty_valid(DefinitionState*s){Operations o=operations(s);Symbol valid=require_is_finite_map(s),empty=require_empty_finite_map(s);return E(U(valid,R(empty)));}
static Symbol map_empty_carrier_colorable(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),colorable=require_map_colorable(s);
  return E(IMP(EQ(U(darts,R(X)),ZERO),U(colorable,R(X))));
}
static Symbol map_empty_colorable(DefinitionState *s){
  Operations o=operations(s);Symbol empty=require_empty_finite_map(s),colorable=require_map_colorable(s);
  return E(U(colorable,R(empty)));
}
static Symbol map_counterexample_valid(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),normal=require_to_finite_map(s),
    colorable=require_map_colorable(s);
  return E(IMP(NOT(U(colorable,R(X))),AND(U(valid,R(X)),EQ(U(normal,R(X)),R(X)))));
}
static Symbol map_bad_size_member(DefinitionState *s){
  Operations o=operations(s);Symbol sizes=require_map_bad_sizes(s),bad=require_map_bad_at_size(s),succ=require_successor(s);
  return E(EQ(IN(R(Y),U(sizes,R(X))),AND(IN(R(Y),U(succ,R(X))),U(bad,R(Y)))));
}
static Symbol map_counterexample_bad_sizes(DefinitionState *s){
  Operations o=operations(s);Symbol eligible=require_map_eligible(s),colorable=require_map_colorable(s),
    darts=require_map_darts(s),card=require_nat_cardinality(s),sizes=require_map_bad_sizes(s),nat=require_natural(s);
  const DefinitionExpr *size=U(card,U(darts,R(X))),*bounded=U(sizes,size);
  return E(IMP(AND(U(eligible,R(X)),NOT(U(colorable,R(X)))),
    AND(U(nat,size),AND(IN(size,bounded),NOT(EQ(bounded,ZERO))))));
}
static Symbol map_counterexample_exists_minimal(DefinitionState *s){
  Operations o=operations(s);Symbol eligible=require_map_eligible(s),colorable=require_map_colorable(s),
    minimal=require_map_minimal_counterexample(s);
  return E(IMP(AND(U(eligible,R(X)),NOT(U(colorable,R(X)))),EX(U(minimal,B))));
}
static Symbol minimal_counterexample_reduction(DefinitionState *s){
  Operations o=operations(s);Symbol none=require_no_minimal_map(s),color=require_combinatorial_four_color(s);
  return E(IMP(R(none),R(color)));
}
static Symbol map_normal_valid(DefinitionState*s){Operations o=operations(s);Symbol valid=require_is_finite_map(s),normal=require_to_finite_map(s);return E(U(valid,U(normal,R(X))));}
static Symbol map_restriction_valid(DefinitionState *s){
  Operations o=operations(s);Symbol on=require_map_restriction_on(s),restrictMap=require_map_restriction(s),
    valid=require_is_finite_map(s),darts=require_map_darts(s),restrictGraph=require_graph_restrict(s),
    edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s);
  const DefinitionExpr *m=R(X),*a=R(Y),*h=A(restrictMap,m,a);
  const DefinitionExpr *e=EQ(U(edge,h),A(restrictGraph,U(edge,m),a)),
    *n=EQ(U(node,h),A(restrictGraph,U(node,m),a)),*f=EQ(U(face,h),A(restrictGraph,U(face,m),a));
  return E(IMP(A(on,m,a),AND(U(valid,h),AND(EQ(U(darts,h),a),AND(e,AND(n,f))))));
}
/* X=(map,closed subset), Y=point of the subset. */
static Symbol map_restriction_values(DefinitionState *s){
  Operations o=operations(s);Symbol on=require_map_restriction_on(s),restrictMap=require_map_restriction(s),
    edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),at=require_graph_apply(s);
  const DefinitionExpr *m=V0,*a=V1,*h=A(restrictMap,m,a),*x=R(Y);
  const DefinitionExpr *e=EQ(A(at,U(edge,h),x),A(at,U(edge,m),x)),
    *n=EQ(A(at,U(node,h),x),A(at,U(node,m),x)),*f=EQ(A(at,U(face,h),x),A(at,U(face,m),x));
  return E(IMP(AND(A(on,m,a),IN(x,a)),AND(e,AND(n,f))));
}
/* X=(map,closed subset), Y=dart outside that subset. */
static Symbol map_restriction_walkup(DefinitionState *s){
  Operations o=operations(s);Symbol on=require_map_restriction_on(s),restrictMap=require_map_restriction(s),
    walk=require_map_walkup_edge(s),darts=require_map_darts(s);
  const DefinitionExpr *m=V0,*a=V1,*z=R(Y),*h=A(walk,m,z);
  const DefinitionExpr *guard=AND(A(on,m,a),AND(IN(z,U(darts,m)),NOT(IN(z,a))));
  return E(IMP(guard,AND(A(on,h,a),EQ(A(restrictMap,h,a),A(restrictMap,m,a)))));
}
static Symbol map_restriction_orbits(DefinitionState *s){
  Operations o=operations(s);Symbol on=require_map_restriction_on(s),restrictMap=require_map_restriction(s),
    darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),
    face=require_map_face(s),orbit=require_finite_orbit(s);
  const DefinitionExpr *m=V0,*a=V1,*h=A(restrictMap,m,a),*x=R(Y);
  const DefinitionExpr *old=U(darts,m),*next=U(darts,h);
  const DefinitionExpr *e=EQ(A(orbit,PAIR(next,U(edge,h)),x),A(orbit,PAIR(old,U(edge,m)),x));
  const DefinitionExpr *n=EQ(A(orbit,PAIR(next,U(node,h)),x),A(orbit,PAIR(old,U(node,m)),x));
  const DefinitionExpr *f=EQ(A(orbit,PAIR(next,U(face,h)),x),A(orbit,PAIR(old,U(face,m)),x));
  return E(IMP(AND(A(on,m,a),IN(x,a)),AND(e,AND(n,f))));
}
static Symbol map_restriction_planar(DefinitionState *s){
  Operations o=operations(s);Symbol on=require_map_restriction_on(s),restrictMap=require_map_restriction(s),
    planar=require_map_planar(s);
  return E(IMP(AND(A(on,R(X),R(Y)),U(planar,R(X))),U(planar,A(restrictMap,R(X),R(Y)))));
}
static Symbol map_restriction_eligible(DefinitionState *s){
  Operations o=operations(s);Symbol on=require_map_restriction_on(s),restrictMap=require_map_restriction(s),
    eligible=require_map_eligible(s);
  return E(IMP(AND(A(on,R(X),R(Y)),U(eligible,R(X))),U(eligible,A(restrictMap,R(X),R(Y)))));
}
static Symbol map_restriction_component_smaller(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),eligible=require_map_eligible(s),
    darts=require_map_darts(s),component=require_map_component(s),restrictMap=require_map_restriction(s),card=require_nat_cardinality(s);
  const DefinitionExpr *m=R(X),*d=U(darts,m),*x=R(Y),*a=A(component,m,x),*h=A(restrictMap,m,a);
  const DefinitionExpr *on=AND(U(valid,m),AND(U(eligible,m),AND(IN(x,d),NOT(EQ(a,d)))));
  return E(IMP(on,AND(U(eligible,h),IN(U(card,U(darts,h)),U(card,d)))));
}
static Symbol map_colorable_components(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),
    component=require_map_component(s),restrictMap=require_map_restriction(s),colorable=require_map_colorable(s);
  const DefinitionExpr *m=R(X),*d=U(darts,m),*cm=A(component,L(m),B);
  const DefinitionExpr *colorings=AI(IN(B,L(d)),U(colorable,A(restrictMap,L(m),cm)));
  return E(IMP(AND(U(valid,m),colorings),U(colorable,m)));
}
static Symbol map_minimal_connected(DefinitionState *s){
  Operations o=operations(s);Symbol minimal=require_map_minimal_counterexample(s),connected=require_map_connected(s),
    darts=require_map_darts(s);
  return E(IMP(U(minimal,R(X)),AND(NOT(EQ(U(darts,R(X)),ZERO)),U(connected,R(X)))));
}
static Symbol map_permutations(DefinitionState*s){Operations o=operations(s);Symbol d=require_map_darts(s),e=require_map_edge(s),n=require_map_node(s),f=require_map_face(s),fin=require_finite(s),perm=require_permutation_on(s);return E(AND(U(fin,U(d,R(X))),AND(A(perm,U(d,R(X)),U(e,R(X))),AND(A(perm,U(d,R(X)),U(n,R(X))),A(perm,U(d,R(X)),U(f,R(X)))))));}
static Symbol component_statement(DefinitionState*s,unsigned kind){
 Operations o=operations(s);Symbol d=require_map_darts(s),comp=require_map_component(s),cl=require_map_closed(s),fin=require_finite(s),fam=require_map_components(s),card=require_cardinality(s),un=definition_symbol(s,"set.Bigunion"),sel=require_select(s),dis=definition_symbol(s,"set.Disjoint");
 const DefinitionExpr *carrier=U(d,R(X)),*a=P0(R(Y)),*b=P1(R(Y)),*oa=A(comp,R(X),a),*ob=A(comp,R(X),b),*value=A(comp,R(X),R(Y));
 switch(kind){
 case 0:return E(SUBSET(value,carrier));
 case 1:return E(IMP(IN(R(Y),carrier),IN(R(Y),value)));
 case 2:return E(IMP(NOT(IN(R(Y),carrier)),EQ(value,ZERO)));
 case 3:return E(IMP(AND(SUBSET(b,carrier),AND(IN(a,b),A(cl,R(X),b))),SUBSET(oa,b)));
 case 4:return E(IMP(IN(b,oa),SUBSET(ob,oa)));
 case 5:return E(A(cl,R(X),value));
 case 6:return E(IMP(AND(SUBSET(R(Y),carrier),A(cl,R(X),R(Y))),A(cl,R(X),A(sel,carrier,NOT(IN(B,L(R(Y))))))));
 case 7:return E(IMP(IN(b,oa),IN(a,ob)));
 case 8:return E(IMP(IN(b,oa),EQ(oa,ob)));
 case 9:return E(OR(EQ(oa,ob),A(dis,oa,ob)));
 case 10:return E(U(fin,value));
 case 11:return E(IMP(IN(R(Y),U(fam,R(X))),AND(SUBSET(R(Y),carrier),NOT(EQ(R(Y),ZERO)))));
 case 12:return E(EQ(U(un,U(fam,R(X))),carrier));
 case 13:return E(U(fin,U(fam,R(X))));
 case 14:return E(SUBSET(U(card,value),U(card,carrier)));
 case 15:return E(SUBSET(U(card,U(fam,R(X))),U(card,carrier)));
 case 16:return E(A(cl,R(X),carrier));
 default:{Symbol singleton=definition_symbol(s,"set.Singleton");return E(IMP(AND(IN(R(Y),carrier),EQ(value,carrier)),EQ(U(fam,R(X)),U(singleton,carrier))));}
 }
}
#define COMPONENT_BODY(name,index) static Symbol name(DefinitionState*s){return component_statement(s,index);}
COMPONENT_BODY(component_subset,0) COMPONENT_BODY(component_self,1) COMPONENT_BODY(component_outside,2)
COMPONENT_BODY(component_least,3) COMPONENT_BODY(component_transitive,4) COMPONENT_BODY(component_closed,5)
COMPONENT_BODY(component_complement,6) COMPONENT_BODY(component_symmetric,7) COMPONENT_BODY(component_equal,8)
COMPONENT_BODY(component_disjoint,9) COMPONENT_BODY(component_finite,10) COMPONENT_BODY(component_members,11)
COMPONENT_BODY(component_union,12) COMPONENT_BODY(component_family_finite,13) COMPONENT_BODY(component_cardinality,14)
COMPONENT_BODY(component_family_cardinality,15) COMPONENT_BODY(map_closed_carrier,16)
COMPONENT_BODY(component_family_singleton,17)
#undef COMPONENT_BODY
static Symbol interpreter_bases(DefinitionState*s,unsigned group) {
  Operations o=operations(s);Symbol value=o.one,len=require_list_length(s);
  if(group==0){
    Symbol ops[5];for(unsigned c=0;c<4;++c)ops[c]=require_diagram_neighbor_color(s,c);
    ops[4]=require_diagram_boundary_collision(s);
    for(unsigned c=0;c<5;++c)value=E(AND(R(value),EQ(A(ops[c],ZERO,R(Y)),ZERO)));
  }else if(group==1){
    Symbol op=require_diagram_weighted_scan(s);
    return E(EQ(A(op,ZERO,R(Y)),AND(EQ(U(len,P0(R(Y))),ZERO),P0(P0(P1(R(Y)))))));
  }else if(group==2){
    for(unsigned c=0;c<4;++c){Symbol op=require_diagram_seed_compatibility(s,c);
      value=E(AND(R(value),EQ(A(op,ZERO,R(Y)),c?ZERO:EQ(U(len,P1(R(Y))),ZERO))));}
  }else{
    for(unsigned p=0;p<256;++p){unsigned seen=0;for(unsigned c=0;c<4;++c)seen|=1u<<((p>>(2*c))&3);if(seen!=15)continue;
      for(unsigned c=0;c<4;++c){Symbol op=require_diagram_observation(s,p,c);
        value=E(AND(R(value),EQ(A(op,ZERO,R(Y)),c?ZERO:EQ(U(len,P1(P1(R(Y)))),ZERO))));}}
  }
  return value;
}
static Symbol interpreter_cons(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_diagram_interior_check(s),row=require_diagram_edge_check(s),cons=require_list_cons(s);
  return E(EQ(A(op,A(cons,V0,V1),R(Y)),AND(A(row,V0,R(Y)),A(op,V1,R(Y)))));
}
static Symbol interpreter_singletons(DefinitionState*s) {
  Operations o=operations(s);Symbol value=o.one,cons=require_list_cons(s),ops[7],rows[7];
  ops[0]=require_diagram_interior_check(s);rows[0]=require_diagram_edge_check(s);
  for(unsigned c=0;c<4;++c){ops[1+c]=require_diagram_neighbor_color(s,c);rows[1+c]=require_diagram_color_test(s,c);}
  ops[5]=require_diagram_boundary_collision(s);rows[5]=require_diagram_collision_row(s);
  ops[6]=require_diagram_seed_evaluation(s);rows[6]=require_diagram_seed_row(s);
  for(unsigned c=0;c<7;++c)value=E(AND(R(value),EQ(A(ops[c],A(cons,R(X),ZERO),R(Y)),A(rows[c],R(X),R(Y)))));
  return value;
}
static Symbol interpreter_cons_group(DefinitionState*s) {
  Operations o=operations(s);Symbol value=o.one,cons=require_list_cons(s),ops[7],rows[7];
  ops[0]=require_diagram_interior_check(s);rows[0]=require_diagram_edge_check(s);
  for(unsigned c=0;c<4;++c){ops[1+c]=require_diagram_neighbor_color(s,c);rows[1+c]=require_diagram_color_test(s,c);}
  ops[5]=require_diagram_boundary_collision(s);rows[5]=require_diagram_collision_row(s);
  ops[6]=require_diagram_seed_evaluation(s);rows[6]=require_diagram_seed_row(s);
  for(unsigned c=0;c<7;++c)value=E(AND(R(value),EQ(A(ops[c],A(cons,V0,V1),R(Y)),A(c?o.or:o.and,A(rows[c],V0,R(Y)),A(ops[c],V1,R(Y))))));
  return value;
}
static Symbol interpreter_concats(DefinitionState*s) {
 Operations o=operations(s);Symbol value=o.one,cat=require_list_concat(s),ops[6];
 ops[0]=require_diagram_interior_check(s);for(unsigned c=0;c<4;++c)ops[1+c]=require_diagram_neighbor_color(s,c);
 ops[5]=require_diagram_seed_evaluation(s);
 for(unsigned c=0;c<6;++c)value=E(AND(R(value),EQ(A(ops[c],A(cat,V0,V1),R(Y)),A(c?o.or:o.and,A(ops[c],V0,R(Y)),A(ops[c],V1,R(Y))))));
 return value;
}
static Symbol interpreter_bases0(DefinitionState*s){return interpreter_bases(s,0);}
static Symbol interpreter_bases1(DefinitionState*s){return interpreter_bases(s,1);}
static Symbol interpreter_bases2(DefinitionState*s){return interpreter_bases(s,2);}
static Symbol interpreter_bases3(DefinitionState*s){return interpreter_bases(s,3);}
static Symbol program_identity_rule(DefinitionState*s,unsigned kind) {
  Operations o=operations(s);Symbol p=four_color_identity_program(s);
  Symbol op=kind==0?require_color_program_emit(s):kind==1?require_color_program_advance(s):require_color_program_run(s);
  if(kind<2)return E(EQ(A(op,R(p),R(X)),kind?R(p):R(X)));
  Symbol norm=require_to_list(s);
  return E(EQ(A(op,R(X),R(p)),U(norm,R(X))));
}
static Symbol program_identity_emit(DefinitionState*s){return program_identity_rule(s,0);}
static Symbol program_identity_advance(DefinitionState*s){return program_identity_rule(s,1);}
static Symbol program_identity_run(DefinitionState*s){return program_identity_rule(s,2);}
static Symbol program_state_cons(DefinitionState*s) {
  Operations o=operations(s);Symbol st=require_color_program_state(s),cons=require_list_cons(s),adv=require_color_program_advance(s),
    nat=require_natural(s),len=require_list_length(s),succ=require_successor(s);
  const DefinitionExpr*a=P0(R(X)),*l=P1(R(X)),*p=P0(R(Y)),*n=P1(R(Y));
  return E(IMP(AND(U(nat,n),SUBSET(n,U(len,l))),
    EQ(A(st,PAIR(A(cons,a,l),p),U(succ,n)),A(st,PAIR(l,A(adv,p,a)),n))));
}
static Symbol program_cons(DefinitionState*s) {
  Operations o=operations(s);Symbol run=require_color_program_run(s),cons=require_list_cons(s),
    emit=require_color_program_emit(s),adv=require_color_program_advance(s);
  return E(EQ(A(run,A(cons,V0,V1),R(Y)),A(cons,A(emit,R(Y),V0),A(run,V1,A(adv,R(Y),V0)))));
}
static Symbol program_normalized(DefinitionState*s){
 Operations o=operations(s);Symbol run=require_color_program_run(s),norm=require_to_list(s);
 return E(EQ(A(run,U(norm,R(X)),R(Y)),R(run)));
}
static Symbol color_cases(DefinitionState*s) {
  Operations o=operations(s);Symbol color=require_to_four_color(s),d[4];
  for(unsigned k=0;k<4;++k)d[k]=four_color_digit(s,k);
  const DefinitionExpr *v=U(color,R(X));
  return E(OR(OR(EQ(v,R(d[0])),EQ(v,R(d[1]))),OR(EQ(v,R(d[2])),EQ(v,R(d[3])))));
}
static Symbol color_distinct(DefinitionState*s) {
  Operations o=operations(s);Symbol result=o.one,d[4];
  for(unsigned k=0;k<4;++k)d[k]=four_color_digit(s,k);
  for(unsigned i=0;i<4;++i)for(unsigned j=i+1;j<4;++j)result=E(AND(R(result),NOT(EQ(R(d[i]),R(d[j])))));
  return result;
}
static Symbol color_codec(DefinitionState*s,unsigned k) {
  Operations o=operations(s);Symbol low=require_color_low(s),high=require_color_high(s),round=definition_symbol(s,"ite.RoundBool"),color=require_to_four_color(s);
  const DefinitionExpr *a=U(round,U(low,R(X))),*b=U(round,U(high,R(X)));
  Symbol digit=four_color_digit(s,k);
  return E(EQ(AND(k&1?a:NOT(a),k&2?b:NOT(b)),EQ(U(color,R(X)),R(digit))));
}
#define CODEC(k) static Symbol color_codec_##k(DefinitionState*s){return color_codec(s,k);}
CODEC(0) CODEC(1) CODEC(2) CODEC(3)
#undef CODEC
static Symbol color_clauses(DefinitionState*s,bool contract) {
  Operations o=operations(s);Symbol color=require_to_four_color(s),rows[4];
  for(unsigned k=0;k<4;++k){
    Symbol a=four_color_atom(s,X,k),b=four_color_atom(s,Y,k);
    rows[k]=contract?E(AND(OR(NOT(R(a)),R(b)),OR(R(a),NOT(R(b))))):E(OR(NOT(R(a)),NOT(R(b))));
  }
  const DefinitionExpr *e=EQ(U(color,R(X)),U(color,R(Y)));
  return E(IMP(contract?e:NOT(e),AND(AND(R(rows[0]),R(rows[1])),AND(R(rows[2]),R(rows[3])))));
}
static Symbol color_edge_clauses(DefinitionState*s){return color_clauses(s,false);}
static Symbol color_contract_clauses(DefinitionState*s){return color_clauses(s,true);}
static Symbol graph_contract_edge(DefinitionState *s) {
  Operations o=operations(s);Symbol col=require_graph_contract_coloring(s),at=require_graph_apply(s),color=require_to_four_color(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *f=P0(R(Y)),*u=P0(P1(R(Y))),*v=P1(P1(R(Y))),*edge=A(upair,u,v);
  return E(IMP(AND(A(col,R(X),f),IN(edge,P1(V0))),
    EQ(EQ(U(color,A(at,f,u)),U(color,A(at,f,v))),IN(edge,V1))));
}
static Symbol palette_prefix_rule(DefinitionState *s) {
  Operations o=operations(s);Symbol normal=require_palette_normal(s),prefix=require_palette_prefix(s),length=require_list_length(s);
  return E(IMP(AND(A(normal,V0,R(Y)),IN(V1,U(length,V0))),A(prefix,R(X),R(Y))));
}
static Symbol candidate_contract(DefinitionState *s) {
  Operations o=operations(s);Symbol candidate=require_diagram_color_candidate(s),contract=require_graph_contract_coloring(s),graph=require_diagram_code_graph(s);
  return E(IMP(A(candidate,R(X),R(Y)),A(contract,PAIR(U(graph,V0),P0(V1)),R(Y))));
}
static Symbol minimal_noncolorable(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_map_minimal_counterexample(s),c=require_map_colorable(s);
  return E(IMP(U(m,R(X)),NOT(U(c,R(X)))));
}
static Symbol minimal_eligible(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_map_minimal_counterexample(s),e=require_map_eligible(s);
  return E(IMP(U(m,R(X)),U(e,R(X))));
}
static Symbol map_identity(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_to_finite_map(s),v=require_is_finite_map(s);
  return E(IMP(U(v,R(X)),EQ(U(m,R(X)),R(X))));
}
static Symbol word_identity(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_to_color_word(s),v=require_is_color_word(s);
  return E(IMP(U(v,R(X)),EQ(U(m,R(X)),R(X))));
}
static Symbol color_identity(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_to_four_color(s),four=require_four_colors(s);
  return E(IMP(IN(R(X),R(four)),EQ(U(m,R(X)),R(X))));
}
static Symbol word_idempotent(DefinitionState *s) {
  Operations o=operations(s);Symbol n=require_to_color_word(s);
  return E(EQ(U(n,U(n,R(X))),U(n,R(X))));
}
static Symbol trace_idempotent(DefinitionState *s) {
  Operations o=operations(s);Symbol n=require_to_trace(s);
  return E(EQ(U(n,U(n,R(X))),U(n,R(X))));
}
static Symbol interior_support(DefinitionState*s){
 Operations o=operations(s);Symbol check=require_diagram_interior_check(s),row=require_diagram_edge_check(s),len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s);
 const DefinitionExpr *mask=P0(R(Y)),*bits=P1(R(Y)),*value=A(row,A(at,L(U(norm,R(X))),B),L(bits));
 return E(EQ(EQ(AND(mask,A(check,R(X),bits)),mask),AI(IN(B,L(U(len,R(X)))),EQ(AND(L(mask),value),L(mask)))));
}
static Symbol vanishing_fold(DefinitionState*s,Symbol op,Symbol row){
 Operations o=operations(s);Symbol len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s);
 const DefinitionExpr *mask=P0(R(Y)),*bits=P1(R(Y)),*value=A(row,A(at,L(U(norm,R(X))),B),L(bits));
 return E(EQ(EQ(AND(mask,A(op,R(X),bits)),ZERO),AI(IN(B,L(U(len,R(X)))),EQ(AND(L(mask),value),ZERO))));
}
static Symbol vanishing_folds(DefinitionState*s){
 Operations o=operations(s);Symbol result=vanishing_fold(s,require_diagram_boundary_collision(s),require_diagram_collision_row(s));
 for(unsigned c=0;c<4;++c){Symbol next=vanishing_fold(s,require_diagram_neighbor_color(s,c),require_diagram_color_test(s,c));result=E(AND(R(result),R(next)));}return result;
}
static Symbol boolean_support_or_zero_statement(DefinitionState*s){
 Operations o=operations(s);return E(EQ(EQ(AND(V0,OR(V1,R(Y))),ZERO),AND(EQ(AND(V0,V1),ZERO),EQ(AND(V0,R(Y)),ZERO))));
}
static Symbol boolean_support_and_statement(DefinitionState*s){
 Operations o=operations(s);return E(EQ(EQ(AND(V0,AND(V1,R(Y))),V0),AND(EQ(AND(V0,V1),V0),EQ(AND(V0,R(Y)),V0))));
}
static Symbol boolean_support_not_statement(DefinitionState*s){
 Operations o=operations(s);const DefinitionExpr*part=AND(R(X),R(Y)),*decides=OR(EQ(part,ZERO),EQ(part,R(X))),*neg=AND(R(X),NOT(R(Y)));
 return E(IMP(AND(NOT(EQ(R(X),ZERO)),decides),AND(OR(EQ(neg,ZERO),EQ(neg,R(X))),EQ(EQ(neg,R(X)),NOT(EQ(part,R(X)))))));
}
static Symbol boolean_support_rounded_statement(DefinitionState*s){
 Operations o=operations(s);Symbol round=definition_symbol(s,"ite.RoundBool");return E(IMP(AND(NOT(EQ(R(X),ZERO)),EQ(R(Y),U(round,R(Y)))),EQ(EQ(AND(R(X),R(Y)),R(X)),R(Y))));
}
static Symbol finite_boolean_support(DefinitionState*s){
 Operations o=operations(s);Symbol finite=require_finite(s),support=require_boolean_support(s);
 return E(IMP(AND(U(finite,R(X)),NOT(EQ(R(Y),ZERO))),EA(A(support,L(R(X)),B),EQ(AND(B,L(R(Y))),B))));
}
static Symbol decoded_codecs(DefinitionState*s) {
 Operations o=operations(s);Symbol result=o.one,round=definition_symbol(s,"ite.RoundBool"),decode=require_diagram_code_color(s);
 for(unsigned c=0;c<4;++c){Symbol mask=require_diagram_color_test(s,c),d=four_color_digit(s,c);result=E(AND(R(result),EQ(U(round,A(mask,R(X),R(Y))),EQ(A(decode,R(X),R(Y)),R(d)))));}
 return result;
}
static Symbol rounded_codecs(DefinitionState*s){
 Operations o=operations(s);Symbol result=o.one,round=definition_symbol(s,"ite.RoundBool"),decode=require_diagram_code_color(s),bit=require_diagram_bit_at(s);
 const DefinitionExpr*lo=A(bit,V0,R(Y)),*hi=A(bit,V1,R(Y)),*g=AND(EQ(lo,U(round,lo)),EQ(hi,U(round,hi)));
 for(unsigned c=0;c<4;++c){Symbol mask=require_diagram_color_test(s,c),d=four_color_digit(s,c);result=E(AND(R(result),IMP(g,EQ(A(mask,R(X),R(Y)),EQ(A(decode,R(X),R(Y)),R(d))))));}
 return result;
}
static Symbol support_codecs(DefinitionState*s){
 Operations o=operations(s);Symbol result=o.one,at=require_diagram_bit_at(s),decoded=require_diagram_support_color(s);
 const DefinitionExpr *m=P0(R(Y)),*bits=P1(R(Y)),*lo=A(at,V0,bits),*hi=A(at,V1,bits),
  *guard=AND(NOT(EQ(m,ZERO)),AND(OR(EQ(AND(m,lo),ZERO),EQ(AND(m,lo),m)),OR(EQ(AND(m,hi),ZERO),EQ(AND(m,hi),m))));
 for(unsigned c=0;c<4;++c){Symbol mask=require_diagram_color_test(s,c),d=four_color_digit(s,c);result=E(AND(R(result),IMP(guard,EQ(EQ(AND(m,A(mask,R(X),bits)),m),EQ(A(decoded,R(X),R(Y)),R(d))))));}return result;
}
static Symbol support_edge(DefinitionState*s){
 Operations o=operations(s);Symbol at=require_diagram_bit_at(s),check=require_diagram_edge_check(s),decoded=require_diagram_support_color(s);
 const DefinitionExpr *m=P0(R(Y)),*bits=P1(R(Y));Symbol guards[2];
 for(unsigned k=0;k<2;++k){const DefinitionExpr*path=k?V1:V0,*lo=A(at,P0(path),bits),*hi=A(at,P1(path),bits);guards[k]=E(AND(NOT(EQ(m,ZERO)),AND(OR(EQ(AND(m,lo),ZERO),EQ(AND(m,lo),m)),OR(EQ(AND(m,hi),ZERO),EQ(AND(m,hi),m)))));}
 return E(IMP(AND(R(guards[0]),AND(R(guards[1]),EQ(AND(m,A(check,R(X),bits)),m))),NOT(EQ(A(decoded,V0,R(Y)),A(decoded,V1,R(Y))))));
}
static Symbol support_disjoint(DefinitionState*s){
 Operations o=operations(s);Symbol at=require_diagram_bit_at(s),decoded=require_diagram_support_color(s),zero=o.one,guards[2];const DefinitionExpr*m=P0(R(Y)),*bits=P1(R(Y));
 for(unsigned k=0;k<2;++k){const DefinitionExpr*path=k?V1:V0,*data=k?P1(bits):P0(bits),*lo=A(at,P0(path),data),*hi=A(at,P1(path),data);guards[k]=E(AND(NOT(EQ(m,ZERO)),AND(OR(EQ(AND(m,lo),ZERO),EQ(AND(m,lo),m)),OR(EQ(AND(m,hi),ZERO),EQ(AND(m,hi),m)))));}
 for(unsigned c=0;c<4;++c){Symbol mask=require_diagram_color_test(s,c);zero=E(AND(R(zero),EQ(AND(m,AND(A(mask,V0,P0(bits)),A(mask,V1,P1(bits)))),ZERO)));}
 return E(IMP(AND(R(guards[0]),AND(R(guards[1]),R(zero))),NOT(EQ(A(decoded,V0,PAIR(m,P0(bits))),A(decoded,V1,PAIR(m,P1(bits)))))));
}
static Symbol support_boundary(DefinitionState*s){
 Operations o=operations(s);Symbol at=require_diagram_bit_at(s),round=definition_symbol(s,"ite.RoundBool"),support=require_diagram_support_color(s),decode=require_diagram_code_color(s);
 const DefinitionExpr *m=P0(R(Y)),*bits=P1(R(Y)),*lo=A(at,V0,bits),*hi=A(at,V1,bits);
 return E(IMP(AND(NOT(EQ(m,ZERO)),AND(EQ(lo,U(round,lo)),EQ(hi,U(round,hi)))),EQ(A(support,R(X),R(Y)),A(decode,R(X),bits))));
}
static Symbol vertices_finite(DefinitionState*s){Operations o=operations(s);return E(U(require_finite(s),U(require_diagram_code_vertices(s),R(X))));}
static Symbol support_exists(DefinitionState*s){
 Operations o=operations(s);Symbol values=require_diagram_support_values(s),support=require_boolean_support(s);const DefinitionExpr*m=P0(R(Y)),*bits=P1(R(Y));
 return E(IMP(NOT(EQ(m,ZERO)),EA(A(support,L(A(values,R(X),bits)),B),EQ(AND(B,L(m)),B))));
}
static Symbol support_vertex(DefinitionState*s){
 Operations o=operations(s);Symbol at=require_diagram_bit_at(s),vertices=require_diagram_code_vertices(s),values=require_diagram_support_values(s),support=require_boolean_support(s);
 const DefinitionExpr *m=P0(R(Y)),*bits=P0(P1(R(Y))),*v=P1(P1(R(Y))),*data=ITE(P0(v),P1(bits),P0(bits));Symbol decisions[2];
 for(unsigned k=0;k<2;++k){const DefinitionExpr*value=A(at,k?P1(P1(v)):P0(P1(v)),data),*part=AND(m,value);decisions[k]=E(OR(EQ(part,ZERO),EQ(part,m)));}
 return E(IMP(AND(A(support,A(values,R(X),bits),m),IN(v,U(vertices,R(X)))),AND(NOT(EQ(m,ZERO)),AND(R(decisions[0]),R(decisions[1])))));
}
static Symbol upair_color_transport(DefinitionState*s){
 Operations o=operations(s);Symbol at=require_graph_apply(s),pair=definition_symbol(s,"set.Upair");const DefinitionExpr*a=P0(V0),*b=P1(V0),*u=P0(V1),*v=P1(V1);
 return E(IMP(AND(EQ(A(pair,a,b),A(pair,u,v)),NOT(EQ(A(at,R(Y),a),A(at,R(Y),b)))),NOT(EQ(A(at,R(Y),u),A(at,R(Y),v)))));
}
static Symbol support_function(DefinitionState*s){
 Operations o=operations(s);Symbol fn=require_function(s),dom=require_function_domain(s),range=require_function_image(s),color=require_diagram_support_coloring(s),vertices=require_diagram_code_vertices(s),four=require_four_colors(s);const DefinitionExpr*f=A(color,R(X),R(Y));
 return E(AND(U(fn,f),AND(EQ(U(dom,f),U(vertices,R(X))),SUBSET(U(range,f),R(four)))));
}
static Symbol support_interior(DefinitionState*s){
 Operations o=operations(s);Symbol valid=require_diagram_code_valid(s),support=require_boolean_support(s),values=require_diagram_support_values(s),check=require_diagram_interior_check(s),edges=require_diagram_code_interior_edges(s),color=require_diagram_support_coloring(s),at=require_graph_apply(s),up=definition_symbol(s,"set.Upair");
 const DefinitionExpr*m=P0(R(Y)),*bits=P1(R(Y)),*f=A(color,R(X),R(Y)),*a=P0(B),*b=P1(B);
 return E(IMP(AND(U(valid,R(X)),AND(A(support,A(values,R(X),bits),m),EQ(AND(m,A(check,V0,P0(bits))),m))),AI(IN(A(up,a,b),L(U(edges,R(X)))),NOT(EQ(A(at,L(f),a),A(at,L(f),b))))));
}
static Symbol support_cross(DefinitionState*s){
 Operations o=operations(s);Symbol valid=require_diagram_code_valid(s),support=require_boolean_support(s),values=require_diagram_support_values(s),check=require_diagram_boundary_collision(s),edges=require_diagram_code_cross_edges(s),color=require_diagram_support_coloring(s),at=require_graph_apply(s),up=definition_symbol(s,"set.Upair");
 const DefinitionExpr*m=P0(R(Y)),*bits=P1(R(Y)),*f=A(color,R(X),R(Y)),*a=P0(B),*b=P1(B);
 return E(IMP(AND(U(valid,R(X)),AND(A(support,A(values,R(X),bits),m),EQ(AND(m,A(check,P0(V1),bits)),ZERO))),AI(IN(A(up,a,b),L(U(edges,R(X)))),NOT(EQ(A(at,L(f),a),A(at,L(f),b))))));
}
static Symbol boundary_words(DefinitionState*s){
 Operations o=operations(s);Symbol ring=require_diagram_code_ring(s),boundary=require_diagram_code_boundary(s),len=require_list_length(s),list=require_is_list(s),word=require_is_color_word(s);const DefinitionExpr*r=U(ring,R(X)),*b=A(boundary,R(X),R(Y)),*n=U(len,P0(V1));
 return E(AND(U(list,r),AND(U(word,b),AND(EQ(U(len,r),n),EQ(U(len,b),n)))));
}
static Symbol boundary_agreement_empty(DefinitionState *s){
  Operations o=operations(s);
  return E(A(require_boundary_color_check(s),ZERO,R(X)));
}
static Symbol boundary_agreement_cons(DefinitionState *s){
  Operations o=operations(s);
  Symbol check=require_boundary_color_check(s),row=require_boundary_color_row(s),cons=require_list_cons(s);
  const DefinitionExpr *h=V0,*t=V1,*given=R(Y);
  return E(EQ(A(check,A(cons,h,t),given),AND(A(row,P0(h),given),A(check,t,given))));
}
static Symbol boundary_color_transport(DefinitionState *s){return require_boundary_color_transport(s);}
static Symbol color_xor_diagonal(DefinitionState*s){Operations o=operations(s);return E(EQ(A(require_four_color_xor(s),R(X),R(X)),ZERO));}
static Symbol color_reconstruction(DefinitionState*s){Operations o=operations(s);return E(EQ(A(require_color_from_bits(s),U(require_color_low(s),R(X)),U(require_color_high(s),R(X))),U(require_to_four_color(s),R(X))));}
static Symbol color_xor_bits(DefinitionState*s){Operations o=operations(s);Symbol op=require_four_color_xor(s),bx=require_xor(s),lo=require_color_low(s),hi=require_color_high(s);const DefinitionExpr*v=A(op,R(X),R(Y));return E(AND(EQ(U(lo,v),A(bx,U(lo,R(X)),U(lo,R(Y)))),EQ(U(hi,v),A(bx,U(hi,R(X)),U(hi,R(Y))))));}
static Symbol color_xor_cancel(DefinitionState*s){Operations o=operations(s);Symbol op=require_four_color_xor(s);return E(EQ(A(op,R(X),A(op,R(X),R(Y))),U(require_to_four_color(s),R(Y))));}
static Symbol color_xor_commutative(DefinitionState*s){Operations o=operations(s);Symbol op=require_four_color_xor(s);return E(EQ(R(op),A(op,R(Y),R(X))));}
static Symbol color_xor_associative(DefinitionState*s){Operations o=operations(s);Symbol op=require_four_color_xor(s);return E(EQ(A(op,A(op,V0,V1),R(Y)),A(op,V0,A(op,V1,R(Y)))));}
static Symbol color_xor_zero(DefinitionState*s){Operations o=operations(s);return E(EQ(A(require_four_color_xor(s),R(X),ZERO),U(require_to_four_color(s),R(X))));}
static Symbol xor_prefix_zero(DefinitionState*s){Operations o=operations(s);return E(EQ(A(require_color_xor_prefix(s),ZERO,R(Y)),ZERO));}
static Symbol trace_xor_empty(DefinitionState*s){Operations o=operations(s);return E(EQ(U(require_color_trace_xor(s),ZERO),ZERO));}
static Symbol trace_xor_cons(DefinitionState*s){Operations o=operations(s);Symbol op=require_color_trace_xor(s);return E(EQ(U(op,A(require_list_cons(s),R(X),R(Y))),A(require_four_color_xor(s),R(X),U(op,R(Y)))));}
static Symbol trace_xor_closed(DefinitionState*s){Operations o=operations(s);Symbol op=require_color_trace_xor(s);return E(EQ(U(require_to_four_color(s),R(op)),R(op)));}
static Symbol active_count_empty(DefinitionState*s){Operations o=operations(s);return E(EQ(A(require_color_active_count(s),ZERO,R(Y)),ZERO));}
static Symbol active_count_cons(DefinitionState*s){Operations o=operations(s);Symbol op=require_color_active_count(s);const DefinitionExpr*old=A(op,V1,R(Y));return E(EQ(A(op,A(require_list_cons(s),V0,V1),R(Y)),ITE(NOT(EQ(V0,R(Y))),U(require_natural_successor(s),old),old)));}
static Symbol count_zero_length(DefinitionState*s){Operations o=operations(s);Symbol len=require_list_length(s);const DefinitionExpr*y=R(Y),*d=P0(y),*x=P0(P1(y)),*r=P1(P1(y));return E(EQ(A(require_color_counted_trace(s),R(X),PAIR(d,PAIR(x,PAIR(ZERO,r)))),AND(EQ(U(len,R(X)),ZERO),AND(EQ(ZERO,U(len,r)),EQ(ZERO,x)))));}
static Symbol count_zero_ticks(DefinitionState*s){
 Operations o=operations(s);Symbol result=o.one,cons=require_list_cons(s),len=require_list_length(s);
 for(unsigned d=1;d<4;++d)for(unsigned x=0;x<4;++x)for(unsigned form=0;form<2;++form){
  Symbol r=form?E(A(cons,ZERO,R(Y))):o.zero,value=(!form&&!x)?E(EQ(U(len,V0),ZERO)):o.zero,
   lhs=E(A(require_color_parameterized_count(s,d,x),V0,PAIR(ZERO,R(r))));
  result=E(AND(R(result),EQ(R(lhs),R(value))));
 }return result;
}
static Symbol trace_xor_normalized(DefinitionState*s){Operations o=operations(s);Symbol op=require_color_trace_xor(s);return E(EQ(U(op,U(require_to_list(s),R(X))),R(op)));}
static Symbol trace_support_cons(DefinitionState*s){Operations o=operations(s);Symbol norm=require_to_list(s),image=require_function_image(s),nz=require_nonzero_colors(s);return E(EQ(SUBSET(U(image,U(norm,A(require_list_cons(s),R(X),R(Y)))),R(nz)),AND(IN(R(X),R(nz)),SUBSET(U(image,U(norm,R(Y))),R(nz)))));}
static Symbol xor_target(DefinitionState*s){Operations o=operations(s);Symbol op=require_four_color_xor(s),norm=require_to_four_color(s);return E(IMP(AND(EQ(U(norm,V1),V1),EQ(U(norm,R(Y)),R(Y))),EQ(EQ(A(op,V0,V1),R(Y)),EQ(V1,A(op,V0,R(Y))))));}
static Symbol count_cons_components(DefinitionState*s){
 Operations o=operations(s);Symbol len=require_list_length(s),next=require_natural_successor(s),active=require_color_active_count(s),norm=require_to_list(s),image=require_function_image(s),nz=require_nonzero_colors(s),xo=require_color_trace_xor(s),add=require_four_color_xor(s);
 const DefinitionExpr *data=R(Y),*d=P0(data),*parts=P1(data),*ticks=P1(parts),*count=A(active,V1,d);
 return E(EQ(A(require_color_counted_trace(s),A(require_list_cons(s),V0,V1),data),
  AND(IN(V0,R(nz)),AND(SUBSET(U(image,U(norm,V1)),R(nz)),AND(EQ(U(next,U(len,V1)),U(len,P0(ticks))),
  AND(EQ(ITE(NOT(EQ(V0,d)),U(next,count),count),U(len,P1(ticks))),EQ(A(add,V0,U(xo,V1)),P0(parts))))))));
}
static Symbol count_fixed_heads(DefinitionState*s){
 Operations o=operations(s);Symbol result=o.one,cons=require_list_cons(s),succ=require_successor(s),digits[4]={o.zero,o.one,0,0};
 digits[2]=definition_unary(s,succ,o.one);digits[3]=definition_unary(s,succ,digits[2]);
 for(unsigned d=1;d<4;++d)for(unsigned x=0;x<4;++x)for(unsigned c=1;c<4;++c)for(unsigned a=0;a<2;++a){
  Symbol ticks=a?E(A(cons,ZERO,P1(R(Y)))):o.zero;
  Symbol lhs=E(A(require_color_parameterized_count(s,d,x),A(cons,R(digits[c]),R(X)),PAIR(A(cons,ZERO,P0(R(Y))),R(ticks)))),rhs=o.zero;
  if(c==d||a){Symbol rest=c==d?ticks:E(P1(R(Y)));rhs=E(A(require_color_parameterized_count(s,d,x^c),R(X),PAIR(P0(R(Y)),R(rest))));}
  result=E(AND(R(result),EQ(R(lhs),R(rhs))));
 }return result;
}
static Symbol count_positive(DefinitionState*s){
 Operations o=operations(s);Symbol op=require_color_counted_trace(s),cons=require_list_cons(s),tail=require_list_tail(s),len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),succ=require_successor(s),digits[4]={o.zero,o.one,0,0};
 digits[2]=definition_unary(s,succ,o.one);digits[3]=definition_unary(s,succ,digits[2]);
 const DefinitionExpr *y=R(Y),*parts=P1(y),*ticks=P1(parts);
 Symbol data=E(PAIR(P0(y),PAIR(P0(parts),PAIR(A(cons,ZERO,P0(ticks)),P1(ticks))))),branches[3];
 for(unsigned c=1;c<4;++c)branches[c-1]=E(AND(AND(NOT(EQ(U(len,R(X)),ZERO)),EQ(A(at,U(norm,R(X)),ZERO),R(digits[c]))),A(op,A(cons,R(digits[c]),U(tail,R(X))),R(data))));
 return E(EQ(A(op,R(X),R(data)),OR(R(branches[0]),OR(R(branches[1]),R(branches[2])))));
}
static Symbol count_positive_ticks(DefinitionState*s){
 Operations o=operations(s);Symbol result=o.one,cons=require_list_cons(s),succ=require_successor(s),tail=require_list_tail(s),len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),digits[4]={o.zero,o.one,0,0};
 digits[2]=definition_unary(s,succ,o.one);digits[3]=definition_unary(s,succ,digits[2]);
 for(unsigned d=1;d<4;++d)for(unsigned x=0;x<4;++x)for(unsigned form=2;form<4;++form){
  Symbol r=form&1?E(A(cons,ZERO,R(Y))):o.zero,value=o.zero;
  for(unsigned c=3;c>0;--c){if(c!=d&&!(form&1))continue;
   Symbol remaining=c==d?r:Y,branch=E(AND(AND(NOT(EQ(U(len,V0),ZERO)),EQ(A(at,U(norm,V0),ZERO),R(digits[c]))),A(require_color_parameterized_count(s,d,x^c),U(tail,V0),PAIR(V1,R(remaining)))));
   value=value==o.zero?branch:E(OR(R(branch),R(value)));
  }
  result=E(AND(R(result),EQ(A(require_color_parameterized_count(s,d,x),V0,PAIR(A(cons,ZERO,V1),R(r))),R(value))));
 }return result;
}
static Symbol xor_prefix_head(DefinitionState*s){
 Operations o=operations(s);Symbol fold=require_color_xor_prefix(s),succ=require_successor(s),let=definition_symbol(s,"context.Let"),
  comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s),xo=require_four_color_xor(s);
 const DefinitionExpr *shift=A(let,U(succ,B),A(comp,R(Y),U(keep,R(tail))));
 return E(IMP(U(require_natural(s),R(X)),EQ(A(fold,U(succ,R(X)),R(Y)),A(xo,A(let,ZERO,R(Y)),A(fold,R(X),shift)))));
}
static Symbol deterministic_step_law(DefinitionState*s){Operations o=operations(s);Symbol embed=require_diagram_deterministic_embed(s),step=require_diagram_deterministic_step(s),weighted=require_diagram_weighted_step(s);return E(EQ(A(weighted,R(X),U(embed,R(Y))),U(embed,A(step,R(X),R(Y)))));}
static Symbol deterministic_run_law(DefinitionState*s){Operations o=operations(s);Symbol embed=require_diagram_deterministic_embed(s),run=require_diagram_deterministic_run(s),weighted=require_diagram_weighted_run(s);return E(EQ(A(weighted,R(X),U(embed,R(Y))),U(embed,A(run,R(X),R(Y)))));}
static Symbol deterministic_scan_law(DefinitionState*s){Operations o=operations(s);Symbol embed=require_diagram_deterministic_embed(s),run=require_diagram_deterministic_run(s),accept=require_diagram_deterministic_accept(s),scan=require_diagram_weighted_scan(s);return E(EQ(A(scan,R(X),U(embed,R(Y))),U(accept,A(run,R(X),R(Y)))));}
static Symbol color_scan_empty_law(DefinitionState*s){Operations o=operations(s);return E(EQ(A(require_diagram_color_scan(s),ZERO,R(X)),AND(EQ(U(require_list_length(s),P0(R(X))),ZERO),EQ(U(require_to_four_color(s),P1(R(X))),ZERO))));}
static Symbol color_scan_cons_law(DefinitionState*s){
 Operations o=operations(s);Symbol op=require_diagram_color_scan(s),cons=require_list_cons(s),len=require_list_length(s),normal=require_to_four_color(s),at=require_graph_apply(s),tail=require_list_tail(s),xor=require_four_color_xor(s),w[4],letters[3];
 const DefinitionExpr*trace=P0(R(Y)),*color=U(normal,P1(R(Y))),*head=A(at,U(require_to_list(s),trace),ZERO);
 for(unsigned i=0;i<4;++i){Symbol d=four_color_digit(s,i);const DefinitionExpr*pair=i&2?P1(P0(R(X))):P0(P0(R(X))),*weight=i&1?P1(pair):P0(pair);w[i]=E(AND(EQ(color,R(d)),weight));if(i)letters[i-1]=E(EQ(head,R(d)));}
 const DefinitionExpr*q=AND(NOT(EQ(U(len,trace),ZERO)),OR(R(letters[0]),OR(R(letters[1]),R(letters[2])))),*weight=OR(R(w[0]),OR(R(w[1]),OR(R(w[2]),R(w[3]))));
 return E(EQ(A(op,A(cons,P0(R(X)),P1(R(X))),R(Y)),AND(AND(q,weight),A(op,P1(R(X)),PAIR(U(tail,trace),A(xor,color,head))))));
}
static Symbol trace_word_proper(DefinitionState*s){
 Operations o=operations(s);Symbol word=require_is_color_word(s),trace=require_color_trace(s),space=require_trace_space(s),len=require_list_length(s),at=require_graph_apply(s),succ=require_natural_successor(s);const DefinitionExpr*n=U(len,R(X)),*k=U(succ,R(Y)),*next=ITE(EQ(k,n),ZERO,k);
 return E(IMP(AND(U(word,R(X)),AND(IN(U(trace,R(X)),U(space,n)),IN(R(Y),n))),NOT(EQ(A(at,R(X),R(Y)),A(at,R(X),next)))));
}
static Symbol path_shape(DefinitionState*s){Operations o=operations(s);const DefinitionExpr*p=A(require_color_path_trace(s),R(X),R(Y));Symbol len=require_list_length(s);return E(AND(U(require_is_list(s),p),EQ(U(len,p),U(len,R(X)))));}
static Symbol color_path_empty(DefinitionState*s){Operations o=operations(s);return E(EQ(A(require_color_path_trace(s),ZERO,R(X)),ZERO));}
static Symbol color_path_cons(DefinitionState*s){Operations o=operations(s);Symbol op=require_color_path_trace(s),cons=require_list_cons(s),xor=require_four_color_xor(s),head=require_list_head_or(s);return E(EQ(A(op,A(cons,P0(R(X)),P1(R(X))),R(Y)),A(cons,A(xor,P0(R(X)),A(head,P1(R(X)),R(Y))),A(op,P1(R(X)),R(Y)))));}
static Symbol color_path_trace_xor(DefinitionState *s){
  Operations o=operations(s);Symbol list=require_is_list(s),path=require_color_path_trace(s),
    fold=require_color_trace_xor(s),head=require_list_head_or(s),xor=require_four_color_xor(s);
  const DefinitionExpr *w=R(X),*end=R(Y);
  return E(IMP(U(list,w),EQ(U(fold,A(path,w,end)),A(xor,A(head,w,end),end))));
}
static Symbol color_trace_xor_zero(DefinitionState *s){
  Operations o=operations(s);Symbol type=require_is_color_word(s),trace=require_color_trace(s),fold=require_color_trace_xor(s);
  return E(IMP(U(type,R(X)),EQ(U(fold,U(trace,R(X))),ZERO)));
}
static Symbol color_path_cyclic(DefinitionState*s){Operations o=operations(s);return E(IMP(U(require_is_color_word(s),R(X)),EQ(A(require_color_path_trace(s),R(X),A(require_list_head_or(s),R(X),ZERO)),U(require_color_trace(s),R(X)))));}
static Symbol color_incoming_shape(DefinitionState *s){
  Operations o=operations(s);Symbol len=require_list_length(s);
  const DefinitionExpr *incoming=A(require_color_incoming_from(s),R(X),R(Y));
  return E(AND(U(require_is_list(s),incoming),EQ(U(len,incoming),U(len,R(X)))));
}
static Symbol color_incoming_cons(DefinitionState *s){
  Operations o=operations(s);Symbol op=require_color_incoming_from(s),cons=require_list_cons(s),xor=require_four_color_xor(s);
  return E(EQ(A(op,A(cons,V0,V1),R(Y)),A(cons,A(xor,R(Y),V0),A(op,V1,V0))));
}
static Symbol color_incoming_empty(DefinitionState *s){
  Operations o=operations(s);
  return E(EQ(A(require_color_incoming_from(s),ZERO,R(X)),ZERO));
}
static Symbol color_incoming_forward(DefinitionState *s){
  Operations o=operations(s);Symbol word=require_is_color_word(s),incoming=require_color_incoming_trace(s),
    rotate=require_list_rotate_once(s),trace=require_color_trace(s);
  return E(IMP(U(word,R(X)),EQ(U(rotate,U(incoming,R(X))),U(trace,R(X)))));
}
static Symbol color_incoming_last(DefinitionState *s){
  Operations o=operations(s);Symbol from=require_color_incoming_from(s),last=require_list_last_or(s);
  return E(EQ(A(from,R(X),A(last,R(X),R(Y))),U(require_color_incoming_trace(s),R(X))));
}
static Symbol color_member(DefinitionState*s){Operations o=operations(s);return E(IN(U(require_to_four_color(s),R(X)),R(require_four_colors(s))));}
static Symbol color_word_empty(DefinitionState*s){Operations o=operations(s);return E(U(require_is_color_word(s),ZERO));}
static Symbol color_word_cons(DefinitionState*s){Operations o=operations(s);Symbol word=require_is_color_word(s);return E(IMP(U(word,R(Y)),U(word,A(require_list_cons(s),U(require_to_four_color(s),R(X)),R(Y)))));}
static Symbol weighted_word_empty(DefinitionState*s){Operations o=operations(s);return E(A(require_diagram_weighted_word(s),ZERO,PAIR(ZERO,R(X))));}
static Symbol scan_witness(DefinitionState*s){Operations o=operations(s);return E(A(require_diagram_scan_claim(s),R(X),R(Y)));}
static Symbol weight_rows_shape(DefinitionState*s,unsigned kind){
 Operations o=operations(s);Symbol op=kind?require_diagram_observation_weights(s):require_diagram_compatibility_weights(s),len=require_list_length(s),valid=require_is_list(s);
 const DefinitionExpr*r=A(op,R(X),R(Y));return E(AND(U(valid,r),EQ(U(len,r),U(len,R(X)))));
}
static Symbol compatibility_weights_shape(DefinitionState*s){return weight_rows_shape(s,0);}
static Symbol observation_weights_shape(DefinitionState*s){return weight_rows_shape(s,1);}
static Symbol weight_rows_value(DefinitionState*s,unsigned kind){
 Operations o=operations(s);Symbol op=kind?require_diagram_observation_weights(s):require_diagram_compatibility_weights(s),len=require_list_length(s),at=require_graph_apply(s),norm=require_to_list(s),w[4];
 const DefinitionExpr*row=A(at,U(norm,V0),V1);
 Symbol digits[4]={o.zero,o.one,0,0};
 if(kind){Symbol succ=require_successor(s);digits[2]=definition_unary(s,succ,o.one);digits[3]=definition_unary(s,succ,digits[2]);}
 for(unsigned c=0;c<4;++c){
  if(!kind)w[c]=E(NOT(A(require_diagram_neighbor_color(s,c),P1(row),R(Y))));
  else {Symbol pal=E(c&1?P1(c&2?P1(P0(R(Y))):P0(P0(R(Y)))):P0(c&2?P1(P0(R(Y))):P0(P0(R(Y))))),sum=o.zero;
   for(unsigned k=4;k-->0;)sum=E(OR(AND(EQ(R(pal),R(digits[k])),A(require_diagram_color_test(s,k),P0(row),P0(P1(R(Y))))),R(sum)));
   w[c]=E(AND(P1(P1(R(Y))),R(sum)));
  }
 }
 return E(IMP(IN(V1,U(len,V0)),EQ(A(at,A(op,V0,R(Y)),V1),PAIR(PAIR(R(w[0]),R(w[1])),PAIR(R(w[2]),R(w[3]))))));
}
static Symbol compatibility_weights_value(DefinitionState*s){return weight_rows_value(s,0);}
static Symbol observation_weights_value(DefinitionState*s){return weight_rows_value(s,1);}
static Symbol compatibility_scalar(DefinitionState*s){
 Operations o=operations(s);Symbol compat=require_diagram_seed_compatibility(s,0),scan=require_diagram_color_scan(s),weights=require_diagram_compatibility_weights(s);
 return E(EQ(A(compat,R(X),R(Y)),A(scan,A(weights,R(X),P0(R(Y))),PAIR(P1(R(Y)),ZERO))));
}
static Symbol compatibility_witness(DefinitionState*s){
 Operations o=operations(s);Symbol compat=require_diagram_seed_compatibility(s,0),weights=require_diagram_compatibility_weights(s),word=require_diagram_weighted_word(s),trace=require_color_trace(s),normal=require_to_list(s),range=require_function_image(s),nz=require_nonzero_colors(s);
 const DefinitionExpr*a=P0(R(Y)),*t=P0(P1(R(Y))),*m=P1(P1(R(Y))),*rows=A(weights,R(X),a);
 return E(IMP(AND(NOT(EQ(m,ZERO)),EQ(AND(m,A(compat,R(X),PAIR(a,t))),m)),
  EA(A(word,L(rows),PAIR(B,L(m))),AND(EQ(U(trace,B),L(U(normal,t))),L(SUBSET(U(range,U(normal,t)),R(nz)))))));
}
static Symbol observation_zero(DefinitionState*s,Symbol runtime,Symbol trace){
 Operations o=operations(s);Symbol observe=require_diagram_observer(s);const DefinitionExpr*r=R(runtime);
 return E(A(observe,R(X),PAIR(PAIR(P0(r),PAIR(PAIR(ONE,ZERO),PAIR(ZERO,ZERO))),PAIR(P0(P1(r)),PAIR(P1(P1(r)),R(trace))))));
}
static Symbol observation_scalar(DefinitionState*s){
 Operations o=operations(s);Symbol weights=require_diagram_observation_weights(s),scan=require_diagram_color_scan(s);
 Symbol runtime=E(P0(R(Y))),trace=E(P1(R(Y))),value=observation_zero(s,runtime,trace);
 return E(EQ(R(value),A(scan,A(weights,R(X),R(runtime)),PAIR(R(trace),ZERO))));
}
static Symbol observation_witness(DefinitionState*s){
 Operations o=operations(s);Symbol weights=require_diagram_observation_weights(s),word=require_diagram_weighted_word(s),trace=require_color_trace(s),normal=require_to_list(s),range=require_function_image(s),nz=require_nonzero_colors(s);
 Symbol runtime=E(P0(R(Y))),t=E(P0(P1(R(Y)))),value=observation_zero(s,runtime,t);
 const DefinitionExpr*m=P1(P1(R(Y))),*rows=A(weights,R(X),R(runtime));
 return E(IMP(AND(NOT(EQ(m,ZERO)),EQ(AND(m,R(value)),m)),
  EA(A(word,L(rows),PAIR(B,L(m))),AND(EQ(U(trace,B),L(U(normal,R(t)))),L(SUBSET(U(range,U(normal,R(t))),R(nz)))))));
}
static Symbol observation_guard(DefinitionState*s){
 Operations o=operations(s);Symbol cons=require_list_cons(s),observe=require_diagram_observer(s);
 const DefinitionExpr*value=A(observe,A(cons,V0,V1),PAIR(PAIR(P0(R(Y)),PAIR(PAIR(ONE,ZERO),PAIR(ZERO,ZERO))),P1(R(Y)))),*guard=P0(P1(P1(R(Y))));
 return E(EQ(value,AND(guard,value)));
}
static Symbol palette_tables(DefinitionState*s,bool affine){
 Operations o=operations(s);Symbol four=require_four_colors(s),xor=require_four_color_xor(s),result=o.one;
 for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)if(b!=a)for(unsigned c=0;c<4;++c)if(c!=a&&c!=b){
  unsigned p=a|(b<<2)|(c<<4)|((6-a-b-c)<<6),q=0;for(unsigned i=0;i<4;++i)q|=i<<(2*((p>>(2*i))&3));
  Symbol op=define_four_color_relabel(s,p),inv=define_four_color_relabel(s,q),fact;
  if(affine)fact=E(IMP(AND(IN(R(X),R(four)),IN(R(Y),R(four))),EQ(A(xor,U(op,R(X)),U(op,R(Y))),A(xor,U(op,ZERO),U(op,A(xor,R(X),R(Y)))))));
  else fact=E(IMP(IN(R(X),R(four)),EQ(U(inv,U(op,R(X))),R(X))));
  result=E(AND(R(result),R(fact)));
 }
 return result;
}
static Symbol palette_affine(DefinitionState*s){return palette_tables(s,true);}
static Symbol palette_inverse(DefinitionState*s){return palette_tables(s,false);}
static Symbol palette_valid(DefinitionState*s){
 Operations o=operations(s);Symbol result=o.one,perm=require_permutation_on(s),four=require_four_colors(s);
 for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)if(b!=a)for(unsigned c=0;c<4;++c)if(c!=a&&c!=b){unsigned p=a|(b<<2)|(c<<4)|((6-a-b-c)<<6);
  Symbol f=define_four_color_palette(s,p);result=E(AND(R(result),A(perm,R(four),R(f))));
 }
 return result;
}
static Symbol palette_trace(DefinitionState*s){
 Operations o=operations(s);Symbol result=o.one;
 for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)if(b!=a)for(unsigned c=0;c<4;++c)if(c!=a&&c!=b){unsigned p=a|(b<<2)|(c<<4)|((6-a-b-c)<<6);
  Symbol fact=define_color_palette_trace_claim(s,p);result=E(AND(R(result),R(fact)));
 }
 return result;
}
static Symbol observation_points(DefinitionState*s){
 Operations o=operations(s);Symbol result=o.one;
 for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)if(b!=a)for(unsigned c=0;c<4;++c)if(c!=a&&c!=b){unsigned p=a|(b<<2)|(c<<4)|((6-a-b-c)<<6);
  Symbol fact=define_diagram_observation_point_claim(s,p);result=E(AND(R(result),R(fact)));
 }
 return result;
}
static Symbol observation_traces(DefinitionState*s){
 Operations o=operations(s);Symbol result=o.one;
 for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)if(b!=a)for(unsigned c=0;c<4;++c)if(c!=a&&c!=b){unsigned p=a|(b<<2)|(c<<4)|((6-a-b-c)<<6);
  Symbol fact=define_diagram_observation_trace_claim(s,p);result=E(AND(R(result),R(fact)));
 }
 return result;
}
static Symbol observation_exclusions(DefinitionState*s){
 Operations o=operations(s);Symbol result=o.one;
 for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)if(b!=a)for(unsigned c=0;c<4;++c)if(c!=a&&c!=b){unsigned p=a|(b<<2)|(c<<4)|((6-a-b-c)<<6);
  Symbol fact=define_diagram_observation_excluded(s,p);result=E(AND(R(result),EQ(R(fact),ZERO)));
 }
 return result;
}
static Symbol word_coloring_function(DefinitionState*s){
 Operations o=operations(s);Symbol op=require_diagram_word_coloring(s),fn=require_function(s),domain=require_function_domain(s),range=require_function_image(s),vertices=require_diagram_code_vertices(s),colors=require_four_colors(s);
 const DefinitionExpr*f=A(op,R(X),R(Y));return E(AND(U(fn,f),AND(EQ(U(domain,f),U(vertices,R(X))),SUBSET(U(range,f),R(colors)))));
}
static Symbol word_coloring_boundary(DefinitionState*s){
 Operations o=operations(s);Symbol op=require_diagram_word_coloring(s),ring=require_diagram_code_ring(s),valid=require_diagram_code_valid(s),domain=require_function_domain(s),at=require_graph_apply(s),color=require_to_four_color(s);
 const DefinitionExpr*r=U(ring,R(X)),*i=P0(R(Y)),*input=P1(R(Y)),*w=P1(P1(input));
 return E(IMP(AND(U(valid,R(X)),IN(i,U(domain,r))),EQ(A(at,A(op,R(X),input),A(at,r,i)),U(color,A(at,w,i)))));
}
static Symbol word_coloring_interior_value(DefinitionState*s){
 Operations o=operations(s);Symbol op=require_diagram_word_coloring(s),old=require_diagram_support_coloring(s),vertices=require_diagram_code_vertices(s),at=require_graph_apply(s);
 const DefinitionExpr*input=P0(R(Y)),*v=P1(R(Y));
 return E(IMP(AND(IN(v,U(vertices,R(X))),EQ(P0(v),ZERO)),EQ(A(at,A(op,R(X),input),v),A(at,A(old,R(X),input),v))));
}
static Symbol word_coloring_interior(DefinitionState*s){
 Operations o=operations(s);Symbol op=require_diagram_word_coloring(s),valid=require_diagram_code_valid(s),support=require_boolean_support(s),values=require_diagram_support_values(s),check=require_diagram_interior_check(s),edges=require_diagram_code_interior_edges(s),at=require_graph_apply(s),upair=definition_symbol(s,"set.Upair");
 const DefinitionExpr*m=P0(R(Y)),*bits=P1(R(Y)),*f=A(op,R(X),R(Y)),*a=P0(B),*b=P1(B);
 return E(IMP(AND(U(valid,R(X)),AND(A(support,A(values,R(X),bits),m),EQ(AND(m,A(check,V0,P0(bits))),m))),AI(IN(A(upair,a,b),L(U(edges,R(X)))),NOT(EQ(A(at,L(f),a),A(at,L(f),b))))));
}
static Symbol compatible_neighbor(DefinitionState*s){
 Operations o=operations(s);Symbol bit=require_diagram_bit_at(s),weight=require_diagram_color_weight(s),color=require_to_four_color(s),decoded=require_diagram_support_color(s),normal=require_to_list(s),image=require_function_image(s),w[4];
 const DefinitionExpr*m=P0(R(Y)),*bits=P0(P1(R(Y))),*v=P1(P1(R(Y))),*lo=AND(m,A(bit,P0(v),bits)),*hi=AND(m,A(bit,P1(v),bits));
 const DefinitionExpr*support=AND(NOT(EQ(m,ZERO)),AND(OR(EQ(lo,ZERO),EQ(lo,m)),OR(EQ(hi,ZERO),EQ(hi,m))));
 for(unsigned c=0;c<4;++c)w[c]=E(NOT(A(require_diagram_neighbor_color(s,c),V0,bits)));
 const DefinitionExpr*row=PAIR(PAIR(R(w[0]),R(w[1])),PAIR(R(w[2]),R(w[3])));
 return E(IMP(AND(support,AND(IN(v,U(image,U(normal,V0))),EQ(AND(m,A(weight,row,V1)),m))),NOT(EQ(A(decoded,v,PAIR(m,bits)),U(color,V1)))));
}
static Symbol word_coloring_cross(DefinitionState*s){
 Operations o=operations(s);Symbol op=require_diagram_word_coloring(s),valid=require_diagram_code_valid(s),support=require_boolean_support(s),values=require_diagram_support_values(s),weights=require_diagram_compatibility_weights(s),weighted=require_diagram_weighted_word(s),edges=require_diagram_code_cross_edges(s),at=require_graph_apply(s),upair=definition_symbol(s,"set.Upair");
 const DefinitionExpr*m=P0(R(Y)),*bits=P1(R(Y)),*word=P1(bits),*rows=A(weights,P0(V1),P0(bits)),*f=A(op,R(X),R(Y)),*a=P0(B),*b=P1(B);
 return E(IMP(AND(U(valid,R(X)),AND(A(support,A(values,R(X),bits),m),A(weighted,rows,PAIR(word,m)))),AI(IN(A(upair,a,b),L(U(edges,R(X)))),NOT(EQ(A(at,L(f),a),A(at,L(f),b))))));
}
static Symbol word_trace_guard(DefinitionState*s){
 Operations o=operations(s);Symbol valid=require_diagram_code_valid(s),word=require_is_color_word(s),ring=require_diagram_code_ring(s),len=require_list_length(s);
 const DefinitionExpr*w=P1(P1(R(Y)));
 return E(AND(U(valid,R(X)),AND(U(word,w),EQ(U(len,U(ring,R(X))),U(len,w)))));
}
static Symbol word_coloring_boundary_edges(DefinitionState*s){
 Operations o=operations(s);Symbol guard=word_trace_guard(s),trace=require_color_trace(s),space=require_trace_space(s),len=require_list_length(s),edges=require_diagram_code_boundary_edges(s),at=require_graph_apply(s),coloring=require_diagram_word_coloring(s),upair=definition_symbol(s,"set.Upair");
 const DefinitionExpr*w=P1(P1(R(Y))),*f=A(coloring,R(X),R(Y)),*a=P0(B),*b=P1(B);
 return E(IMP(AND(R(guard),IN(U(trace,w),U(space,U(len,w)))),AI(IN(A(upair,a,b),L(U(edges,R(X)))),NOT(EQ(A(at,L(f),a),A(at,L(f),b))))));
}
static Symbol word_coloring_trace(DefinitionState*s){
 Operations o=operations(s);Symbol guard=word_trace_guard(s),trace=require_diagram_trace(s),decode=require_diagram_decode(s),coloring=require_diagram_word_coloring(s),colortrace=require_color_trace(s);
 return E(IMP(R(guard),EQ(A(trace,U(decode,R(X)),A(coloring,R(X),R(Y))),U(colortrace,P1(P1(R(Y)))))));
}
static Symbol word_coloring_guard(DefinitionState*s){
 Operations o=operations(s);Symbol valid=require_diagram_code_valid(s),support=require_boolean_support(s),values=require_diagram_support_values(s),check=require_diagram_interior_check(s),weights=require_diagram_compatibility_weights(s),weighted=require_diagram_weighted_word(s),trace=require_color_trace(s),space=require_trace_space(s),len=require_list_length(s);
 const DefinitionExpr*m=P0(R(Y)),*bits=P1(R(Y)),*w=P1(bits),*rows=A(weights,P0(V1),P0(bits));
 return E(AND(U(valid,R(X)),AND(A(support,A(values,R(X),bits),m),AND(EQ(AND(m,A(check,V0,P0(bits))),m),AND(A(weighted,rows,PAIR(w,m)),IN(U(trace,w),U(space,U(len,w))))))));
}
static Symbol word_coloring_proper(DefinitionState*s){
 Operations o=operations(s);Symbol guard=word_coloring_guard(s),op=require_four_coloring(s),graph=require_diagram_code_graph(s),coloring=require_diagram_word_coloring(s);
 return E(IMP(R(guard),A(op,U(graph,R(X)),A(coloring,R(X),R(Y)))));
}
static Symbol word_extension(DefinitionState*s){
 Operations o=operations(s);Symbol guard=word_coloring_guard(s),ext=require_diagram_extension_at_trace(s),good=require_diagram_code_good(s),decode=require_diagram_decode(s),trace=require_color_trace(s);
 const DefinitionExpr*t=U(trace,P1(P1(R(Y))));
 return E(IMP(R(guard),AND(A(ext,U(decode,R(X)),t),A(good,R(X),t))));
}
static Symbol seed_row_sound(DefinitionState*s){
 Operations o=operations(s);Symbol check=require_diagram_interior_check(s),compat=require_diagram_seed_compatibility(s,0),good=require_diagram_code_good(s);
 const DefinitionExpr*a=AND(A(check,V0,P0(R(Y))),A(compat,P0(V1),PAIR(P0(R(Y)),P1(R(Y)))));
 return E(EQ(a,AND(A(good,R(X),P1(R(Y))),a)));
}
static Symbol seed_sound(DefinitionState*s){
 Operations o=operations(s);Symbol seed=require_diagram_seed_evaluation(s),good=require_diagram_code_good(s);
 const DefinitionExpr*a=A(seed,R(X),R(Y));return E(EQ(a,AND(A(good,P0(R(Y)),P1(P1(R(Y)))),a)));
}
static Symbol model_semantic(DefinitionState*s){
 Operations o=operations(s);Symbol model=require_diagram_model_good(s),good=require_diagram_code_good(s);
 return E(EQ(A(model,R(X),R(Y)),A(good,V0,R(Y))));
}
static Symbol empty_observation(DefinitionState*s){
 Operations o=operations(s);Symbol good=require_diagram_model_good(s),bad=require_diagram_code_bad(s),observe=require_diagram_observation(s,228,0);
 const DefinitionExpr*code=PAIR(ZERO,PAIR(ZERO,ZERO));
 return E(EQ(AND(A(good,PAIR(code,ZERO),ZERO),AND(A(observe,ZERO,PAIR(R(X),PAIR(A(bad,code,R(X)),ZERO))),ONE)),ONE));
}
static Symbol scan_cyclic_witness(DefinitionState*s){
 Operations o=operations(s);Symbol list=require_is_list(s),scan=require_diagram_color_scan(s),word=require_diagram_weighted_word(s),trace=require_color_trace(s),normal=require_to_list(s),range=require_function_image(s),nz=require_nonzero_colors(s);
 const DefinitionExpr*t=P0(R(Y)),*m=P1(R(Y));
 return E(IMP(AND(U(list,R(X)),AND(NOT(EQ(m,ZERO)),EQ(AND(m,A(scan,R(X),PAIR(t,ZERO))),m))),
  EA(A(word,L(R(X)),PAIR(B,L(m))),AND(EQ(U(trace,B),L(U(normal,t))),L(SUBSET(U(range,U(normal,t)),R(nz)))))));
}
static Symbol weighted_word_cons(DefinitionState*s){
 Operations o=operations(s);Symbol op=require_diagram_weighted_word(s),weight=require_diagram_color_weight(s),cons=require_list_cons(s),color=require_to_four_color(s);
 const DefinitionExpr*a=P0(R(X)),*tail=P1(R(X)),*c=P0(R(Y)),*w=P0(P1(R(Y))),*m=P1(P1(R(Y)));
 return E(IMP(AND(A(op,tail,PAIR(w,m)),EQ(AND(m,A(weight,a,c)),m)),
  A(op,A(cons,a,tail),PAIR(A(cons,U(color,c),w),m))));
}
static Symbol weighted_word_refine(DefinitionState*s){
 Operations o=operations(s);Symbol op=require_diagram_weighted_word(s);
 const DefinitionExpr*w=P0(R(Y)),*m=P0(P1(R(Y))),*n=P1(P1(R(Y)));
 return E(IMP(AND(A(op,R(X),PAIR(w,m)),EQ(AND(n,m),n)),A(op,R(X),PAIR(w,n))));
}
static Symbol color_trace_list(DefinitionState*s){Operations o=operations(s);Symbol trace=require_color_trace(s),list=require_is_list(s);return E(U(list,U(trace,R(X))));}
static Symbol color_trace_value(DefinitionState *s){
  Operations o=operations(s);Symbol word=require_is_color_word(s),trace=require_color_trace(s),
    len=require_list_length(s),at=require_graph_apply(s),succ=require_natural_successor(s),xor=require_four_color_xor(s);
  const DefinitionExpr *w=R(X),*i=R(Y),*n=U(len,w),*next=U(succ,i),*j=ITE(EQ(next,n),ZERO,next);
  const DefinitionExpr *difference=A(xor,A(at,w,i),A(at,w,j));
  return E(IMP(AND(U(word,w),IN(i,n)),EQ(A(at,U(trace,w),i),difference)));
}
static Symbol word_space(DefinitionState*s){Operations o=operations(s);Symbol word=require_is_color_word(s),words=require_color_words(s),len=require_list_length(s);return E(IMP(U(word,R(X)),IN(R(X),U(words,U(len,R(X))))));}
static Symbol trace_space_intro(DefinitionState*s){Operations o=operations(s);Symbol word=require_is_color_word(s),trace=require_color_trace(s),space=require_trace_space(s),len=require_list_length(s),image=require_function_image(s),nz=require_nonzero_colors(s);const DefinitionExpr*t=U(trace,R(X));return E(IMP(AND(U(word,R(X)),SUBSET(U(image,t),R(nz))),IN(t,U(space,U(len,R(X))))));}
static Symbol trace_space_finite(DefinitionState *s){
  Operations o=operations(s);Symbol finite=require_finite(s),space=require_trace_space(s);
  return E(U(finite,U(space,R(X))));
}
static Symbol color_nonzero_xor_third(DefinitionState *s){
  Operations o=operations(s);Symbol nz=require_nonzero_colors(s),xor=require_four_color_xor(s);
  const DefinitionExpr *a=V0,*b=V1,*d=R(Y),*c=A(xor,a,b);
  const DefinitionExpr *input=AND(IN(a,R(nz)),AND(IN(b,R(nz)),NOT(EQ(a,b))));
  const DefinitionExpr *other=AND(NOT(EQ(c,a)),NOT(EQ(c,b)));
  const DefinitionExpr *directions=EQ(IN(d,R(nz)),OR(EQ(d,a),OR(EQ(d,b),EQ(d,c))));
  return E(IMP(input,AND(IN(c,R(nz)),AND(other,directions))));
}
static Symbol color_palette_affine_on(DefinitionState *s){
  Operations o=operations(s);Symbol four=require_four_colors(s),perm=require_permutation_on(s),
    at=require_graph_apply(s),xor=require_four_color_xor(s);
  const DefinitionExpr *a=V0,*b=V1,*p=R(Y),*c=A(xor,a,b);
  const DefinitionExpr *guard=AND(A(perm,R(four),p),AND(IN(a,R(four)),IN(b,R(four))));
  const DefinitionExpr *l=A(xor,A(at,p,a),A(at,p,b)),*r=A(xor,A(at,p,ZERO),A(at,p,c));
  return E(IMP(guard,EQ(l,r)));
}
static Symbol color_word_palette_trace_on(DefinitionState *s){
  Operations o=operations(s);Symbol four=require_four_colors(s),perm=require_permutation_on(s),at=require_graph_apply(s),
    trace=require_color_trace(s),move=require_trace_palette(s),word=require_is_color_word(s),
    len=require_list_length(s),space=require_trace_space(s);
  const DefinitionExpr *a=V0,*b=V1,*p=R(Y),*n=U(len,a),*t=U(trace,a);
  const DefinitionExpr *point=AI(IN(B,L(n)),EQ(A(at,L(b),B),A(at,L(p),A(at,L(a),B))));
  const DefinitionExpr *data=AND(U(word,a),AND(U(word,b),AND(EQ(n,U(len,b)),AND(IN(t,U(space,n)),point))));
  return E(IMP(AND(A(perm,R(four),p),data),EQ(A(move,t,p),U(trace,b))));
}
static Symbol trace_palette_rows(DefinitionState *s){
  Operations o=operations(s);Symbol four=require_four_colors(s),perm=require_permutation_on(s),at=require_graph_apply(s),
    length=require_list_length(s),palette=require_trace_palette(s),space=require_trace_space(s),
    list=require_is_list(s),xor=require_four_color_xor(s);
  const DefinitionExpr *t=V0,*p=V1,*n=U(length,t),*out=A(palette,t,p);
  const DefinitionExpr *value=A(xor,L(A(at,p,ZERO)),A(at,L(p),A(at,L(t),B)));
  const DefinitionExpr *rows=AI(IN(B,L(n)),EQ(A(at,L(out),B),value));
  const DefinitionExpr *guard=AND(IN(t,U(space,n)),A(perm,R(four),p));
  return E(IMP(guard,AND(U(list,out),AND(EQ(U(length,out),n),rows))));
}
static Symbol map_palette_coloring_values(DefinitionState *s){
  Operations o=operations(s);Symbol four=require_four_colors(s),perm=require_permutation_on(s),at=require_graph_apply(s),
    darts=require_map_darts(s),color=require_to_four_color(s),cl=require_map_coloring(s),move=require_map_palette_coloring(s);
  const DefinitionExpr *m=R(X),*p=P0(R(Y)),*k=P1(R(Y)),*h=A(move,m,R(Y));
  const DefinitionExpr *same=EQ(U(color,A(at,L(h),B)),A(at,L(p),U(color,A(at,L(k),B))));
  return E(IMP(AND(A(perm,R(four),p),A(cl,m,k)),AND(A(cl,m,h),AI(IN(B,L(U(darts,m))),same))));
}
static Symbol map_trace_family_palette(DefinitionState *s){
  Operations o=operations(s);Symbol four=require_four_colors(s),perm=require_permutation_on(s),
    valid=require_is_finite_map(s),perim=require_map_node_perimeter(s),f=require_map_trace_family(s),move=require_trace_palette(s);
  const DefinitionExpr *m=V0,*r=V1,*t=P0(R(Y)),*p=P1(R(Y)),*family=A(f,m,r);
  const DefinitionExpr *base=AND(U(valid,m),A(perim,m,r)),*inputs=AND(IN(t,family),A(perm,R(four),p));
  return E(IMP(AND(base,inputs),IN(A(move,t,p),family)));
}
static Symbol color_word_distinct_trace(DefinitionState *s){
  Operations o=operations(s);Symbol word=require_is_color_word(s),trace=require_color_trace(s),space=require_trace_space(s);
  Symbol len=require_list_length(s),at=require_graph_apply(s),succ=require_natural_successor(s);
  const DefinitionExpr *w=R(X),*n=U(len,w),*k=U(succ,B),*j=ITE(EQ(k,L(n)),ZERO,k);
  const DefinitionExpr *rows=AI(IN(B,L(n)),NOT(EQ(A(at,L(w),B),A(at,L(w),j))));
  return E(IMP(AND(U(word,w),rows),IN(U(trace,w),U(space,n))));
}
static Symbol boundary_trace_valid(DefinitionState *s,Symbol trace,bool edge){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),
    perim=edge?require_map_simple_edge_cycle(s):require_map_node_perimeter(s),
    coloring=require_map_coloring(s),space=require_trace_space(s);
  Symbol word=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),len=require_list_length(s);
  const DefinitionExpr *m=V0,*r=V1,*k=R(Y),*w=A(word,r,k);
  const DefinitionExpr *on=AND(U(valid,m),AND(A(perim,m,r),A(coloring,m,k)));
  return E(IMP(on,IN(U(trace,w),U(space,U(len,r)))));
}
static Symbol map_boundary_trace_valid(DefinitionState *s){return boundary_trace_valid(s,require_color_trace(s),false);}
static Symbol map_boundary_edge_trace_valid(DefinitionState *s){return boundary_trace_valid(s,require_color_trace(s),true);}
static Symbol map_boundary_incoming_valid(DefinitionState *s){return boundary_trace_valid(s,require_color_incoming_trace(s),false);}
static Symbol map_trace_family_finite(DefinitionState *s){
  Operations o=operations(s);Symbol f=require_map_trace_family(s),finite=require_finite(s),
    space=require_trace_space(s),len=require_list_length(s);
  const DefinitionExpr *set=A(f,R(X),R(Y));
  return E(AND(U(finite,set),SUBSET(set,U(space,U(len,R(Y))))));
}
static Symbol trace_family_membership(DefinitionState *s,Symbol family,Symbol realized,bool edge){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),
    perim=edge?require_map_simple_edge_cycle(s):require_map_node_perimeter(s);
  const DefinitionExpr *m=V0,*r=V1,*t=R(Y);
  return E(IMP(AND(U(valid,m),A(perim,m,r)),EQ(IN(t,A(family,m,r)),A(realized,PAIR(m,r),t))));
}
static Symbol map_trace_family_member(DefinitionState *s){
  return trace_family_membership(s,require_map_trace_family(s),require_map_trace_realized(s),false);
}
static Symbol map_edge_trace_family_member(DefinitionState *s){
  return trace_family_membership(s,require_map_trace_family(s),require_map_trace_realized(s),true);
}
static Symbol map_incoming_trace_family_member(DefinitionState *s){
  return trace_family_membership(s,require_map_incoming_trace_family(s),require_map_incoming_trace_realized(s),false);
}
static Symbol map_incoming_trace_family_forward(DefinitionState *s){
  Operations o=operations(s);Symbol image=definition_symbol(s,"set.Image"),rot=require_list_rotate_once(s),
    valid=require_is_finite_map(s),perim=require_map_node_perimeter(s),
    incoming=require_map_incoming_trace_family(s),forward=require_map_trace_family(s);
  const DefinitionExpr *m=R(X),*r=R(Y),*i=A(incoming,m,r),*f=A(forward,m,r);
  return E(IMP(AND(U(valid,m),A(perim,m,r)),EQ(A(image,i,U(rot,B)),f)));
}
static Symbol boundary_colors_rotate(DefinitionState *s){
  Operations o=operations(s);Symbol rot=require_list_rotate_once(s),color=four_color_patch_require(s,PATCH_BOUNDARY_COLORS);
  return E(EQ(A(color,U(rot,R(X)),R(Y)),U(rot,A(color,R(X),R(Y)))));
}
static Symbol boundary_colors_normalized(DefinitionState *s){
  Operations o=operations(s);Symbol norm=require_to_list(s),color=four_color_patch_require(s,PATCH_BOUNDARY_COLORS);
  return E(EQ(A(color,R(X),R(Y)),A(color,U(norm,R(X)),R(Y))));
}
static Symbol trace_family_normalized(DefinitionState *s,Symbol family){
  Operations o=operations(s);Symbol norm=require_to_list(s);
  return E(EQ(A(family,R(X),R(Y)),A(family,R(X),U(norm,R(Y)))));
}
static Symbol map_trace_family_normalized(DefinitionState *s){return trace_family_normalized(s,require_map_trace_family(s));}
static Symbol map_incoming_trace_family_normalized(DefinitionState *s){return trace_family_normalized(s,require_map_incoming_trace_family(s));}
static Symbol map_perimeter_normalization(DefinitionState *s){
  Operations o=operations(s);Symbol norm=require_to_list(s),perimeter=require_map_node_perimeter(s),quasi=require_map_quasicubic(s);
  const DefinitionExpr *m=R(X),*r=R(Y),*n=U(norm,r);
  return E(AND(EQ(A(perimeter,m,n),A(perimeter,m,r)),EQ(A(quasi,m,n),A(quasi,m,r))));
}
static Symbol trace_family_rotate(DefinitionState *s,Symbol family){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),perim=require_map_node_perimeter(s);
  Symbol image=definition_symbol(s,"set.Image"),rot=require_list_rotate_once(s);
  const DefinitionExpr *m=R(X),*r=R(Y);
  return E(IMP(AND(U(valid,m),A(perim,m,r)),
    EQ(A(image,A(family,m,r),U(rot,B)),A(family,m,U(rot,r)))));
}
static Symbol map_trace_family_rotate(DefinitionState *s){return trace_family_rotate(s,require_map_trace_family(s));}
static Symbol map_incoming_trace_family_rotate(DefinitionState *s){return trace_family_rotate(s,require_map_incoming_trace_family(s));}
static Symbol map_trace_family_empty(DefinitionState *s){
  Operations o=operations(s);Symbol family=require_map_trace_family(s),len=require_list_length(s),
    colorable=require_map_colorable(s),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *m=R(X),*r=R(Y);
  return E(IMP(EQ(U(len,r),ZERO),EQ(A(family,m,r),ITE(U(colorable,m),U(single,ZERO),ZERO))));
}
static Symbol trace_space_shape(DefinitionState*s){
 Operations o=operations(s);return E(IMP(IN(R(X),U(require_trace_space(s),R(Y))),
  AND(U(require_is_list(s),R(X)),AND(EQ(U(require_list_length(s),R(X)),U(require_to_nat(s),R(Y))),
   AND(SUBSET(U(require_function_image(s),R(X)),R(require_nonzero_colors(s))),EQ(U(require_to_trace(s),R(X)),R(X)))))));
}
static Symbol trace_space_xor_zero(DefinitionState *s){
  Operations o=operations(s);Symbol space=require_trace_space(s),fold=require_color_trace_xor(s);
  return E(IMP(IN(R(X),U(space,R(Y))),EQ(U(fold,R(X)),ZERO)));
}
static Symbol trace_active_views(DefinitionState*s){
 Operations o=operations(s);Symbol active=require_trace_active(s),len=require_list_length(s),at=require_graph_apply(s),
  select=require_select(s),space=require_trace_space(s),nz=require_nonzero_colors(s);
 const DefinitionExpr*v=A(at,L(R(X)),B),*different=NOT(EQ(v,L(R(Y)))),*domain=U(len,R(X));
 return E(IMP(AND(IN(R(X),U(space,domain)),IN(R(Y),R(nz))),
  AND(EQ(A(active,R(X),R(Y)),A(select,domain,different)),
      EQ(A(active,R(X),R(Y)),A(select,domain,AND(IN(v,R(nz)),different))))));
}
static Symbol list_active_count_rank(DefinitionState *s){
  Operations o=operations(s);Symbol length=require_list_length(s),rank=require_list_active_rank(s),
    active=require_list_active_indices(s),count=require_nat_cardinality(s);
  return E(EQ(A(rank,R(X),PAIR(R(Y),U(length,R(X)))),U(count,A(active,R(X),R(Y)))));
}
static Symbol list_active_rank_cons(DefinitionState *s){
  Operations o=operations(s);Symbol rank=require_list_active_rank(s),len=require_list_length(s),nat=require_natural(s),
    cons=require_list_cons(s),succ=require_successor(s),next=require_natural_successor(s);
  const DefinitionExpr *a=V0,*u=V1,*d=P0(R(Y)),*i=P1(R(Y)),*old=A(rank,u,PAIR(d,i));
  return E(IMP(AND(U(nat,i),SUBSET(i,U(len,u))),
    EQ(A(rank,A(cons,a,u),PAIR(d,U(succ,i))),ITE(NOT(EQ(a,d)),U(next,old),old))));
}
static Symbol list_active_rank_snoc_prefix(DefinitionState *s){
  Operations o=operations(s);Symbol rank=require_list_active_rank(s),len=require_list_length(s),
    nat=require_natural(s),snoc=require_list_snoc(s);
  const DefinitionExpr *i=P1(R(Y)),*u=V0,*a=V1,*args=PAIR(P0(R(Y)),i);
  return E(IMP(AND(U(nat,i),SUBSET(i,U(len,u))),EQ(A(rank,A(snoc,u,a),args),A(rank,u,args))));
}
static Symbol list_active_rank_bound(DefinitionState *s){
  Operations o=operations(s);Symbol rank=require_list_active_rank(s),active=require_list_active_indices(s),
    count=require_nat_cardinality(s);
  const DefinitionExpr *ports=A(active,R(X),P0(R(Y)));
  return E(IMP(IN(P1(R(Y)),ports),IN(A(rank,R(X),R(Y)),U(count,ports))));
}
static Symbol list_active_count_end(DefinitionState *s,bool head){
  Operations o=operations(s);Symbol active=require_list_active_indices(s),count=require_nat_cardinality(s),
    next=require_natural_successor(s),op=head?require_list_cons(s):require_list_snoc(s);
  const DefinitionExpr *a=head?V0:V1,*u=head?V1:V0,*d=R(Y),*old=U(count,A(active,u,d));
  return E(EQ(U(count,A(active,A(op,V0,V1),d)),ITE(NOT(EQ(a,d)),U(next,old),old)));
}
static Symbol list_active_count_cons(DefinitionState *s){return list_active_count_end(s,true);}
static Symbol list_active_count_snoc(DefinitionState *s){return list_active_count_end(s,false);}
static Symbol trace_active_list(DefinitionState *s){
  Operations o=operations(s);Symbol len=require_list_length(s),space=require_trace_space(s),nz=require_nonzero_colors(s);
  const DefinitionExpr *t=R(X),*d=R(Y);
  return E(IMP(AND(IN(t,U(space,U(len,t))),IN(d,R(nz))),
    EQ(A(require_trace_active(s),t,d),A(require_list_active_indices(s),t,d))));
}
static Symbol trace_flip_view(DefinitionState *s,bool point){
  Operations o=operations(s);Symbol flip=require_trace_flip(s),len=require_list_length(s),space=require_trace_space(s),
    nz=require_nonzero_colors(s),list=require_is_list(s),at=require_graph_apply(s),xor=require_four_color_xor(s),
    ports=require_list_active_indices(s),rank=require_list_active_rank(s);
  const DefinitionExpr *t=V0,*d=V1,*n=U(len,t),*mask=point?P0(R(Y)):R(Y),*out=A(flip,t,PAIR(d,mask));
  const DefinitionExpr *guard=AND(IN(t,U(space,n)),IN(d,R(nz)));
  if(!point)return E(IMP(guard,AND(U(list,out),EQ(U(len,out),n))));
  const DefinitionExpr *i=P1(R(Y)),*x=A(at,t,i),*active=AND(IN(i,A(ports,t,d)),IN(A(rank,t,PAIR(d,i)),mask));
  return E(IMP(AND(guard,IN(i,n)),EQ(A(at,out,i),ITE(active,A(xor,x,d),x))));
}
static Symbol trace_flip_shape(DefinitionState *s){return trace_flip_view(s,false);}
static Symbol trace_flip_value(DefinitionState *s){return trace_flip_view(s,true);}
static Symbol list_port_flip_view(DefinitionState *s,bool point){
  Operations o=operations(s);Symbol flip=require_list_port_flip(s),len=require_list_length(s),norm=require_to_list(s),
    list=require_is_list(s),at=require_graph_apply(s),xor=require_four_color_xor(s),
    ports=require_list_active_indices(s),rank=require_list_active_rank(s);
  const DefinitionExpr *t=V0,*d=V1,*n=U(len,t),*mask=point?P0(R(Y)):R(Y),*out=A(flip,t,PAIR(d,mask));
  if(!point)return E(AND(U(list,out),EQ(U(len,out),n)));
  const DefinitionExpr *i=P1(R(Y)),*x=A(at,U(norm,t),i),*active=AND(IN(i,A(ports,t,d)),IN(A(rank,t,PAIR(d,i)),mask));
  return E(IMP(IN(i,n),EQ(A(at,out,i),ITE(active,A(xor,x,d),x))));
}
static Symbol list_port_flip_shape(DefinitionState *s){return list_port_flip_view(s,false);}
static Symbol list_port_flip_value(DefinitionState *s){return list_port_flip_view(s,true);}
static Symbol list_port_flip_mask_agreement(DefinitionState *s){
  Operations o=operations(s);Symbol flip=require_list_port_flip(s),active=require_list_active_indices(s),
    cardinal=require_nat_cardinality(s);
  const DefinitionExpr *w=V0,*d=V1,*left=P0(R(Y)),*right=P1(R(Y)),*i=B;
  const DefinitionExpr *count=U(cardinal,A(active,w,d));
  return E(IMP(AI(IN(i,L(count)),EQ(IN(i,L(left)),IN(i,L(right)))),
    EQ(A(flip,w,PAIR(d,left)),A(flip,w,PAIR(d,right)))));
}
static Symbol list_port_flip_cons(DefinitionState *s){
  Operations o=operations(s);Symbol flip=require_list_port_flip(s),cons=require_list_cons(s),
    active=require_list_active_indices(s),count=require_nat_cardinality(s),tailMask=require_list_tail_mask(s),xor=require_four_color_xor(s);
  const DefinitionExpr *a=V0,*u=V1,*d=P0(R(Y)),*mask=P1(R(Y)),*diff=NOT(EQ(a,d));
  const DefinitionExpr *head=ITE(AND(diff,IN(ZERO,mask)),A(xor,a,d),a),*n=U(count,A(active,u,d));
  const DefinitionExpr *suffix=ITE(diff,A(tailMask,n,mask),mask);
  return E(EQ(A(flip,A(cons,a,u),PAIR(d,mask)),A(cons,head,A(flip,u,PAIR(d,suffix)))));
}
static Symbol list_tail_mask_value(DefinitionState *s){
  Operations o=operations(s);Symbol mask=require_list_tail_mask(s),next=require_natural_successor(s);
  const DefinitionExpr *n=V0,*old=V1,*i=R(Y);
  return E(IMP(IN(i,n),EQ(IN(i,A(mask,n,old)),IN(U(next,i),old))));
}
static Symbol trace_port_flip(DefinitionState *s){
  Operations o=operations(s);Symbol len=require_list_length(s),space=require_trace_space(s),nz=require_nonzero_colors(s);
  const DefinitionExpr *t=V0,*d=V1,*args=PAIR(d,R(Y));
  const DefinitionExpr *guard=AND(IN(t,U(space,U(len,t))),IN(d,R(nz)));
  return E(IMP(guard,EQ(A(require_trace_flip(s),t,args),A(require_list_port_flip(s),t,args))));
}
static Symbol list_active_rotate_count(DefinitionState *s){
  Operations o=operations(s);Symbol rot=require_list_rotate_once(s),list=require_is_list(s),
    active=require_list_active_indices(s),card=require_nat_cardinality(s);
  const DefinitionExpr *w=R(X),*d=R(Y);
  return E(IMP(U(list,w),EQ(U(card,A(active,U(rot,w),d)),U(card,A(active,w,d)))));
}
static Symbol list_active_rotate_index(DefinitionState *s){
  Operations o=operations(s);Symbol rot=require_list_rotate_once(s),list=require_is_list(s),len=require_list_length(s),
    active=require_list_active_indices(s),rank=require_list_active_rank(s),card=require_nat_cardinality(s),
    next=require_natural_successor(s),at=require_graph_apply(s),normal=require_to_list(s);
  const DefinitionExpr *w=V0,*d=V1,*i=R(Y),*n=U(len,w),*wRot=U(rot,w),*ports=A(active,w,d),*total=U(card,ports);
  const DefinitionExpr *succ=U(next,i),*j=ITE(EQ(succ,n),ZERO,succ),*member=IN(i,A(active,wRot,d));
  const DefinitionExpr *r=A(rank,wRot,PAIR(d,i)),*old=A(rank,w,PAIR(d,j)),*adv=U(next,r);
  const DefinitionExpr *head=A(at,U(normal,w),ZERO),*cyclic=ITE(EQ(adv,total),ZERO,adv);
  return E(IMP(AND(U(list,w),IN(i,n)),AND(EQ(member,IN(j,ports)),IMP(member,EQ(old,ITE(EQ(head,d),r,cyclic))))));
}
static Symbol trace_flip_rotate(DefinitionState *s){
  Operations o=operations(s);Symbol flip=require_trace_flip(s),len=require_list_length(s),space=require_trace_space(s),
    rotate=require_list_rotate_once(s),pullback=require_trace_rotate_mask(s),nz=require_nonzero_colors(s);
  const DefinitionExpr *t=V0,*d=V1,*r=U(rotate,t),*mask=R(Y),*input=PAIR(d,mask);
  const DefinitionExpr *valid=AND(IN(t,U(space,U(len,t))),AND(IN(r,U(space,U(len,r))),IN(d,R(nz))));
  const DefinitionExpr *pulled=A(pullback,t,input),*original=A(flip,t,PAIR(d,pulled));
  return E(IMP(valid,EQ(A(flip,r,input),U(rotate,original))));
}
static Symbol trace_matching_rotate(DefinitionState *s){
  Operations o=operations(s);Symbol flip=require_trace_flip(s),len=require_list_length(s),space=require_trace_space(s),
    rotate=require_list_rotate_once(s),pullback=require_trace_rotate_mask(s),nz=require_nonzero_colors(s),
    active=require_trace_active(s),card=require_nat_cardinality(s),match=require_noncrossing_matching(s),
    choose=require_trace_rotate_matching(s),select=require_matching_selection(s);
  const DefinitionExpr *t=V0,*d=V1,*m=R(Y),*r=U(rotate,t),*old=A(match,U(card,A(active,t,d)),m);
  const DefinitionExpr *valid=AND(IN(t,U(space,U(len,t))),AND(IN(r,U(space,U(len,r))),IN(d,R(nz))));
  const DefinitionExpr *turned=A(choose,t,PAIR(d,m)),*pulled=A(pullback,L(t),PAIR(L(d),B));
  const DefinitionExpr *flipped=A(flip,L(r),PAIR(L(d),B)),*original=A(flip,L(t),PAIR(L(d),pulled));
  const DefinitionExpr *compat=AI(A(select,L(turned),B),AND(A(select,L(m),pulled),EQ(flipped,U(rotate,original))));
  return E(IMP(AND(valid,old),AND(A(match,U(card,A(active,r,d)),turned),compat)));
}
static Symbol trace_switch_rotate(DefinitionState *s){
  Operations o=operations(s);Symbol len=require_list_length(s),space=require_trace_space(s),
    rotate=require_list_rotate_once(s),nz=require_nonzero_colors(s),switching=require_trace_switch_witness(s);
  const DefinitionExpr *p=V0,*q=V1,*t=P0(R(Y)),*d=P1(R(Y)),*r=U(rotate,t);
  const DefinitionExpr *valid=AND(IN(t,U(space,U(len,t))),AND(IN(r,U(space,U(len,r))),IN(d,R(nz))));
  const DefinitionExpr *image=A(definition_symbol(s,"set.Image"),p,U(rotate,B));
  const DefinitionExpr *start=AND(EQ(image,q),AND(IN(t,p),A(switching,p,PAIR(t,d))));
  return E(IMP(AND(valid,start),AND(IN(r,q),A(switching,q,PAIR(r,d)))));
}
static Symbol trace_matching_duplicate(DefinitionState *s){
  Operations o=operations(s);Symbol len=require_list_length(s),space=require_trace_space(s),cons=require_list_cons(s),
    nz=require_nonzero_colors(s),flip=require_trace_flip(s),active=require_trace_active(s),card=require_nat_cardinality(s),
    matching=require_noncrossing_matching(s),select=require_matching_selection(s);
  const DefinitionExpr *a=V0,*u=V1,*d=P0(R(Y)),*m=P1(R(Y)),*w=A(cons,a,A(cons,a,u));
  const DefinitionExpr *valid=AND(IN(w,U(space,U(len,w))),IN(u,U(space,U(len,u))));
  const DefinitionExpr *old=A(matching,U(card,A(active,u,d)),m);
  const DefinitionExpr *start=AND(valid,AND(IN(a,R(nz)),AND(IN(d,R(nz)),old)));
  const DefinitionExpr *witness=A(matching,L(U(card,A(active,w,d))),B);
  const DefinitionExpr *letter=P0(B),*smallerMask=P1(B),*mask=L(B),*dir=L(L(L(d)));
  const DefinitionExpr *value=A(flip,L(L(L(w))),PAIR(dir,mask)),*rest=A(flip,L(L(L(u))),PAIR(dir,smallerMask));
  const DefinitionExpr *result=EA(AND(IN(letter,R(nz)),A(select,L(L(L(m))),smallerMask)),
    EQ(value,A(cons,letter,A(cons,letter,rest))));
  return E(IMP(start,EA(witness,AI(A(select,L(B),B),result))));
}
static Symbol trace_matching_merge(DefinitionState *s){
  Operations o=operations(s);Symbol len=require_list_length(s),space=require_trace_space(s),cons=require_list_cons(s),
    nz=require_nonzero_colors(s),flip=require_trace_flip(s),active=require_trace_active(s),card=require_nat_cardinality(s),
    matching=require_noncrossing_matching(s),select=require_matching_selection(s),xor=require_four_color_xor(s);
  const DefinitionExpr *a=P0(V0),*b=P1(V0),*u=V1,*d=P0(R(Y)),*m=P1(R(Y));
  const DefinitionExpr *small=A(cons,a,A(cons,b,u)),*large=A(cons,A(xor,a,b),u);
  const DefinitionExpr *valid=AND(IN(small,U(space,U(len,small))),IN(large,U(space,U(len,large))));
  const DefinitionExpr *colors=AND(IN(a,R(nz)),AND(IN(b,R(nz)),NOT(EQ(a,b))));
  const DefinitionExpr *source=A(matching,U(card,A(active,small,d)),m);
  const DefinitionExpr *start=AND(valid,AND(colors,AND(IN(d,R(nz)),source)));
  const DefinitionExpr *witness=A(matching,L(U(card,A(active,large,d))),B);
  const DefinitionExpr *mask=P0(P0(B)),*p=P1(P0(B)),*q=P0(P1(B)),*tail=P1(P1(B)),*dir=L(L(L(d)));
  const DefinitionExpr *oldValue=A(flip,L(L(L(small))),PAIR(dir,mask)),*newValue=A(flip,L(L(L(large))),PAIR(dir,L(B)));
  const DefinitionExpr *typed=AND(IN(p,R(nz)),AND(IN(q,R(nz)),NOT(EQ(p,q))));
  const DefinitionExpr *conditions=AND(A(select,L(L(L(m))),mask),typed);
  const DefinitionExpr *equations=AND(EQ(oldValue,A(cons,p,A(cons,q,tail))),EQ(newValue,A(cons,A(xor,p,q),tail)));
  return E(IMP(start,EA(witness,AI(A(select,L(B),B),EA(conditions,equations)))));
}
static Symbol map_incoming_trace_family_rotate_point(DefinitionState *s){
  Operations o=operations(s);Symbol rotate=require_list_rotate_once(s),family=require_map_incoming_trace_family(s),
    valid=require_is_finite_map(s),perim=require_map_node_perimeter(s),nz=require_nonzero_colors(s),
    switching=require_trace_switch_witness(s);
  const DefinitionExpr *m=V0,*r=V1,*t=P0(R(Y)),*d=P1(R(Y)),*rt=U(rotate,t);
  const DefinitionExpr *p=A(family,m,r),*q=A(family,m,U(rotate,r));
  const DefinitionExpr *guard=AND(AND(U(valid,m),A(perim,m,r)),AND(IN(t,p),IN(d,R(nz))));
  const DefinitionExpr *steps=IMP(A(switching,p,PAIR(t,d)),A(switching,q,PAIR(rt,d)));
  return E(IMP(guard,AND(IN(rt,q),steps)));
}
static Symbol map_incoming_trace_family_rotate_by(DefinitionState *s){
  Operations o=operations(s);Symbol go=require_list_rotate_by(s),family=require_map_incoming_trace_family(s),
    valid=require_is_finite_map(s),perim=require_map_node_perimeter(s),nz=require_nonzero_colors(s),
    natural=require_natural(s),switching=require_trace_switch_witness(s);
  const DefinitionExpr *m=V0,*r=V1,*t=P0(P0(R(Y))),*d=P1(P0(R(Y))),*i=P1(R(Y)),*rt=A(go,t,i);
  const DefinitionExpr *p=A(family,m,r),*q=A(family,m,A(go,r,i));
  const DefinitionExpr *start=AND(AND(U(valid,m),A(perim,m,r)),AND(IN(t,p),IN(d,R(nz))));
  const DefinitionExpr *steps=IMP(A(switching,p,PAIR(t,d)),A(switching,q,PAIR(rt,d)));
  return E(IMP(AND(U(natural,i),start),AND(IN(rt,q),steps)));
}
static Symbol map_incoming_trace_family_unrotate_point(DefinitionState *s){
  Operations o=operations(s);Symbol rotate=require_list_rotate_once(s),family=require_map_incoming_trace_family(s),
    valid=require_is_finite_map(s),perim=require_map_node_perimeter(s),nz=require_nonzero_colors(s),
    list=require_is_list(s),switching=require_trace_switch_witness(s);
  const DefinitionExpr *m=V0,*r=V1,*t=P0(R(Y)),*d=P1(R(Y));
  const DefinitionExpr *p=A(family,m,r),*q=A(family,m,U(rotate,r));
  const DefinitionExpr *start=AND(AND(U(valid,m),A(perim,m,r)),AND(IN(t,p),IN(d,R(nz))));
  return E(IMP(AND(AND(U(list,r),start),A(switching,q,PAIR(U(rotate,t),d))),A(switching,p,PAIR(t,d))));
}
static Symbol map_incoming_trace_family_reroot_switch(DefinitionState *s){
  Operations o=operations(s);Symbol go=require_list_rotate_by(s),family=require_map_incoming_trace_family(s),
    valid=require_is_finite_map(s),perim=require_map_node_perimeter(s),nz=require_nonzero_colors(s),
    list=require_is_list(s),natural=require_natural(s),switching=require_trace_switch_witness(s);
  const DefinitionExpr *m=V0,*r=V1,*t=P0(P0(R(Y))),*d=P1(P0(R(Y))),*i=P1(R(Y));
  const DefinitionExpr *p=A(family,m,r),*q=A(family,m,A(go,r,i));
  const DefinitionExpr *start=AND(AND(U(valid,m),A(perim,m,r)),AND(IN(t,p),IN(d,R(nz))));
  const DefinitionExpr *equal=EQ(A(switching,q,PAIR(A(go,t,i),d)),A(switching,p,PAIR(t,d)));
  return E(IMP(AND(U(natural,i),AND(U(list,r),start)),equal));
}
static Symbol trace_space_list(DefinitionState*s){Operations o=operations(s);Symbol space=require_trace_space(s),list=require_is_list(s);return E(IMP(IN(R(X),U(space,R(Y))),U(list,R(X))));}
static Symbol supported_boundary_value(DefinitionState*s){
 Operations o=operations(s);Symbol ring=require_diagram_code_ring(s),boundary=require_diagram_code_boundary(s),len=require_list_length(s),at=require_graph_apply(s),coloring=require_diagram_support_coloring(s),support=require_boolean_support(s),values=require_diagram_support_values(s),rounded=require_diagram_boundary_rounded(s);const DefinitionExpr*input=P0(R(Y)),*index=P1(R(Y)),*m=P0(input),*bits=P1(input),*r=U(ring,R(X));
 return E(IMP(AND(A(support,A(values,R(X),bits),m),AND(A(rounded,R(X),P1(bits)),IN(index,U(len,r)))),EQ(A(at,A(coloring,R(X),input),A(at,r,index)),A(at,A(boundary,R(X),P1(bits)),index))));
}
static Symbol supported_boundary_edges(DefinitionState*s){
 Operations o=operations(s);Symbol edges=require_diagram_code_boundary_edges(s),boundary=require_diagram_code_boundary(s),len=require_list_length(s),trace=require_color_trace(s),space=require_trace_space(s),at=require_graph_apply(s),coloring=require_diagram_support_coloring(s),support=require_boolean_support(s),values=require_diagram_support_values(s),rounded=require_diagram_boundary_rounded(s),up=definition_symbol(s,"set.Upair");const DefinitionExpr*m=P0(R(Y)),*bits=P1(R(Y)),*w=A(boundary,R(X),P1(bits)),*f=A(coloring,R(X),R(Y)),*a=P0(B),*b=P1(B);
 return E(IMP(AND(A(support,A(values,R(X),bits),m),AND(A(rounded,R(X),P1(bits)),IN(U(trace,w),U(space,U(len,w))))),AI(IN(A(up,a,b),L(U(edges,R(X)))),NOT(EQ(A(at,L(f),a),A(at,L(f),b))))));
}
static Symbol supported_trace(DefinitionState*s){
 Operations o=operations(s);Symbol trace=require_diagram_trace(s),decode=require_diagram_decode(s),coloring=require_diagram_support_coloring(s),colorTrace=require_color_trace(s),boundary=require_diagram_code_boundary(s),support=require_boolean_support(s),values=require_diagram_support_values(s),rounded=require_diagram_boundary_rounded(s);const DefinitionExpr*m=P0(R(Y)),*bits=P1(R(Y));
 return E(IMP(AND(A(support,A(values,R(X),bits),m),A(rounded,R(X),P1(bits))),EQ(A(trace,U(decode,R(X)),A(coloring,R(X),R(Y))),U(colorTrace,A(boundary,R(X),P1(bits))))));
}
static Symbol supported_coloring(DefinitionState*s){
 Operations o=operations(s);Symbol support=require_boolean_support(s),values=require_diagram_support_values(s),bad=require_diagram_code_bad(s),check=require_diagram_interior_check(s),collision=require_diagram_boundary_collision(s),color=require_four_coloring(s),graph=require_diagram_code_graph(s),coloring=require_diagram_support_coloring(s);const DefinitionExpr*m=P0(R(Y)),*bits=P1(R(Y));
 return E(IMP(AND(A(support,A(values,R(X),bits),m),AND(A(bad,R(X),P1(bits)),AND(EQ(AND(m,A(check,V0,P0(bits))),m),EQ(AND(m,A(collision,P0(V1),bits)),ZERO)))),A(color,U(graph,R(X)),A(coloring,R(X),R(Y)))));
}
static Symbol extension_exclusion(DefinitionState*s){
 Operations o=operations(s);Symbol check=require_diagram_interior_check(s),bad=require_diagram_code_bad(s),collision=require_diagram_boundary_collision(s);
 return E(IMP(A(check,V0,P0(R(Y))),IMP(A(bad,R(X),P1(R(Y))),A(collision,P0(V1),R(Y)))));
}
static Symbol extension_witness(DefinitionState*s) {
 Operations o=operations(s);Symbol ext=require_diagram_extension_at_trace(s),space=require_trace_space(s),len=require_list_length(s),color=require_four_coloring(s),trace=require_diagram_trace(s);
 return E(IMP(AND(IN(P1(R(Y)),U(space,U(len,V1))),AND(A(color,V0,P0(R(Y))),EQ(A(trace,R(X),P0(R(Y))),P1(R(Y))))),A(ext,R(X),P1(R(Y)))));
}
static Symbol seed_good_at(DefinitionState *s) {
 Operations o=operations(s);Symbol e=require_diagram_extension_at_trace(s),g=require_diagram_good_at_trace(s);
 return E(IMP(A(e,R(X),R(Y)),A(g,R(X),R(Y))));
}
static Symbol seed_good(DefinitionState *s) {
  Operations o=operations(s);Symbol e=require_diagram_extends(s),g=require_diagram_good(s);
  return E(IMP(A(e,R(X),R(Y)),A(g,R(X),R(Y))));
}
static Symbol matching_involution(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),n=require_to_nat(s),at=require_graph_apply(s);
  return E(IMP(A(m,R(X),R(Y)),AI(IN(B,L(U(n,R(X)))),EQ(A(at,L(R(Y)),A(at,L(R(Y)),B)),B))));
}
/* X=(length,family), Y=(trace,(direction,mask family)). */
/* X=(ring length,family), Y=(trace,palette). */
static Symbol palette_hit(DefinitionState *s) {
  Operations o=operations(s);Symbol closed=require_kempe_closed(s),
    perm=require_permutation_on(s),four=require_four_colors(s),rename=require_trace_palette(s);
  return E(IMP(AND(A(closed,V0,V1),AND(IN(P0(R(Y)),V1),A(perm,R(four),P1(R(Y))))),
    IN(A(rename,P0(R(Y)),P1(R(Y))),V1)));
}
/* Goodness travels backwards along any permitted palette step. The original
 * trace is explicitly valid; no inverse or trace normalization is assumed. */
static Symbol palette_good(DefinitionState *s) {
  Operations o=operations(s);Symbol good=require_diagram_good_at_trace(s),
    perm=require_permutation_on(s),four=require_four_colors(s),rename=require_trace_palette(s),
    space=require_trace_space(s),len=require_list_length(s);
  const DefinitionExpr *t=P0(R(Y)),*p=P1(R(Y));
  return E(IMP(AND(IN(t,U(space,U(len,V1))),AND(A(perm,R(four),p),
    A(good,R(X),A(rename,t,p)))),A(good,R(X),t)));
}
static Symbol cover_hit(DefinitionState *s) {
  Operations o=operations(s);
  Symbol closed=require_kempe_closed(s),nz=require_nonzero_colors(s),
    cover=require_matching_cover(s),active=require_trace_active(s),
    card=require_nat_cardinality(s),flip=require_trace_flip(s);
  const DefinitionExpr *t=P0(R(Y)),*d=P0(P1(R(Y))),*masks=P1(P1(R(Y)));
  const DefinitionExpr *covered=A(cover,U(card,A(active,t,d)),masks);
  return E(IMP(AND(A(closed,V0,V1),AND(IN(t,V1),AND(IN(d,R(nz)),covered))),
    EA(IN(B,L(masks)),IN(A(flip,L(t),PAIR(L(d),B)),L(V1)))));
}
/* X=diagram, Y=(trace,(direction,mask family)). GoodAtTrace is the raw
 * semantic predicate: validity is explicit, and no flip is silently clamped. */
static Symbol cover_good(DefinitionState *s) {
  Operations o=operations(s);
  Symbol good=require_diagram_good(s),raw=require_diagram_good_at_trace(s),
    normalize=require_to_trace(s),space=require_trace_space(s),len=require_list_length(s),
    nz=require_nonzero_colors(s),cover=require_matching_cover(s),
    card=require_nat_cardinality(s),active=require_trace_active(s),flip=require_trace_flip(s);
  const DefinitionExpr *input=P0(R(Y)),*t=U(normalize,input),
    *d=P0(P1(R(Y))),*masks=P1(P1(R(Y)));
  const DefinitionExpr *predecessors=AI(IN(B,L(masks)),
    A(raw,L(R(X)),A(flip,L(t),PAIR(L(d),B))));
  return E(IMP(AND(IN(t,U(space,U(len,V1))),AND(IN(d,R(nz)),
    AND(A(cover,U(card,A(active,t,d)),masks),predecessors))),A(good,R(X),input)));
}
/* The compiled semantic goodness is guarded by diagram/trace validity.
 * Only the selected flip or palette image needs to be a valid trace; closure
 * of the current Kempe family supplies that fact. */
static Symbol code_cover_good(DefinitionState*s){
 Operations o=operations(s);Symbol good=require_diagram_code_good(s),flip=require_trace_flip(s),
  cover=require_matching_cover(s),card=require_nat_cardinality(s),active=require_trace_active(s);
 const DefinitionExpr *t=P0(R(Y)),*d=P0(P1(R(Y))),*masks=P1(P1(R(Y)));
 return E(IMP(AND(IN(d,R(require_nonzero_colors(s))),
  AND(A(cover,U(card,A(active,t,d)),masks),AI(IN(B,L(masks)),A(good,L(R(X)),A(flip,L(t),PAIR(L(d),B)))))),A(good,R(X),t)));
}
static Symbol code_palette_good(DefinitionState*s){
 Operations o=operations(s);Symbol good=require_diagram_code_good(s),rename=require_trace_palette(s),perm=require_permutation_on(s);
 return E(IMP(AND(A(perm,R(require_four_colors(s)),P1(R(Y))),
  A(good,R(X),A(rename,P0(R(Y)),P1(R(Y))))),A(good,R(X),P0(R(Y)))));
}
/* X=(port count,matching), Y=selected port set. Closure is only required
 * on the actual carrier; bits outside the carrier have no effect. */
static Symbol matching_closure(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),
    select=require_matching_selection(s),n=require_to_nat(s),at=require_graph_apply(s);
  const DefinitionExpr *forward=AI(AND(IN(B,L(U(n,V0))),IN(B,L(R(Y)))),
    IN(A(at,L(V1),B),L(R(Y))));
  return E(IMP(AND(A(m,V0,V1),forward),A(select,V1,R(Y))));
}
/* X=(port count,matching), Y=left endpoint. The open chord interval uses
 * original port indices, exactly as the finite Catalan compiler does. */
static Symbol matching_chord(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),
    selected=require_matching_selection(s),n=require_to_nat(s),at=require_graph_apply(s),select=require_select(s);
  const DefinitionExpr *mate=A(at,V1,R(Y));
  const DefinitionExpr *inside=A(select,mate,IN(L(R(Y)),B));
  return E(IMP(AND(A(m,V0,V1),IN(R(Y),U(n,V0))),A(selected,V1,inside)));
}
static Symbol matching_complement(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),
    selected=require_matching_selection(s),n=require_to_nat(s),select=require_select(s);
  const DefinitionExpr *complement=A(select,U(n,V0),NOT(IN(B,L(R(Y)))));
  return E(IMP(A(m,V0,V1),EQ(A(selected,V1,R(Y)),A(selected,V1,complement))));
}
static Symbol conjugate_value(DefinitionState *s) {
  Operations o=operations(s);Symbol conj=require_graph_conjugate(s),at=require_graph_apply(s),inj=require_injective_function(s),dom=require_function_domain(s);
  return E(IMP(AND(U(inj,V0),IN(R(Y),U(dom,V0))),
    EQ(A(at,A(conj,V0,V1),A(at,V0,R(Y))),A(at,V0,A(at,V1,R(Y))))));
}
static Symbol conjugate_domain(DefinitionState *s) {
  Operations o=operations(s);Symbol conj=require_graph_conjugate(s),dom=require_function_domain(s),im=require_function_image(s);
  return E(EQ(U(dom,A(conj,R(X),R(Y))),U(im,R(X))));
}
static Symbol conjugate_function(DefinitionState *s) {
  Operations o=operations(s);Symbol conj=require_graph_conjugate(s),fn=require_function(s);
  return E(U(fn,A(conj,R(X),R(Y))));
}
static Symbol relabel_map_challenge(DefinitionState *s,bool values) {
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),relabel=require_map_relabel(s),
    inj=require_injective_function(s),domain=require_function_domain(s),image=require_function_image(s),
    conjugate=require_graph_conjugate(s),at=require_graph_apply(s),darts=require_map_darts(s),
    edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s);
  const DefinitionExpr *m=V0,*h=V1,*carrier=P0(m),*new_map=A(relabel,m,h);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(inj,h),EQ(U(domain,h),carrier)));
  const DefinitionExpr *e=U(edge,new_map),*n=U(node,new_map),*f=U(face,new_map);
  if(values){
    const DefinitionExpr *x=R(Y),*hx=A(at,h,x);
    const DefinitionExpr *ep=EQ(A(at,e,hx),A(at,h,A(at,U(edge,m),x))),
      *np=EQ(A(at,n,hx),A(at,h,A(at,U(node,m),x))),*fp=EQ(A(at,f,hx),A(at,h,A(at,U(face,m),x)));
    return E(IMP(AND(guard,IN(x,carrier)),AND(ep,AND(np,fp))));
  }
  const DefinitionExpr *fields=P1(m),*nf=P1(fields);
  const DefinitionExpr *ep=EQ(e,A(conjugate,h,P0(fields))),*np=EQ(n,A(conjugate,h,P0(nf))),
    *fp=EQ(f,A(conjugate,h,P1(nf))),*dp=EQ(U(darts,new_map),U(image,h));
  return E(IMP(guard,AND(U(valid,new_map),AND(dp,AND(ep,AND(np,fp))))));
}
static Symbol relabel_map_valid(DefinitionState *s){return relabel_map_challenge(s,false);}
static Symbol relabel_map_values(DefinitionState *s){return relabel_map_challenge(s,true);}
static Symbol relabel_map_empty(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),relabel=require_map_relabel(s),
    empty=require_empty_finite_map(s);
  const DefinitionExpr *m=A(relabel,R(empty),ZERO);
  return E(AND(U(valid,m),EQ(m,R(empty))));
}
static Symbol relabel_map_identity(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),relabel=require_map_relabel(s),
    graph=require_function_graph(s),at=require_graph_apply(s),edge=require_map_edge(s),
    node=require_map_node(s),face=require_map_face(s);
  const DefinitionExpr *d=P0(R(X)),*m=A(relabel,R(X),A(graph,d,B));
  const DefinitionExpr *e=EQ(A(at,U(edge,m),R(Y)),A(at,U(edge,R(X)),R(Y))),
    *n=EQ(A(at,U(node,m),R(Y)),A(at,U(node,R(X)),R(Y))),
    *f=EQ(A(at,U(face,m),R(Y)),A(at,U(face,R(X)),R(Y)));
  return E(IMP(U(valid,R(X)),AND(U(valid,m),IMP(IN(R(Y),d),AND(e,AND(n,f))))));
}
static Symbol relabel_orbit_statement(DefinitionState *s,bool counts) {
  Operations o=operations(s);Symbol inj=require_injective_function(s),domain=require_function_domain(s),
    image=require_function_image(s),conjugate=require_graph_conjugate(s),perm=require_permutation_on(s),
    orbit=require_finite_orbit(s),at=require_graph_apply(s),setImage=definition_symbol(s,"set.Image");
  const DefinitionExpr *h=V0,*p=V1,*d=U(domain,h),*r=U(image,h),*q=A(conjugate,h,p),
    *x=R(Y),*old=A(orbit,PAIR(d,p),x),*newOrbit=A(orbit,PAIR(r,q),A(at,h,x));
  const DefinitionExpr *guard=AND(U(inj,h),AND(A(perm,d,p),IN(x,d)));
  if(counts){
    Symbol card=require_nat_cardinality(s);
    return E(IMP(guard,EQ(U(card,newOrbit),U(card,old))));
  }
  return E(IMP(guard,EQ(newOrbit,A(setImage,old,A(at,L(h),B)))));
}
static Symbol relabel_orbit(DefinitionState *s){return relabel_orbit_statement(s,false);}
static Symbol relabel_orbit_cardinality(DefinitionState *s){return relabel_orbit_statement(s,true);}
static Symbol relabel_component(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),relabel=require_map_relabel(s),
    inj=require_injective_function(s),domain=require_function_domain(s),component=require_map_component(s),
    at=require_graph_apply(s),setImage=definition_symbol(s,"set.Image");
  const DefinitionExpr *m=V0,*h=V1,*d=P0(m),*x=R(Y),*r=A(relabel,m,h);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(inj,h),EQ(U(domain,h),d)));
  return E(IMP(AND(guard,IN(x,d)),
    EQ(A(component,r,A(at,h,x)),A(setImage,A(component,m,x),A(at,L(h),B)))));
}
static Symbol relabel_family(DefinitionState *s,bool components) {
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),relabel=require_map_relabel(s),
    inj=require_injective_function(s),domain=require_function_domain(s),image=require_function_image(s),
    conjugate=require_graph_conjugate(s),perm=require_permutation_on(s),families=require_orbit_family(s),
    mapFamilies=require_map_components(s),at=require_graph_apply(s),setImage=definition_symbol(s,"set.Image"),
    card=require_cardinality(s);
  const DefinitionExpr *h=components?V1:V0,*p=V1,*m=V0,*d=U(domain,h),*r=U(image,h);
  const DefinitionExpr *guard=components?AND(U(valid,m),AND(U(inj,h),EQ(d,P0(m)))):AND(U(inj,h),A(perm,d,p));
  const DefinitionExpr *old=components?U(mapFamilies,m):A(families,d,p),
    *newFamily=components?U(mapFamilies,A(relabel,m,h)):A(families,r,A(conjugate,h,p));
  const DefinitionExpr *mapped=A(setImage,old,A(setImage,B,A(at,L(L(h)),B)));
  return E(IMP(guard,AND(EQ(newFamily,mapped),EQ(U(card,newFamily),U(card,old)))));
}
static Symbol relabel_orbit_family(DefinitionState *s){return relabel_family(s,false);}
static Symbol relabel_component_family(DefinitionState *s){return relabel_family(s,true);}
static Symbol clamp_map_coloring(DefinitionState *s,bool point){
  Operations o=operations(s);Symbol darts=require_map_darts(s),at=require_graph_apply(s),
    graph=require_function_graph(s),clamp=require_to_four_color(s),coloring=require_map_coloring(s),
    function=require_function(s),finite=require_finite(s),domain=require_function_domain(s);
  const DefinitionExpr *m=point?V0:R(X),*k=point?V1:R(Y),*d=U(darts,m),
    *body=U(clamp,A(at,L(k),B)),*restricted=A(graph,d,body);
  if(point){
    const DefinitionExpr *x=R(Y);
    return E(IMP(IN(x,d),EQ(U(clamp,A(at,restricted,x)),U(clamp,A(at,k,x)))));
  }
  return E(AND(U(function,restricted),AND(U(finite,restricted),AND(EQ(U(domain,restricted),d),
    IMP(A(coloring,m,k),A(coloring,m,restricted))))));
}
static Symbol clamp_map_value(DefinitionState *s){return clamp_map_coloring(s,true);}
static Symbol clamp_map_finite(DefinitionState *s){return clamp_map_coloring(s,false);}
static Symbol map_coloring_node(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),
    edge=require_map_edge(s),node=require_map_node(s),at=require_graph_apply(s),
    clamp=require_to_four_color(s),coloring=require_map_coloring(s);
  const DefinitionExpr *m=R(X),*color=R(Y),*d=U(darts,m),*e=L(U(edge,m)),*n=L(U(node,m));
  const DefinitionExpr *here=U(clamp,A(at,L(color),B)),*across=U(clamp,A(at,L(color),A(at,e,B)));
  const DefinitionExpr *next=U(clamp,A(at,L(color),A(at,e,A(at,n,B))));
  const DefinitionExpr *nodeForm=AI(IN(B,L(d)),AND(EQ(next,here),NOT(EQ(across,here))));
  return E(IMP(U(valid,m),EQ(A(coloring,m,color),nodeForm)));
}
static Symbol map_coloring_node_nonfixed(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),
    node=require_map_node(s),at=require_graph_apply(s),coloring=require_map_coloring(s);
  const DefinitionExpr *m=V0,*k=V1,*x=R(Y);
  const DefinitionExpr *guard=AND(AND(U(valid,m),A(coloring,m,k)),IN(x,U(darts,m)));
  return E(IMP(guard,NOT(EQ(A(at,U(node,m),x),x))));
}
static Symbol map_paired_coloring_restrict(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
    walk=require_map_paired_walkup(s),coloring=require_map_coloring(s);
  const DefinitionExpr *m=V0,*z=V1,*k=R(Y);
  const DefinitionExpr *base=AND(AND(U(valid,m),U(plain,m)),IN(z,P0(m)));
  return E(IMP(AND(base,A(coloring,m,k)),A(coloring,A(walk,m,z),k)));
}
static Symbol map_paired_coloring_lift(DefinitionState *s,bool fixed){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
    walk=require_map_paired_walkup(s),reduced=require_map_paired_perimeter(s),at=require_graph_apply(s),
    darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),
    cons=require_list_cons(s),list=require_to_list(s),range=require_function_image(s),typed=require_is_list(s),
    perimeter=require_map_node_perimeter(s),quasi=require_map_quasicubic(s),coloring=require_map_coloring(s),
    clamp=require_to_four_color(s),xor=require_four_color_xor(s),last=require_list_last_or(s);
  const DefinitionExpr *m=V0,*z=V1,*tail=P0(R(Y)),*k=fixed?P0(P1(R(Y))):P1(R(Y));
  const DefinitionExpr *d=fixed?U(clamp,P1(P1(R(Y)))):ZERO;
  const DefinitionExpr *n=U(node,m),*ez=A(at,U(edge,m),z),*fz=A(at,U(face,m),z),*nz=A(at,n,z),*nez=A(at,n,ez);
  const DefinitionExpr *old=A(cons,z,A(cons,nz,tail)),*h=A(walk,m,z),*r=A(reduced,R(X),tail),*live=U(darts,h);
  const DefinitionExpr *base=AND(AND(U(valid,m),U(plain,m)),IN(z,P0(m)));
  const DefinitionExpr *nonfixed=AND(NOT(EQ(nz,z)),NOT(EQ(nez,ez)));
  const DefinitionExpr *geometry=AND(U(typed,tail),AND(A(perimeter,m,old),A(quasi,m,old)));
  const DefinitionExpr *selected=fixed?EQ(fz,z):NOT(IN(fz,U(range,U(list,old))));
  const DefinitionExpr *boundary=AND(AND(base,AND(nonfixed,geometry)),selected);
  const DefinitionExpr *a=U(clamp,A(at,k,A(last,r,ZERO))),*b=U(clamp,A(at,k,nez)),*c=U(clamp,A(at,k,fz));
  const DefinitionExpr *guard=fixed?NOT(EQ(d,ZERO)):NOT(EQ(A(xor,a,b),A(xor,b,c)));
  const DefinitionExpr *agreement=AI(IN(B,L(L(live))),EQ(U(clamp,A(at,L(B),B)),U(clamp,A(at,L(L(k)),B))));
  const DefinitionExpr *diff=EQ(A(xor,U(clamp,A(at,B,L(z))),U(clamp,A(at,B,L(ez)))),L(d));
  const DefinitionExpr *proof=fixed?AND(agreement,diff):agreement;
  return E(IMP(AND(boundary,AND(A(coloring,h,k),guard)),EA(A(coloring,L(m),B),proof)));
}
static Symbol map_paired_coloring_lift_fixed(DefinitionState *s){return map_paired_coloring_lift(s,true);}
static Symbol map_paired_coloring_lift_external(DefinitionState *s){return map_paired_coloring_lift(s,false);}
static Symbol map_paired_coloring_trace(DefinitionState *s,bool fixed,bool prefix){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
    walk=require_map_paired_walkup(s),reduced=require_map_paired_perimeter(s),at=require_graph_apply(s),
    darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),
    cons=require_list_cons(s),list=require_to_list(s),range=require_function_image(s),typed=require_is_list(s),
    perimeter=require_map_node_perimeter(s),quasi=require_map_quasicubic(s),coloring=require_map_coloring(s),
    clamp=require_to_four_color(s),xor=require_four_color_xor(s),last=require_list_last_or(s),
    colorWord=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),trace=require_color_incoming_trace(s);
  const DefinitionExpr *m=V0,*z=V1,*tail=P0(R(Y)),*k=P0(P1(R(Y))),*j=prefix?P1(R(Y)):P1(P1(R(Y)));
  const DefinitionExpr *n=U(node,m),*ez=A(at,U(edge,m),z),*fz=A(at,U(face,m),z),*nz=A(at,n,z),*nez=A(at,n,ez);
  const DefinitionExpr *inner=A(cons,nz,tail),*old=A(cons,z,inner),*h=A(walk,m,z),*r=A(reduced,R(X),tail);
  const DefinitionExpr *base=AND(AND(U(valid,m),U(plain,m)),IN(z,P0(m)));
  const DefinitionExpr *nonfixed=AND(NOT(EQ(nz,z)),NOT(EQ(nez,ez)));
  const DefinitionExpr *geometry=AND(U(typed,tail),AND(A(perimeter,m,old),A(quasi,m,old)));
  const DefinitionExpr *selected=fixed?EQ(fz,z):NOT(IN(fz,U(range,U(list,old))));
  const DefinitionExpr *boundary=AND(AND(base,AND(nonfixed,geometry)),selected);
  const DefinitionExpr *agreement=AI(IN(B,L(U(darts,h))),EQ(U(clamp,A(at,L(k),B)),U(clamp,A(at,L(j),B))));
  const DefinitionExpr *given=AND(boundary,AND(A(coloring,m,k),agreement));
  const DefinitionExpr *oldTrace=U(trace,A(colorWord,old,k)),*newTrace=U(trace,A(colorWord,r,j));
  if(fixed){
    const DefinitionExpr *d=A(xor,U(clamp,A(at,k,z)),U(clamp,A(at,k,ez)));
    return E(IMP(given,EQ(oldTrace,A(cons,d,A(cons,d,newTrace)))));
  }
  const DefinitionExpr *a=U(clamp,A(at,j,A(last,r,ZERO))),*b=U(clamp,A(at,j,nez)),*c=U(clamp,A(at,j,fz));
  const DefinitionExpr *d0=A(xor,a,b),*d1=A(xor,b,c);
  const DefinitionExpr *rest=A(require_color_incoming_from(s),A(colorWord,inner,j),c);
  const DefinitionExpr *reducedShape=EQ(newTrace,A(cons,d0,A(cons,d1,rest)));
  if(prefix)return E(IMP(boundary,reducedShape));
  return E(IMP(given,AND(reducedShape,EQ(oldTrace,A(cons,A(xor,d0,d1),rest)))));
}
static Symbol map_paired_trace_fixed(DefinitionState *s){return map_paired_coloring_trace(s,true,false);}
static Symbol map_paired_trace_external(DefinitionState *s){return map_paired_coloring_trace(s,false,false);}
static Symbol map_paired_trace_external_prefix(DefinitionState *s){return map_paired_coloring_trace(s,false,true);}
/* X=(map,selected dart), Y=(tail,coloring). The selection and geometry
 * come from the paired reduction, with the same coloring on both sides. */
static Symbol map_perimeter_trace_shapes(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
    walk=require_map_paired_walkup(s),reduced=require_map_paired_perimeter(s),at=require_graph_apply(s),
    edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),cons=require_list_cons(s),
    list=require_to_list(s),range=require_function_image(s),typed=require_is_list(s),
    perimeter=require_map_node_perimeter(s),quasi=require_map_quasicubic(s),coloring=require_map_coloring(s),
    clamp=require_to_four_color(s),xor=require_four_color_xor(s),last=require_list_last_or(s),nz=require_nonzero_colors(s),
    word=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),trace=require_color_incoming_trace(s),
    family=require_map_incoming_trace_family(s),from=require_color_incoming_from(s);
  const DefinitionExpr *m=V0,*z=V1,*tail=P0(R(Y)),*k=P1(R(Y)),*seed=PAIR(m,z);
  const DefinitionExpr *n=U(node,m),*ez=A(at,U(edge,m),z),*fz=A(at,U(face,m),z),*nx=A(at,n,z),*ne=A(at,n,ez);
  const DefinitionExpr *inner=A(cons,nx,tail),*old=A(cons,z,inner),*h=A(walk,m,z),*r=A(reduced,seed,tail);
  const DefinitionExpr *base=AND(AND(U(valid,m),U(plain,m)),IN(z,P0(m)));
  const DefinitionExpr *nonfixed=AND(NOT(EQ(nx,z)),NOT(EQ(ne,ez)));
  const DefinitionExpr *geometry=AND(U(typed,tail),AND(A(perimeter,m,old),A(quasi,m,old)));
  const DefinitionExpr *fixed=EQ(fz,z),*external=NOT(IN(fz,U(range,U(list,old))));
  const DefinitionExpr *boundary=AND(AND(base,AND(nonfixed,geometry)),OR(fixed,external));
  const DefinitionExpr *colors=AND(A(coloring,m,k),AND(U(valid,h),AND(A(perimeter,h,r),A(coloring,h,k))));
  const DefinitionExpr *t=U(trace,A(word,old,k)),*u=U(trace,A(word,r,k));
  const DefinitionExpr *d=A(xor,U(clamp,A(at,k,z)),U(clamp,A(at,k,ez)));
  const DefinitionExpr *a=U(clamp,A(at,k,A(last,r,ZERO))),*b=U(clamp,A(at,k,ne)),*c=U(clamp,A(at,k,fz));
  const DefinitionExpr *d0=A(xor,a,b),*d1=A(xor,b,c),*suffix=A(from,A(word,inner,k),c);
  const DefinitionExpr *dup=AND(EQ(t,A(cons,d,A(cons,d,u))),IN(d,R(nz)));
  const DefinitionExpr *after=EQ(u,A(cons,d0,A(cons,d1,suffix))),*before=EQ(t,A(cons,A(xor,d0,d1),suffix));
  const DefinitionExpr *apart=AND(IN(d0,R(nz)),AND(IN(d1,R(nz)),NOT(EQ(d0,d1))));
  const DefinitionExpr *steps=AND(IMP(fixed,dup),IMP(NOT(fixed),AND(after,AND(before,apart))));
  return E(IMP(AND(boundary,colors),AND(IN(t,A(family,m,old)),AND(IN(u,A(family,h,r)),steps))));
}
/* X=(map,selected dart), Y=(tail,(coloring,direction)). */
static Symbol map_perimeter_branch_switch(DefinitionState *s,bool fixed){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
    walk=require_map_paired_walkup(s),reduced=require_map_paired_perimeter(s),at=require_graph_apply(s),
    edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),cons=require_list_cons(s),
    typed=require_is_list(s),perimeter=require_map_node_perimeter(s),quasi=require_map_quasicubic(s),
    coloring=require_map_coloring(s),nz=require_nonzero_colors(s),
    word=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),trace=require_color_incoming_trace(s),
    family=require_map_incoming_trace_family(s),sw=require_trace_switch_witness(s),
    list=require_to_list(s),range=require_function_image(s);
  const DefinitionExpr *m=V0,*z=V1,*tail=P0(R(Y)),*k=P0(P1(R(Y))),*d=P1(P1(R(Y))),*seed=PAIR(m,z);
  const DefinitionExpr *n=U(node,m),*ez=A(at,U(edge,m),z),*fz=A(at,U(face,m),z),*nx=A(at,n,z),*ne=A(at,n,ez);
  const DefinitionExpr *old=A(cons,z,A(cons,nx,tail)),*h=A(walk,m,z),*r=A(reduced,seed,tail);
  const DefinitionExpr *base=AND(AND(U(valid,m),U(plain,m)),IN(z,P0(m)));
  const DefinitionExpr *nonfixed=AND(NOT(EQ(nx,z)),NOT(EQ(ne,ez)));
  const DefinitionExpr *geometry=AND(U(typed,tail),AND(A(perimeter,m,old),A(quasi,m,old)));
  const DefinitionExpr *selected=fixed?EQ(fz,z):NOT(IN(fz,U(range,U(list,old))));
  const DefinitionExpr *boundary=AND(AND(base,AND(nonfixed,geometry)),selected);
  const DefinitionExpr *colors=AND(A(coloring,m,k),AND(U(valid,h),AND(A(perimeter,h,r),A(coloring,h,k))));
  const DefinitionExpr *t=U(trace,A(word,old,k)),*u=U(trace,A(word,r,k));
  const DefinitionExpr *oldSwitch=A(sw,A(family,m,old),PAIR(t,d)),*smaller=A(sw,A(family,h,r),PAIR(u,d));
  return E(IMP(AND(boundary,AND(colors,AND(IN(d,R(nz)),smaller))),oldSwitch));
}
static Symbol map_perimeter_fixed_switch(DefinitionState *s){return map_perimeter_branch_switch(s,true);}
static Symbol map_perimeter_external_switch(DefinitionState *s){return map_perimeter_branch_switch(s,false);}
/* X=(map,ring), Y=((trace,direction),(dart,(turn,(tail,coloring)))). */
static Symbol map_perimeter_switch_step(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
    walk=require_map_paired_walkup(s),reduced=require_map_paired_perimeter(s),at=require_graph_apply(s),
    edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),cons=require_list_cons(s),
    typed=require_is_list(s),perimeter=require_map_node_perimeter(s),quasi=require_map_quasicubic(s),
    coloring=require_map_coloring(s),nz=require_nonzero_colors(s),list=require_to_list(s),range=require_function_image(s),
    word=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),trace=require_color_incoming_trace(s),
    family=require_map_incoming_trace_family(s),sw=require_trace_switch_witness(s),rotate=require_list_rotate_by(s),len=require_list_length(s);
  const DefinitionExpr *m=V0,*r=V1,*t=P0(P0(R(Y))),*d=P1(P0(R(Y))),*pick=P1(R(Y));
  const DefinitionExpr *z=P0(pick),*i=P0(P1(pick)),*tail=P0(P1(P1(pick))),*k=P1(P1(P1(pick))),*seed=PAIR(m,z);
  const DefinitionExpr *n=U(node,m),*ez=A(at,U(edge,m),z),*fz=A(at,U(face,m),z),*nx=A(at,n,z),*ne=A(at,n,ez);
  const DefinitionExpr *old=A(cons,z,A(cons,nx,tail)),*h=A(walk,m,z),*red=A(reduced,seed,tail);
  const DefinitionExpr *given=AND(U(valid,m),AND(U(plain,m),AND(U(typed,r),A(perimeter,m,r))));
  const DefinitionExpr *start=AND(IN(t,A(family,m,r)),IN(d,R(nz)));
  const DefinitionExpr *tOld=U(trace,A(word,old,k)),*tSmall=U(trace,A(word,red,k));
  const DefinitionExpr *turn=AND(IN(i,U(len,r)),AND(EQ(A(rotate,r,i),old),EQ(A(rotate,t,i),tOld)));
  const DefinitionExpr *nonfixed=AND(NOT(EQ(nx,z)),NOT(EQ(ne,ez)));
  const DefinitionExpr *geometry=AND(U(typed,tail),AND(A(perimeter,m,old),A(quasi,m,old)));
  const DefinitionExpr *branch=OR(EQ(fz,z),NOT(IN(fz,U(range,U(list,old)))));
  const DefinitionExpr *chosen=AND(AND(IN(z,P0(m)),AND(nonfixed,geometry)),branch);
  const DefinitionExpr *colors=AND(A(coloring,m,k),AND(U(valid,h),AND(A(perimeter,h,red),A(coloring,h,k))));
  const DefinitionExpr *smaller=A(sw,A(family,h,red),PAIR(tSmall,d));
  return E(IMP(AND(given,AND(start,AND(turn,AND(chosen,AND(colors,smaller))))),A(sw,A(family,m,r),PAIR(t,d))));
}
/* X=(map,ring), Y=(incoming trace,direction). */
static Symbol map_incoming_trace_family_switch_typed(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),planar=require_map_planar(s),
    typed=require_is_list(s),perimeter=require_map_node_perimeter(s),quasi=require_map_quasicubic(s),
    nz=require_nonzero_colors(s),family=require_map_incoming_trace_family(s),sw=require_trace_switch_witness(s);
  const DefinitionExpr *m=V0,*r=V1,*t=P0(R(Y)),*d=P1(R(Y)),*traces=A(family,m,r);
  const DefinitionExpr *given=AND(U(valid,m),AND(U(plain,m),U(planar,m)));
  const DefinitionExpr *ring=AND(U(typed,r),AND(A(perimeter,m,r),AND(A(quasi,m,r),AND(IN(t,traces),IN(d,R(nz))))));
  return E(IMP(AND(given,ring),A(sw,traces,PAIR(t,d))));
}
static Symbol map_incoming_trace_family_switch(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),planar=require_map_planar(s),
    perimeter=require_map_node_perimeter(s),quasi=require_map_quasicubic(s),nz=require_nonzero_colors(s),
    family=require_map_incoming_trace_family(s),sw=require_trace_switch_witness(s);
  const DefinitionExpr *m=V0,*r=V1,*t=P0(R(Y)),*d=P1(R(Y)),*traces=A(family,m,r);
  const DefinitionExpr *given=AND(U(valid,m),AND(U(plain,m),U(planar,m)));
  const DefinitionExpr *geometry=AND(A(perimeter,m,r),A(quasi,m,r)),*input=AND(IN(t,traces),IN(d,R(nz)));
  return E(IMP(AND(given,AND(geometry,input)),A(sw,traces,PAIR(t,d))));
}
static Symbol map_perimeter_kempe_closed(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),planar=require_map_planar(s),
    perimeter=require_map_node_perimeter(s),quasi=require_map_quasicubic(s),closed=require_kempe_closed(s),
    family=require_map_trace_family(s),len=require_list_length(s);
  const DefinitionExpr *m=R(X),*r=R(Y);
  const DefinitionExpr *map=AND(U(valid,m),AND(U(plain,m),U(planar,m))),*ring=AND(A(perimeter,m,r),A(quasi,m,r));
  return E(IMP(AND(map,ring),A(closed,U(len,r),A(family,m,r))));
}
/* X=(map,ring), Y=(diagram,trace). */
static Symbol map_perimeter_good_trace_hit(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),planar=require_map_planar(s),
    perimeter=require_map_node_perimeter(s),quasi=require_map_quasicubic(s),good=require_diagram_good_at_trace(s),
    ext=require_diagram_extension_at_trace(s),family=require_map_trace_family(s),len=require_list_length(s);
  const DefinitionExpr *m=V0,*r=V1,*diagram=P0(R(Y)),*t=P1(R(Y)),*traces=A(family,m,r);
  const DefinitionExpr *map=AND(U(valid,m),AND(U(plain,m),U(planar,m))),*ring=AND(A(perimeter,m,r),A(quasi,m,r));
  const DefinitionExpr *size=EQ(U(len,r),U(len,P1(diagram))),*premise=AND(IN(t,traces),A(good,diagram,t));
  return E(IMP(AND(AND(map,ring),AND(size,premise)),EA(IN(B,L(traces)),A(ext,L(diagram),B))));
}
/* X=(map,ring), Y=boundary seed. */
static Symbol map_disk_seed(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),normal=require_to_list(s),image=require_function_image(s),
    node=require_map_node(s),inverse=require_inverse(s),at=require_graph_apply(s),disk=require_map_disk_node_region(s),darts=require_map_darts(s);
  const DefinitionExpr *m=V0,*r=V1,*seed=R(Y),*start=A(at,U(inverse,U(node,m)),seed),*rim=U(image,U(normal,r));
  const DefinitionExpr *given=AND(U(valid,m),AND(IN(seed,rim),IN(seed,U(darts,m))));
  return E(IMP(given,IN(start,A(disk,m,r))));
}
/* X=(map,ring), Y=(from,to). */
static Symbol map_disk_step(DefinitionState *s){
  Operations o=operations(s);Symbol disk=require_map_disk_node_region(s),darts=require_map_darts(s),link=require_map_disk_link(s);
  const DefinitionExpr *m=V0,*r=V1,*x=P0(R(Y)),*y=P1(R(Y)),*region=A(disk,m,r);
  return E(IMP(AND(IN(x,region),AND(IN(y,U(darts,m)),A(link,PAIR(m,r),PAIR(x,y)))),IN(y,region)));
}
static Symbol map_disk_node_closed(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),disk=require_map_disk_node_region(s),darts=require_map_darts(s),
    normal=require_to_list(s),image=require_function_image(s),closed=require_closed_under(s),node=require_map_node(s),inv=require_inverse(s);
  const DefinitionExpr *m=V0,*r=V1,*rim=U(image,U(normal,r)),*region=A(disk,m,r),*n=U(node,m);
  const DefinitionExpr *guard=AND(U(valid,m),SUBSET(rim,U(darts,m)));
  return E(IMP(guard,AND(SUBSET(rim,region),AND(A(closed,region,n),A(closed,region,U(inv,n))))));
}
/* X=(map,ring), Y is a candidate disk node region. */
static Symbol map_disk_node_least(DefinitionState *s){
  Operations o=operations(s);Symbol disk=require_map_disk_node_region(s),darts=require_map_darts(s),
    norm=require_to_list(s),image=require_function_image(s),node=require_map_node(s),inv=require_inverse(s),
    at=require_graph_apply(s),link=require_map_disk_link(s);
  const DefinitionExpr *m=V0,*r=V1,*a=R(Y),*D=U(darts,m),*rim=U(image,U(norm,r));
  const DefinitionExpr *start=A(at,U(inv,L(U(node,m))),B),*x=P0(B),*y=P1(B);
  const DefinitionExpr *seeds=AI(IN(B,L(rim)),IN(start,L(a)));
  const DefinitionExpr *step=AI(AND(IN(x,L(a)),IN(y,L(D))),IMP(A(link,L(PAIR(m,r)),B),IN(y,L(a))));
  return E(IMP(AND(seeds,step),SUBSET(A(disk,m,r),a)));
}
/* X=(map,(outer ring,inner ring)). */
static Symbol map_disk_node_nesting(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),disk=require_map_disk_node_region(s),
    darts=require_map_darts(s),normal=require_to_list(s),image=require_function_image(s);
  const DefinitionExpr *m=V0,*p=P0(V1),*q=P1(V1),*P=A(disk,m,p),*Q=A(disk,m,q);
  const DefinitionExpr *a=U(image,U(normal,p)),*b=U(image,U(normal,q));
  const DefinitionExpr *outside=AI(AND(IN(B,L(a)),NOT(IN(B,L(b)))),NOT(IN(B,L(Q))));
  const DefinitionExpr *guard=AND(U(valid,m),AND(SUBSET(a,U(darts,m)),AND(SUBSET(b,P),outside)));
  return E(IMP(guard,SUBSET(Q,P)));
}
/* X=(map,(node perimeter,rlink ring)). */
static Symbol map_disk_node_kernel_side(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),disk=require_map_disk_node_region(s),
    plain=require_map_plain(s),planar=require_map_planar(s),connected=require_map_connected(s),outer=require_map_simple_ring(s),
    simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),normal=require_to_list(s),
    image=require_function_image(s),reverse=require_map_mirror_ring(s),kernel=require_map_ring_kernel(s);
  const DefinitionExpr *m=V0,*p=P0(V1),*q=P1(V1),*rim=U(image,U(normal,q)),*k=A(kernel,m,p);
  const DefinitionExpr *rings=AND(A(outer,m,p),AND(A(simple,m,q),AND(A(proper,m,q),SUBSET(rim,k))));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(U(plain,m),AND(U(connected,m),rings))));
  return E(IMP(guard,OR(SUBSET(A(disk,m,q),k),SUBSET(A(disk,m,A(reverse,m,q)),k))));
}
static Symbol map_disk_node_rim_invariance(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),disk=require_map_disk_node_region(s),
    norm=require_to_list(s),range=require_function_image(s),darts=require_map_darts(s);
  const DefinitionExpr *m=V0,*p=P0(V1),*q=P1(V1),*a=U(range,U(norm,p)),*b=U(range,U(norm,q));
  const DefinitionExpr *guard=AND(U(valid,m),AND(SUBSET(a,U(darts,m)),EQ(a,b)));
  return E(IMP(guard,EQ(A(disk,m,p),A(disk,m,q))));
}
/* X=(map,(first ring,second ring)). */
static Symbol map_disk_rim_invariance(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),norm=require_to_list(s),
    range=require_function_image(s),node=require_map_disk_node_region(s),edge=require_map_disk_edge_interior(s),
    band=require_map_face_band(s),strict=require_map_disk_face_interior(s);
  const DefinitionExpr *m=V0,*p=P0(V1),*q=P1(V1),*a=U(range,U(norm,p)),*b=U(range,U(norm,q));
  const DefinitionExpr *guard=AND(U(valid,m),AND(SUBSET(a,U(darts,m)),EQ(a,b)));
  const DefinitionExpr *out=AND(EQ(A(node,m,p),A(node,m,q)),AND(EQ(A(edge,m,p),A(edge,m,q)),
    AND(EQ(A(band,m,p),A(band,m,q)),EQ(A(strict,m,p),A(strict,m,q)))));
  return E(IMP(guard,out));
}
/* X=(map,ring), Y=(departure,destination). */
static Symbol map_disk_rlink_side(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),disk=require_map_disk_node_region(s),
    planar=require_map_planar(s),plain=require_map_plain(s),simple=require_map_simple_rlink_ring(s),
    norm=require_to_list(s),range=require_function_image(s),face=require_map_face_orbit(s),link=require_map_rlink(s),
    disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *m=V0,*r=V1,*q=A(disk,m,r),*x=P0(R(Y)),*y=P1(R(Y)),*rim=U(range,U(norm,r));
  const DefinitionExpr *geom=AND(U(valid,m),AND(U(planar,m),AND(U(plain,m),A(simple,m,r))));
  const DefinitionExpr *data=AND(A(link,m,R(Y)),AND(NOT(IN(x,rim)),A(disjoint,A(face,m,y),rim)));
  return E(IMP(AND(geom,data),EQ(IN(x,q),IN(y,q))));
}
/* X=(map,(cut ring,walk)), Y is a walk member on the selected side. */
static Symbol map_disk_rlink_arc_side(DefinitionState *s,bool outside){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),disk=require_map_disk_node_region(s),
    planar=require_map_planar(s),plain=require_map_plain(s),simple=require_map_simple_rlink_ring(s),
    norm=require_to_list(s),range=require_function_image(s),face=require_map_face_orbit(s),link=require_map_rlink(s),
    len=require_list_length(s),at=require_graph_apply(s),path=require_list_path(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *m=V0,*r=P0(V1),*w=P1(V1),*n=U(norm,w),*q=A(disk,m,r);
  const DefinitionExpr *rim=U(range,U(norm,r)),*points=U(range,n);
  const DefinitionExpr *geom=AND(U(valid,m),AND(U(planar,m),AND(U(plain,m),A(simple,m,r))));
  const DefinitionExpr *walk=A(path,w,A(link,L(m),B));
  const DefinitionExpr *faces=AI(AND(IN(B,L(U(len,w))),NOT(EQ(B,ZERO))),A(disjoint,A(face,L(m),A(at,L(n),B)),L(rim)));
  const DefinitionExpr *side=IN(R(Y),q),*witness=AND(IN(R(Y),points),outside?NOT(side):side);
  const DefinitionExpr *data=AND(walk,AND(A(disjoint,points,rim),AND(faces,witness)));
  return E(IMP(AND(geom,data),outside?A(disjoint,points,q):SUBSET(points,q)));
}
static Symbol map_disk_rlink_arc_outside(DefinitionState *s){return map_disk_rlink_arc_side(s,true);}
static Symbol map_disk_rlink_arc_inside(DefinitionState *s){return map_disk_rlink_arc_side(s,false);}
static Symbol map_disk_contour_values(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),step=require_map_disk_contour_step(s),closed=require_closed_under(s),
    darts=require_map_darts(s),normal=require_to_list(s),image=require_function_image(s),
    node=require_map_node(s),face=require_map_face(s),inv=require_inverse(s),at=require_graph_apply(s);
  const DefinitionExpr *m=V0,*r=V1,*d=U(darts,m),*k=A(step,m,r);
  const DefinitionExpr *test=IN(B,L(U(image,U(normal,r)))),*value=A(at,L(k),B);
  const DefinitionExpr *n=L(U(inv,U(node,m))),*f=L(U(face,m));
  const DefinitionExpr *rows=AI(IN(B,L(d)),AND(IMP(test,EQ(value,A(at,n,B))),IMP(NOT(test),EQ(value,A(at,f,B)))));
  return E(IMP(U(valid,m),AND(A(closed,d,k),rows)));
}
/* X=(map,ring), Y=(ring index,ring index). */
static Symbol map_ring_face_indices(DefinitionState *s,bool node){
  Operations o=operations(s);Symbol orbit=require_map_face_orbit(s),simple=node?require_map_simple_ring(s):require_map_simple_rlink_ring(s),
    normal=require_to_list(s),length=require_list_length(s),at=require_graph_apply(s);
  const DefinitionExpr *m=V0,*r=V1,*w=U(normal,r),*n=U(length,w),*i=P0(R(Y)),*j=P1(R(Y));
  const DefinitionExpr *a=A(orbit,m,A(at,w,i)),*b=A(orbit,m,A(at,w,j));
  return E(IMP(AND(A(simple,m,r),AND(IN(i,n),IN(j,n))),EQ(EQ(a,b),EQ(i,j))));
}
static Symbol map_rlink_ring_face_indices(DefinitionState *s){return map_ring_face_indices(s,false);}
static Symbol map_simple_node_ring_face_indices(DefinitionState *s){return map_ring_face_indices(s,true);}
/* X=(map,ring), Y=(boundary dart,boundary dart). */
static Symbol map_ring_face_unique(DefinitionState *s,bool node){
  Operations o=operations(s);Symbol orbit=require_map_face_orbit(s),simple=node?require_map_simple_ring(s):require_map_simple_rlink_ring(s),
    normal=require_to_list(s),range=require_function_image(s);
  const DefinitionExpr *m=V0,*r=V1,*rim=U(range,U(normal,r)),*a=P0(R(Y)),*b=P1(R(Y));
  const DefinitionExpr *guard=AND(A(simple,m,r),AND(IN(a,rim),AND(IN(b,rim),EQ(A(orbit,m,a),A(orbit,m,b)))));
  return E(IMP(guard,EQ(a,b)));
}
static Symbol map_rlink_ring_face_unique(DefinitionState *s){return map_ring_face_unique(s,false);}
static Symbol map_simple_node_ring_face_unique(DefinitionState *s){return map_ring_face_unique(s,true);}
static Symbol map_simple_node_ring_orbit(DefinitionState *s){
  Operations o=operations(s);Symbol simple=require_map_simple_ring(s),normal=require_to_list(s),
    range=require_function_image(s),orbit=require_map_node_orbit(s);
  const DefinitionExpr *m=V0,*r=V1,*rim=U(range,U(normal,r)),*x=R(Y);
  return E(IMP(AND(A(simple,m,r),IN(x,rim)),EQ(rim,A(orbit,m,x))));
}
static Symbol map_rlink_ring_two_positions(DefinitionState *s){
  Operations o=operations(s);Symbol bridge=require_map_bridgeless(s),simple=require_map_simple_rlink_ring(s),
    len=require_list_length(s),norm=require_to_list(s);
  const DefinitionExpr *m=V0,*r=V1,*n=U(len,U(norm,r));
  return E(IMP(AND(U(bridge,m),AND(A(simple,m,r),IN(ZERO,n))),IN(ONE,n)));
}
static Symbol map_rlink_ring_successor(DefinitionState *s){
  Operations o=operations(s);Symbol simple=require_map_simple_rlink_ring(s),successor=require_ring_cyclic_successor(s),
    normal=require_to_list(s),len=require_list_length(s),at=require_graph_apply(s),image=require_function_image(s),
    step=require_natural_successor(s),perm=require_permutation_on(s),inj=require_injective_function(s);
  const DefinitionExpr *m=V0,*r=V1,*w=U(normal,r),*n=U(len,w),*g=U(successor,r),*next=U(step,B);
  const DefinitionExpr *i=ITE(EQ(next,L(n)),ZERO,next),*x=A(at,L(w),B),*y=A(at,L(w),i);
  const DefinitionExpr *rows=AI(IN(B,L(n)),EQ(A(at,L(g),x),y));
  return E(IMP(A(simple,m,r),AND(U(inj,w),AND(A(perm,U(image,w),g),rows))));
}
static Symbol ring_list_cyclic_successor(DefinitionState *s){
  Operations o=operations(s);Symbol successor=require_ring_cyclic_successor(s),norm=require_to_list(s),len=require_list_length(s),
    at=require_graph_apply(s),range=require_function_image(s),step=require_natural_successor(s),
    perm=require_permutation_on(s),inj=require_injective_function(s);
  const DefinitionExpr *r=R(X),*w=U(norm,r),*n=U(len,w),*g=U(successor,r),*next=U(step,B);
  const DefinitionExpr *i=ITE(EQ(next,L(n)),ZERO,next),*x=A(at,L(w),B),*y=A(at,L(w),i);
  const DefinitionExpr *rows=AI(IN(B,L(n)),EQ(A(at,L(g),x),y));
  return E(IMP(U(inj,w),AND(A(perm,U(range,w),g),rows)));
}
static Symbol map_rlink_ring_successor_orbit(DefinitionState *s){
  Operations o=operations(s);Symbol simple=require_map_simple_rlink_ring(s),successor=require_ring_cyclic_successor(s),
    normal=require_to_list(s),image=require_function_image(s),orbit=require_finite_orbit(s);
  const DefinitionExpr *m=V0,*r=V1,*rim=U(image,U(normal,r)),*z=R(Y);
  const DefinitionExpr *space=PAIR(rim,U(successor,r));
  return E(IMP(AND(A(simple,m,r),IN(z,rim)),EQ(A(orbit,space,z),rim)));
}
/* X=(map,ring), Y=index of the departing boundary dart. */
static Symbol disk_segment_statement(DefinitionState *s,bool inside){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),simple=require_map_simple_rlink_ring(s),
    normal=require_to_list(s),len=require_list_length(s),at=require_graph_apply(s),image=require_function_image(s),
    node=require_map_node(s),face=require_map_face(s),inv=require_inverse(s),succ=require_natural_successor(s),
    orbit=require_map_face_orbit(s),path=require_finite_orbit_path(s);
  const DefinitionExpr *m=V0,*r=V1,*w=U(normal,r),*n=U(len,w),*i=R(Y),*next=U(succ,i);
  const DefinitionExpr *j=ITE(EQ(next,n),ZERO,next),*z=A(at,w,i),*y=A(at,w,j);
  const DefinitionExpr *root=A(at,U(inv,U(node,m)),z),*space=PAIR(A(orbit,m,y),U(face,m)),*rim=U(image,w);
  const DefinitionExpr *segment=A(path,L(space),PAIR(L(root),PAIR(L(y),B)));
  const DefinitionExpr *touch=AI(AND(IN(B,L(U(image,U(normal,B)))),IN(B,L(L(rim)))),EQ(B,L(L(y))));
  const DefinitionExpr *guard=AND(U(valid,m),AND(A(simple,m,r),IN(i,n)));
  if(!inside)return E(IMP(guard,EA(segment,touch)));
  Symbol disk=require_map_disk_node_region(s);
  return E(IMP(guard,EA(segment,AND(touch,SUBSET(U(image,U(normal,B)),L(A(disk,m,r)))))));
}
static Symbol map_disk_contour_segment(DefinitionState *s){return disk_segment_statement(s,false);}
static Symbol map_disk_face_segment_contained(DefinitionState *s){return disk_segment_statement(s,true);}
static Symbol map_disk_face_advance(DefinitionState *s){
  Operations o=operations(s);Symbol region=require_map_disk_node_region(s),at=require_graph_apply(s),face=require_map_face(s),
    normal=require_to_list(s),image=require_function_image(s);
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*d=A(region,m,r),*rim=U(image,U(normal,r));
  return E(IMP(AND(IN(x,d),NOT(IN(x,rim))),IN(A(at,U(face,m),x),d)));
}
static Symbol map_disk_face_disjoint_contained(DefinitionState *s){
  Operations o=operations(s);Symbol region=require_map_disk_node_region(s),orbit=require_map_face_orbit(s),
    edgeInside=require_map_disk_edge_interior(s),normal=require_to_list(s),image=require_function_image(s),
    disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*rim=U(image,U(normal,r)),*face=A(orbit,m,x);
  return E(IMP(AND(IN(x,A(region,m,r)),A(disjoint,face,rim)),SUBSET(face,A(edgeInside,m,r))));
}
/* X=(map,ring), Y=(contour-closed set,ring index). */
static Symbol disk_contour_ring_forward_from(DefinitionState *s,bool seed){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),simple=require_map_simple_rlink_ring(s),
    normal=require_to_list(s),len=require_list_length(s),at=require_graph_apply(s),succ=require_natural_successor(s),
    step=require_map_disk_contour_step(s),closed=require_closed_under(s),node=require_map_node(s),inv=require_inverse(s);
  const DefinitionExpr *m=V0,*r=V1,*w=U(normal,r),*n=U(len,w),*a=P0(R(Y)),*i=P1(R(Y)),*next=U(succ,i);
  const DefinitionExpr *z=A(at,w,i),*y=A(at,w,ITE(EQ(next,n),ZERO,next));
  const DefinitionExpr *start=seed?A(at,U(inv,U(node,m)),z):z;
  const DefinitionExpr *following=AND(A(closed,a,A(step,m,r)),IN(start,a));
  const DefinitionExpr *guard=AND(U(valid,m),AND(A(simple,m,r),AND(IN(i,n),following)));
  return E(IMP(guard,IN(y,a)));
}
static Symbol map_disk_contour_ring_forward(DefinitionState *s){return disk_contour_ring_forward_from(s,false);}
static Symbol map_disk_contour_seed_forward(DefinitionState *s){return disk_contour_ring_forward_from(s,true);}
static Symbol map_disk_contour_ring_cover(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),simple=require_map_simple_rlink_ring(s),
    normal=require_to_list(s),image=require_function_image(s),contour=require_map_disk_contour(s),
    darts=require_map_darts(s),step=require_map_disk_contour_step(s),closed=require_closed_under(s);
  const DefinitionExpr *m=V0,*r=V1,*z=R(Y),*rim=U(image,U(normal,r)),*c=A(contour,PAIR(m,r),z);
  const DefinitionExpr *given=AND(U(valid,m),AND(A(simple,m,r),IN(z,rim)));
  return E(IMP(given,AND(SUBSET(c,U(darts,m)),AND(A(closed,c,A(step,m,r)),SUBSET(rim,c)))));
}
static Symbol map_disk_contour_cycle(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),simple=require_map_simple_rlink_ring(s),
    normal=require_to_list(s),image=require_function_image(s),contour=require_map_disk_contour(s),darts=require_map_darts(s),
    step=require_map_disk_contour_step(s),path=require_finite_orbit_path(s),clink=require_map_clink_path(s),
    node=require_map_node(s),inv=require_inverse(s),at=require_graph_apply(s);
  const DefinitionExpr *m=V0,*r=V1,*z=R(Y),*rim=U(image,U(normal,r)),*c=A(contour,PAIR(m,r),z);
  const DefinitionExpr *initial=A(at,U(inv,U(node,m)),z),*descriptor=PAIR(U(darts,m),A(step,m,r));
  const DefinitionExpr *record=PAIR(L(initial),PAIR(L(z),B)),*witness=A(path,L(descriptor),record);
  const DefinitionExpr *evidence=AND(EQ(U(image,U(normal,B)),L(c)),A(clink,L(m),B));
  const DefinitionExpr *given=AND(U(valid,m),AND(A(simple,m,r),IN(z,rim)));
  return E(IMP(given,EA(witness,evidence)));
}
/* X=(map,ring), Y=(departing ring index,face path). */
static Symbol map_disk_contour_face_interval(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),simple=require_map_simple_rlink_ring(s),
    normal=require_to_list(s),len=require_list_length(s),at=require_graph_apply(s),image=require_function_image(s),
    node=require_map_node(s),face=require_map_face(s),inv=require_inverse(s),succ=require_natural_successor(s),
    orbit=require_map_face_orbit(s),path=require_finite_orbit_path(s),contour=require_map_disk_contour(s),
    intersection=require_intersection(s);
  const DefinitionExpr *m=V0,*r=V1,*w=U(normal,r),*n=U(len,w),*i=P0(R(Y)),*p=P1(R(Y)),*next=U(succ,i);
  const DefinitionExpr *j=ITE(EQ(next,n),ZERO,next),*z=A(at,w,i),*y=A(at,w,j);
  const DefinitionExpr *root=A(at,U(inv,U(node,m)),z),*side=A(orbit,m,y),*circle=A(contour,PAIR(m,r),z);
  const DefinitionExpr *segment=A(path,PAIR(side,U(face,m)),PAIR(root,PAIR(y,p)));
  const DefinitionExpr *given=AND(U(valid,m),AND(A(simple,m,r),AND(IN(i,n),segment)));
  return E(IMP(given,SUBSET(A(intersection,circle,side),U(image,U(normal,p)))));
}
static Symbol map_contour_exterior_seed(DefinitionState *s){
  Operations o=operations(s);Symbol reach=require_map_contour_exterior_reach(s),darts=require_map_darts(s),
    select=require_select(s),node=require_map_node(s),at=require_graph_apply(s);
  const DefinitionExpr *m=V0,*contour=V1,*x=R(Y),*outer=A(select,U(darts,m),NOT(IN(B,L(contour))));
  return E(IMP(AND(IN(x,outer),IN(A(at,U(node,m),x),contour)),IN(x,A(reach,m,contour))));
}
static Symbol map_contour_exterior_step(DefinitionState *s){
  Operations o=operations(s);Symbol reach=require_map_contour_exterior_reach(s),darts=require_map_darts(s),
    select=require_select(s),clink=require_map_clink(s);
  const DefinitionExpr *m=V0,*contour=V1,*x=P0(R(Y)),*y=P1(R(Y)),*ext=A(reach,m,contour);
  const DefinitionExpr *outer=A(select,U(darts,m),NOT(IN(B,L(contour))));
  const DefinitionExpr *given=AND(IN(x,ext),AND(IN(y,outer),A(clink,m,PAIR(x,y))));
  return E(IMP(given,IN(y,ext)));
}
static Symbol map_disk_contour_node_exit(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),simple=require_map_simple_rlink_ring(s),
    normal=require_to_list(s),image=require_function_image(s),contour=require_map_disk_contour(s),
    ext=require_map_contour_exterior_reach(s),disk=require_map_disk_node_region(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *m=V0,*r=V1,*rim=U(image,U(normal,r)),*cycle=A(contour,PAIR(m,r),R(Y));
  const DefinitionExpr *given=AND(U(valid,m),AND(A(simple,m,r),IN(R(Y),rim)));
  const DefinitionExpr *parts=A(join,cycle,A(ext,m,cycle));
  return E(IMP(given,SUBSET(A(disk,m,r),parts)));
}
/* X=(map,contour), Y=(path carrier,(start,(end,word))). */
static Symbol map_contour_exterior_face_return(DefinitionState *s){
  Operations o=operations(s);Symbol reach=require_map_contour_exterior_reach(s),darts=require_map_darts(s),
    select=require_select(s),face=require_map_face(s),path=require_finite_orbit_path(s),at=require_graph_apply(s),
    normal=require_to_list(s),image=require_function_image(s),
    single=definition_symbol(s,"set.Singleton"),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *m=V0,*c=V1,*ext=A(reach,m,c),*f=U(face,m),*data=P1(R(Y));
  const DefinitionExpr *start=P0(data),*end=P0(P1(data)),*word=P1(P1(data));
  const DefinitionExpr *out=A(select,U(darts,m),NOT(IN(B,L(c)))),*allowed=A(join,out,U(single,end));
  const DefinitionExpr *cover=SUBSET(U(image,U(normal,word)),allowed);
  const DefinitionExpr *given=AND(A(path,PAIR(P0(R(Y)),f),data),AND(cover,AND(IN(start,ext),NOT(EQ(end,start)))));
  return E(IMP(given,EA(IN(B,L(ext)),EQ(A(at,L(f),B),L(end)))));
}
/* X=(map,ring), Y=(interior dart,departing ring index). */
static Symbol map_disk_edge_ring_contact(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),simple=require_map_simple_rlink_ring(s),
    normal=require_to_list(s),len=require_list_length(s),at=require_graph_apply(s),succ=require_natural_successor(s),
    contour=require_map_disk_contour(s),ext=require_map_contour_exterior_reach(s),inside=require_map_disk_edge_interior(s),
    edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),inv=require_inverse(s),orbit=require_map_face_orbit(s);
  const DefinitionExpr *m=V0,*r=V1,*w=U(normal,r),*n=U(len,w),*x=P0(R(Y)),*i=P1(R(Y)),*step=U(succ,i);
  const DefinitionExpr *j=ITE(EQ(step,n),ZERO,step),*z=A(at,w,i),*y=A(at,w,j),*e=A(at,U(edge,m),x);
  const DefinitionExpr *c=A(contour,PAIR(m,r),z),*s0=A(at,U(inv,U(node,m)),z),*region=A(inside,m,r);
  const DefinitionExpr *guard=AND(U(valid,m),AND(A(simple,m,r),AND(IN(x,region),AND(IN(i,n),IN(y,A(orbit,m,e))))));
  const DefinitionExpr *returns=EA(IN(B,L(A(ext,m,c))),EQ(A(at,L(U(face,m)),B),L(s0)));
  return E(IMP(guard,OR(IN(e,region),returns)));
}
static Symbol map_disk_edge_contact(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),simple=require_map_simple_rlink_ring(s),
    normal=require_to_list(s),image=require_function_image(s),at=require_graph_apply(s),contour=require_map_disk_contour(s),
    ext=require_map_contour_exterior_reach(s),inside=require_map_disk_edge_interior(s),edge=require_map_edge(s),
    node=require_map_node(s),face=require_map_face(s),inv=require_inverse(s);
  const DefinitionExpr *m=V0,*r=V1,*w=U(normal,r),*rim=U(image,w),*x=R(Y),*e=A(at,U(edge,m),x),*region=A(inside,m,r);
  const DefinitionExpr *z=P0(B),*p=P1(B),*c=A(contour,L(PAIR(m,r)),z),*s0=A(at,L(U(inv,U(node,m))),z);
  const DefinitionExpr *returned=AND(IN(p,A(ext,L(m),c)),EQ(A(at,L(U(face,m)),p),s0));
  const DefinitionExpr *guard=AND(U(valid,m),AND(A(simple,m,r),IN(x,region)));
  return E(IMP(guard,OR(IN(e,region),EA(IN(z,L(rim)),returned))));
}
/* X=(map,ring), Y=(closing boundary dart,exterior last predecessor). */
static Symbol map_disk_contour_return_impossible(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    normal=require_to_list(s),image=require_function_image(s),at=require_graph_apply(s),contour=require_map_disk_contour(s),
    ext=require_map_contour_exterior_reach(s),node=require_map_node(s),face=require_map_face(s),inv=require_inverse(s);
  const DefinitionExpr *m=V0,*r=V1,*rim=U(image,U(normal,r)),*z=P0(R(Y)),*v=P1(R(Y)),*c=A(contour,PAIR(m,r),z);
  const DefinitionExpr *root=A(at,U(inv,U(node,m)),z),*returning=AND(IN(v,A(ext,m,c)),EQ(A(at,U(face,m),v),root));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(A(simple,m,r),AND(IN(z,rim),returning))));
  return E(IMP(guard,ZERO));
}
static Symbol map_disk_edge_closed(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    inside=require_map_disk_edge_interior(s),edge=require_map_edge(s),closed=require_closed_under(s);
  const DefinitionExpr *m=V0,*r=V1,*guard=AND(U(valid,m),AND(U(planar,m),A(simple,m,r)));
  return E(IMP(guard,A(closed,A(inside,m,r),U(edge,m))));
}
static Symbol map_snip_carrier_partitions(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),simple=require_map_simple_rlink_ring(s),
    normal=require_to_list(s),image=require_function_image(s),darts=require_map_darts(s),region=require_map_disk_node_region(s),
    interior=require_map_disk_edge_interior(s),select=require_select(s),join=definition_symbol(s,"set.Union2"),
    disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *m=V0,*r=V1,*rim=U(image,U(normal,r)),*D=U(darts,m),*N=A(region,m,r),*A0=A(interior,m,r);
  const DefinitionExpr *outside=A(select,D,NOT(IN(B,L(N)))),*remainder=A(select,D,NOT(IN(B,L(A0))));
  const DefinitionExpr *partitions=AND(EQ(A(join,A0,rim),N),AND(EQ(A(join,outside,rim),remainder),
    AND(A(disjoint,A0,rim),A(disjoint,outside,rim))));
  return E(IMP(AND(U(valid,m),A(simple,m,r)),partitions));
}
static Symbol map_snip_side_valid(DefinitionState *s,bool remainder){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    normal=require_to_list(s),image=require_function_image(s),darts=require_map_darts(s),region=require_map_disk_node_region(s),
    interior=require_map_disk_edge_interior(s),select=require_select(s),at=require_graph_apply(s),
    keep=remainder?require_map_edge(s):require_map_node(s),change=remainder?require_map_node(s):require_map_edge(s),
    successor=require_ring_cyclic_successor(s),inv=require_inverse(s),side=remainder?require_map_snip_remainder(s):require_map_snip_disk(s);
  const DefinitionExpr *m=V0,*r=V1,*R0=U(image,U(normal,r)),*G=U(successor,r),*cut=A(side,m,r);
  const DefinitionExpr *d=remainder?A(select,U(darts,m),NOT(IN(B,L(A(interior,m,r))))):A(region,m,r);
  const DefinitionExpr *rim=IN(B,L(R0)),*f=L(U(change,cut)),*g=remainder?L(U(inv,G)):L(G);
  const DefinitionExpr *same=EQ(A(at,L(U(keep,cut)),B),A(at,L(U(keep,m)),B));
  const DefinitionExpr *on=IMP(rim,EQ(A(at,f,B),A(at,g,B)));
  const DefinitionExpr *off=IMP(NOT(rim),EQ(A(at,f,B),A(at,L(U(change,m)),B)));
  const DefinitionExpr *rows=AI(IN(B,L(d)),AND(same,AND(on,off)));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),A(simple,m,r)));
  return E(IMP(guard,AND(U(valid,cut),AND(EQ(U(darts,cut),d),rows))));
}
static Symbol map_snip_disk_valid(DefinitionState *s){return map_snip_side_valid(s,false);}
static Symbol map_snip_remainder_valid(DefinitionState *s){return map_snip_side_valid(s,true);}
static Symbol map_perimeter_complement_statement(DefinitionState *s,unsigned kind){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),normal=require_to_list(s),image=require_function_image(s),
    darts=require_map_darts(s),select=require_select(s),node=require_map_node(s),edge=require_map_edge(s),closed=require_closed_under(s),
    inj=require_injective_function(s),cut=require_map_perimeter_complement(s),at=require_graph_apply(s),
    cycle=require_ring_cyclic_successor(s),inv=require_inverse(s),perim=require_map_node_perimeter(s),
    reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *m=R(X),*area=P0(R(Y)),*w=P1(R(Y)),*norm=U(normal,w),*D=U(darts,m),*S=U(image,norm);
  const DefinitionExpr *A0=A(select,area,NOT(IN(B,L(S)))),*R0=A(select,D,NOT(IN(B,L(A0)))),*r=A(cut,m,PAIR(area,w));
  const DefinitionExpr *fields=AND(A(closed,area,U(node,m)),AND(A(closed,A0,U(edge,m)),U(inj,norm)));
  const DefinitionExpr *guard=AND(U(valid,m),AND(SUBSET(area,D),AND(SUBSET(S,area),fields)));
  if(kind==1)return E(IMP(guard,A(perim,r,U(reverse,norm))));
  if(kind==2){
    const DefinitionExpr *outside=A(select,D,NOT(IN(B,L(area))));
    return E(IMP(guard,EQ(U(darts,r),A(join,outside,S))));
  }
  if(kind==3){
    Symbol connected=require_map_connected(s),components=require_map_components(s),len=require_list_length(s),
      singleton=definition_symbol(s,"set.Singleton");
    const DefinitionExpr *live=AND(U(connected,m),IN(ZERO,U(len,norm)));
    return E(IMP(AND(guard,live),EQ(U(components,r),U(singleton,U(darts,r)))));
  }
  const DefinitionExpr *on=IN(B,L(S)),*n=A(at,L(U(node,r)),B),*e=A(at,L(U(edge,r)),B);
  const DefinitionExpr *keep=EQ(e,A(at,L(U(edge,m)),B));
  const DefinitionExpr *rim=IMP(on,EQ(n,A(at,L(U(inv,U(cycle,w))),B))),*away=IMP(NOT(on),EQ(n,A(at,L(U(node,m)),B)));
  const DefinitionExpr *rows=AI(IN(B,L(R0)),AND(keep,AND(rim,away)));
  return E(IMP(guard,AND(U(valid,r),AND(EQ(U(darts,r),R0),rows))));
}
static Symbol map_perimeter_complement_valid(DefinitionState *s){return map_perimeter_complement_statement(s,0);}
static Symbol map_perimeter_complement_rim(DefinitionState *s){return map_perimeter_complement_statement(s,1);}
static Symbol map_perimeter_complement_carrier(DefinitionState *s){return map_perimeter_complement_statement(s,2);}
static Symbol map_perimeter_complement_component(DefinitionState *s){return map_perimeter_complement_statement(s,3);}
static Symbol map_snip_disk_face_transport(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    normal=require_to_list(s),image=require_function_image(s),region=require_map_disk_node_region(s),
    cut=require_map_snip_disk(s),face=require_map_face(s),at=require_graph_apply(s),orbit=require_map_face_orbit(s);
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*rim=U(image,U(normal,r)),*d=A(region,m,r),*k=A(cut,m,r);
  const DefinitionExpr *f=A(at,U(face,k),x),*old=A(at,U(face,m),x);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(A(simple,m,r),IN(x,d))));
  return E(IMP(guard,AND(IN(f,A(orbit,m,x)),IMP(NOT(IN(x,rim)),EQ(f,old)))));
}
static Symbol map_snip_disk_face_orbit(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    region=require_map_disk_node_region(s),cut=require_map_snip_disk(s),orbit=require_map_face_orbit(s);
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*d=A(region,m,r),*k=A(cut,m,r);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(A(simple,m,r),IN(x,d))));
  return E(IMP(guard,SUBSET(A(orbit,k,x),A(orbit,m,x))));
}
static Symbol map_snip_disk_face_ring_hit(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    region=require_map_disk_node_region(s),cut=require_map_snip_disk(s),orbit=require_map_face_orbit(s),
    normal=require_to_list(s),image=require_function_image(s);
  const DefinitionExpr *m=V0,*r=V1,*x=P0(R(Y)),*y=P1(R(Y)),*rim=U(image,U(normal,r));
  const DefinitionExpr *in=AND(IN(x,A(region,m,r)),AND(IN(y,rim),IN(y,A(orbit,m,x))));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(A(simple,m,r),in)));
  return E(IMP(guard,IN(y,A(orbit,A(cut,m,r),x))));
}
static Symbol map_snip_disk_face_exact(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    region=require_map_disk_node_region(s),cut=require_map_snip_disk(s),orbit=require_map_face_orbit(s),meet=require_intersection(s);
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*d=A(region,m,r),*k=A(cut,m,r);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(A(simple,m,r),IN(x,d))));
  return E(IMP(guard,EQ(A(orbit,k,x),A(meet,A(orbit,m,x),d))));
}
static Symbol map_rlink_ring_face_count(DefinitionState *s){
  Operations o=operations(s);Symbol simple=require_map_simple_rlink_ring(s),darts=require_map_darts(s),face=require_map_face(s),
    orbit=require_finite_orbit(s),image=definition_symbol(s,"set.Image"),range=require_function_image(s),
    normal=require_to_list(s),len=require_list_length(s),card=require_nat_cardinality(s);
  const DefinitionExpr *m=V0,*r=V1,*w=U(normal,r),*rim=U(range,w),*space=PAIR(U(darts,m),U(face,m));
  const DefinitionExpr *family=A(image,rim,A(orbit,L(space),B));
  return E(IMP(A(simple,m,r),EQ(U(card,family),U(len,w))));
}
static Symbol map_snip_face_count(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    disk=require_map_snip_disk(s),rem=require_map_snip_remainder(s),darts=require_map_darts(s),face=require_map_face(s),
    family=require_orbit_family(s),card=require_nat_cardinality(s),add=require_integer_add(s),len=require_list_length(s),normal=require_to_list(s);
  const DefinitionExpr *m=V0,*r=V1,*d=A(disk,m,r),*j=A(rem,m,r);
  const DefinitionExpr *fd=U(card,A(family,U(darts,d),U(face,d))),*fj=U(card,A(family,U(darts,j),U(face,j)));
  const DefinitionExpr *fm=U(card,A(family,U(darts,m),U(face,m))),*n=U(len,U(normal,r));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),A(simple,m,r)));
  return E(IMP(guard,EQ(A(add,fd,fj),A(add,fm,n))));
}
static Symbol map_snip_edge_node_count(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    disk=require_map_snip_disk(s),rem=require_map_snip_remainder(s),darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),
    family=require_orbit_family(s),card=require_nat_cardinality(s),add=require_integer_add(s),len=require_list_length(s),normal=require_to_list(s);
  Symbol one=definition_symbol(s,"bool.True");
  const DefinitionExpr *m=V0,*r=V1,*d=A(disk,m,r),*j=A(rem,m,r),*n=U(len,U(normal,r));
  const DefinitionExpr *ed=U(card,A(family,U(darts,d),U(edge,d))),*ej=U(card,A(family,U(darts,j),U(edge,j)));
  const DefinitionExpr *nd=U(card,A(family,U(darts,d),U(node,d))),*nj=U(card,A(family,U(darts,j),U(node,j)));
  const DefinitionExpr *em=U(card,A(family,U(darts,m),U(edge,m))),*nm=U(card,A(family,U(darts,m),U(node,m)));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(A(simple,m,r),IN(ZERO,n))));
  return E(IMP(guard,AND(EQ(A(add,ed,ej),A(add,em,R(one))),EQ(A(add,nd,nj),A(add,nm,R(one))))));
}
static Symbol map_snip_boundary_orbits(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    disk=require_map_snip_disk(s),rem=require_map_snip_remainder(s),darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),
    orbit=require_finite_orbit(s),range=require_function_image(s),normal=require_to_list(s);
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*d=A(disk,m,r),*j=A(rem,m,r),*rim=U(range,U(normal,r));
  const DefinitionExpr *e=A(orbit,PAIR(U(darts,d),U(edge,d)),x),*n=A(orbit,PAIR(U(darts,j),U(node,j)),x);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(A(simple,m,r),IN(x,rim))));
  return E(IMP(guard,AND(EQ(e,rim),EQ(n,rim))));
}
static Symbol map_snip_side_component(DefinitionState *s,bool remainder){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    cut=remainder?require_map_snip_remainder(s):require_map_snip_disk(s),darts=require_map_darts(s),
    comp=require_map_components(s),connected=require_map_connected(s),singleton=definition_symbol(s,"set.Singleton"),
    normal=require_to_list(s),len=require_list_length(s);
  const DefinitionExpr *m=V0,*r=V1,*side=A(cut,m,r),*nonempty=IN(ZERO,U(len,U(normal,r)));
  const DefinitionExpr *extra=remainder?AND(nonempty,U(connected,m)):nonempty;
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(A(simple,m,r),extra)));
  return E(IMP(guard,EQ(U(comp,side),U(singleton,U(darts,side)))));
}
static Symbol map_snip_disk_component(DefinitionState *s){return map_snip_side_component(s,false);}
static Symbol map_snip_remainder_component(DefinitionState *s){return map_snip_side_component(s,true);}
static Symbol map_snip_planarity(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    disk=require_map_snip_disk(s),rem=require_map_snip_remainder(s),connected=require_map_connected(s),
    len=require_list_length(s),normal=require_to_list(s);
  const DefinitionExpr *m=V0,*r=V1,*nonempty=IN(ZERO,U(len,U(normal,r)));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(A(simple,m,r),AND(nonempty,U(connected,m)))));
  return E(IMP(guard,AND(U(planar,A(disk,m,r)),U(planar,A(rem,m,r)))));
}
static Symbol map_rlink_ring_reverse(DefinitionState *s){
  Operations o=operations(s);Symbol plain=require_map_plain(s),simple=require_map_simple_rlink_ring(s),reverse=require_map_mirror_ring(s);
  const DefinitionExpr *m=V0,*r=V1;
  return E(IMP(AND(U(plain,m),A(simple,m,r)),A(simple,m,A(reverse,m,r))));
}
static Symbol map_rlink_ring_reverse_proper(DefinitionState *s){
  Operations o=operations(s);
  Symbol plain=require_map_plain(s),bridge=require_map_bridgeless(s),simple=require_map_simple_rlink_ring(s),
    proper=require_map_proper_ring(s),reverse=require_map_mirror_ring(s);
  const DefinitionExpr *m=V0,*r=V1,*given=AND(A(simple,m,r),A(proper,m,r));
  return E(IMP(AND(U(plain,m),AND(U(bridge,m),given)),A(proper,m,A(reverse,m,r))));
}
/* X=(map,ring). Make the last dart the head, keeping the oriented region. */
static Symbol map_rlink_ring_root_at_last(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),simple=require_map_simple_rlink_ring(s),
    typed=require_is_list(s),norm=require_to_list(s),len=require_list_length(s),range=require_function_image(s),
    last=require_list_last_or(s),prefix=require_list_prefix(s),previous=definition_symbol(s,"set.Bigunion"),
    cons=require_list_cons(s),disk=require_map_disk_node_region(s);
  const DefinitionExpr *m=V0,*r=V1,*n=U(len,r),*head=A(last,r,ZERO),*tail=A(prefix,r,U(previous,n)),*root=A(cons,head,tail);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(typed,r),AND(A(simple,m,r),IN(ZERO,n))));
  const DefinitionExpr *sameRim=EQ(U(range,U(norm,root)),U(range,U(norm,r)));
  const DefinitionExpr *sameSide=EQ(A(disk,m,root),A(disk,m,r));
  return E(IMP(guard,AND(A(simple,m,root),AND(sameRim,AND(sameSide,NOT(IN(head,U(range,U(norm,tail)))))))));
}
static Symbol map_rlink_ring_next_face(DefinitionState *s){
  Operations o=operations(s);Symbol simple=require_map_simple_rlink_ring(s),normal=require_to_list(s),
    image=require_function_image(s),at=require_graph_apply(s),successor=require_ring_cyclic_successor(s),
    face=require_map_face_orbit(s),edge=require_map_edge(s);
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*rim=U(image,U(normal,r));
  const DefinitionExpr *y=A(at,U(successor,r),x),*e=A(at,U(edge,m),x);
  return E(IMP(AND(A(simple,m,r),IN(x,rim)),AND(IN(y,rim),EQ(A(face,m,e),A(face,m,y)))));
}
static Symbol map_rlink_ring_edge_pair(DefinitionState *s){
  Operations o=operations(s);Symbol plain=require_map_plain(s),simple=require_map_simple_rlink_ring(s),
    normal=require_to_list(s),image=require_function_image(s),at=require_graph_apply(s),edge=require_map_edge(s),
    upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*rim=U(image,U(normal,r)),*y=A(at,U(edge,m),x);
  const DefinitionExpr *guard=AND(U(plain,m),AND(A(simple,m,r),AND(IN(x,rim),IN(y,rim))));
  return E(IMP(guard,EQ(rim,A(upair,x,y))));
}
static Symbol map_rlink_ring_proper_unpaired(DefinitionState *s){
  Operations o=operations(s);Symbol plain=require_map_plain(s),bridge=require_map_bridgeless(s),simple=require_map_simple_rlink_ring(s),
    normal=require_to_list(s),len=require_list_length(s),image=require_function_image(s),edge=require_map_edge(s),
    at=require_graph_apply(s),proper=require_map_proper_ring(s);
  const DefinitionExpr *m=V0,*r=V1,*w=U(normal,r),*a=R(Y),*mate=A(at,U(edge,m),a),*rim=U(image,w);
  const DefinitionExpr *known=AND(IN(ZERO,U(len,w)),AND(IN(a,rim),NOT(IN(mate,rim))));
  return E(IMP(AND(U(plain,m),AND(U(bridge,m),AND(A(simple,m,r),known))),A(proper,m,r)));
}
static Symbol map_rlink_ring_proper_rim_length(DefinitionState *s){
  Operations o=operations(s);Symbol norm=require_to_list(s),len=require_list_length(s),image=require_function_image(s),proper=require_map_proper_ring(s);
  const DefinitionExpr *m=V0,*r=P0(V1),*q=P1(V1),*a=U(norm,r),*b=U(norm,q);
  const DefinitionExpr *guard=AND(EQ(U(image,a),U(image,b)),AND(EQ(U(len,a),U(len,b)),A(proper,m,r)));
  return E(IMP(guard,A(proper,m,q)));
}
static Symbol map_snip_reverse_cut(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),plain=require_map_plain(s),
    connected=require_map_connected(s),simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),darts=require_map_darts(s),
    reverse=require_map_mirror_ring(s),region=require_map_disk_node_region(s),select=require_select(s);
  const DefinitionExpr *m=V0,*r=V1,*old=A(region,m,r),*next=A(region,m,A(reverse,m,r));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(U(plain,m),AND(U(connected,m),AND(A(simple,m,r),A(proper,m,r))))));
  return E(IMP(guard,EQ(next,A(select,U(darts,m),NOT(IN(B,L(old)))))));
}
static Symbol map_rlink_ring_reverse_band(DefinitionState *s){
  Operations o=operations(s);Symbol simple=require_map_simple_rlink_ring(s),
    band=require_map_face_band(s),reverse=require_map_mirror_ring(s);
  const DefinitionExpr *m=V0,*r=V1,*q=A(reverse,m,r);
  return E(IMP(A(simple,m,r),EQ(A(band,m,q),A(band,m,r))));
}
static Symbol map_snip_reverse_strict_faces(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),plain=require_map_plain(s),
    connected=require_map_connected(s),simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),
    reverse=require_map_mirror_ring(s),in=require_map_disk_face_interior(s),out=require_map_disk_face_exterior(s);
  const DefinitionExpr *m=V0,*r=V1,*q=A(reverse,m,r);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(U(plain,m),AND(U(connected,m),AND(A(simple,m,r),A(proper,m,r))))));
  const DefinitionExpr *swap=AND(EQ(A(in,m,q),A(out,m,r)),EQ(A(out,m,q),A(in,m,r)));
  return E(IMP(guard,swap));
}
static Symbol map_snip_reverse_nontrivial(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),plain=require_map_plain(s),
    connected=require_map_connected(s),simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),
    reverse=require_map_mirror_ring(s),nontrivial=require_map_nontrivial_ring(s);
  const DefinitionExpr *m=V0,*r=V1,*q=A(reverse,m,r);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(U(plain,m),AND(U(connected,m),AND(A(simple,m,r),A(proper,m,r))))));
  return E(IMP(guard,EQ(A(nontrivial,PAIR(m,q),R(Y)),A(nontrivial,R(X),R(Y)))));
}
static Symbol map_snip_nontrivial_proper(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),plain=require_map_plain(s),
    bridge=require_map_bridgeless(s),connected=require_map_connected(s),simple=require_map_simple_rlink_ring(s),
    proper=require_map_proper_ring(s),nontrivial=require_map_nontrivial_ring(s);
  const DefinitionExpr *m=V0,*r=V1,*base=AND(U(valid,m),AND(U(planar,m),A(simple,m,r)));
  const DefinitionExpr *extra=AND(U(plain,m),AND(U(bridge,m),AND(U(connected,m),A(nontrivial,R(X),R(Y)))));
  return E(IMP(AND(base,extra),A(proper,m,r)));
}
static Symbol map_snip_remainder_strict_face_count(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),
    simple=require_map_simple_rlink_ring(s),rem=require_map_snip_remainder(s),out=require_map_disk_face_exterior(s),
    faceOrbit=require_map_face_orbit(s),face=require_map_face(s),dart=require_map_darts(s),family=require_orbit_family(s),
    card=require_nat_cardinality(s),add=require_integer_add(s),image=definition_symbol(s,"set.Image"),
    len=require_list_length(s),list=require_to_list(s);
  const DefinitionExpr *m=V0,*r=V1,*side=A(rem,m,r),*base=AND(U(valid,m),AND(U(planar,m),A(simple,m,r)));
  const DefinitionExpr *old=U(card,A(family,U(dart,side),U(face,side)));
  const DefinitionExpr *exterior=U(card,A(image,A(out,m,r),A(faceOrbit,L(m),B)));
  const DefinitionExpr *length=U(len,U(list,r));
  return E(IMP(base,EQ(old,A(add,length,exterior))));
}
static Symbol map_plain_edge_count(DefinitionState *s){
  Operations o=operations(s);Symbol d=require_map_darts(s),edge=require_map_edge(s),family=require_orbit_family(s),
    card=require_nat_cardinality(s),mul=require_integer_mul(s),plain=require_map_plain(s),two=definition_symbol(s,"set.Two");
  const DefinitionExpr *m=R(X),*D=U(d,m),*classes=A(family,D,U(edge,m));
  return E(IMP(U(plain,m),EQ(U(card,D),A(mul,U(card,classes),R(two)))));
}
static Symbol map_perimeter_node_count(DefinitionState *s){
  Operations o=operations(s);Symbol d=require_map_darts(s),node=require_map_node(s),family=require_orbit_family(s),
    card=require_nat_cardinality(s),mul=require_integer_mul(s),add=require_integer_add(s),perim=require_map_node_perimeter(s),
    quasi=require_map_quasicubic(s),list=require_to_list(s),len=require_list_length(s),image=require_function_image(s),
    select=require_select(s),restrictGraph=require_graph_restrict(s),suc=require_successor(s),two=definition_symbol(s,"set.Two");
  const DefinitionExpr *m=V0,*r=V1,*D=U(d,m),*N=U(node,m),*w=U(list,r),*n=U(len,w),*rim=U(image,w);
  const DefinitionExpr *A0=A(select,D,NOT(IN(B,L(rim)))),*rest=A(restrictGraph,N,A0);
  const DefinitionExpr *count=U(card,A(family,A0,rest)),*sum=U(card,A(family,D,N)),*three=U(suc,R(two));
  const DefinitionExpr *guard=AND(A(perim,m,r),AND(IN(ZERO,n),A(quasi,m,r)));
  return E(IMP(guard,AND(EQ(sum,A(add,ONE,count)),EQ(U(card,D),A(add,n,A(mul,count,three))))));
}
static Symbol map_quasicubic_euler(DefinitionState *s){
  Operations o=operations(s);Symbol d=require_map_darts(s),face=require_map_face(s),family=require_orbit_family(s),
    card=require_nat_cardinality(s),add=require_integer_add(s),mul=require_integer_mul(s),perim=require_map_node_perimeter(s),
    quasi=require_map_quasicubic(s),plain=require_map_plain(s),planar=require_map_planar(s),connected=require_map_connected(s),
    list=require_to_list(s),len=require_list_length(s),suc=require_successor(s),two=definition_symbol(s,"set.Two");
  const DefinitionExpr *m=V0,*r=V1,*D=U(d,m),*F=U(card,A(family,D,U(face,m))),*n=U(len,U(list,r));
  const DefinitionExpr *three=U(suc,R(two)),*six=A(mul,R(two),three);
  const DefinitionExpr *degree=AND(A(perim,m,r),AND(IN(ZERO,n),A(quasi,m,r)));
  const DefinitionExpr *guard=AND(U(plain,m),AND(U(planar,m),AND(U(connected,m),degree)));
  return E(IMP(guard,EQ(A(mul,F,six),A(add,U(card,D),A(add,A(add,n,n),six)))));
}
static Symbol map_snip_remainder_dart_count(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
    simple=require_map_simple_rlink_ring(s),rem=require_map_snip_remainder(s),out=require_map_disk_face_exterior(s),
    faceOrbit=require_map_face_orbit(s),dart=require_map_darts(s),card=require_nat_cardinality(s),
    add=require_integer_add(s),mul=require_integer_mul(s),image=definition_symbol(s,"set.Image"),
    len=require_list_length(s),list=require_to_list(s),suc=require_successor(s),two=definition_symbol(s,"set.Two");
  const DefinitionExpr *m=V0,*r=V1,*n=U(len,U(list,r)),*size=U(card,U(dart,A(rem,m,r)));
  const DefinitionExpr *F=U(card,A(image,A(out,m,r),A(faceOrbit,L(m),B)));
  const DefinitionExpr *four=A(mul,R(two),R(two)),*six=A(mul,R(two),U(suc,R(two)));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),AND(A(simple,m,r),IN(ZERO,n))));
  return E(IMP(guard,EQ(A(add,size,six),A(add,A(mul,n,four),A(mul,F,six)))));
}
static Symbol map_snip_remainder_lower_bound(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
    simple=require_map_simple_rlink_ring(s),rem=require_map_snip_remainder(s),out=require_map_disk_face_exterior(s),
    faceOrbit=require_map_face_orbit(s),dart=require_map_darts(s),card=require_nat_cardinality(s),
    add=require_integer_add(s),mul=require_integer_mul(s),le=require_integer_le(s),image=definition_symbol(s,"set.Image"),
    len=require_list_length(s),list=require_to_list(s),suc=require_successor(s),two=definition_symbol(s,"set.Two"),
    toNat=require_to_nat(s);
  const DefinitionExpr *m=V0,*r=V1,*n=U(len,U(list,r)),*size=U(card,U(dart,A(rem,m,r)));
  const DefinitionExpr *F=U(card,A(image,A(out,m,r),A(faceOrbit,L(m),B)));
  const DefinitionExpr *four=A(mul,R(two),R(two)),*six=A(mul,R(two),U(suc,R(two))),*threshold=U(toNat,R(Y));
  const DefinitionExpr *base=AND(U(valid,m),AND(U(minimal,m),AND(A(simple,m,r),IN(ZERO,n))));
  const DefinitionExpr *guard=AND(base,IN(threshold,F));
  return E(IMP(guard,A(le,A(add,A(mul,n,four),A(mul,threshold,six)),size)));
}
static Symbol map_snip_reverse_boundary(DefinitionState *s){
  Operations o=operations(s);Symbol reverse=require_map_mirror_ring(s),rev=four_color_patch_require(s,PATCH_REVERSE_LIST),
    normal=require_to_list(s),len=require_list_length(s),typed=require_is_list(s),edge=require_map_edge(s),at=require_graph_apply(s);
  const DefinitionExpr *m=V0,*r=V1,*w=U(normal,r),*n=U(len,w),*q=A(reverse,m,r),*boundary=U(rev,U(normal,q));
  const DefinitionExpr *old=A(at,L(U(edge,m)),A(at,L(w),B)),*fresh=A(at,L(boundary),B);
  const DefinitionExpr *rows=AI(IN(B,L(n)),EQ(fresh,old));
  return E(AND(U(typed,boundary),AND(EQ(U(len,boundary),n),rows)));
}
static Symbol map_snip_reverse_support(DefinitionState *s,unsigned kind){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),plain=require_map_plain(s),
    connected=require_map_connected(s),simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),darts=require_map_darts(s),
    reverse=require_map_mirror_ring(s),region=require_map_disk_node_region(s),rem=require_map_snip_remainder(s),
    normal=require_to_list(s),image=require_function_image(s),disjoint=definition_symbol(s,"set.Disjoint"),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*q=A(reverse,m,r),*R0=U(image,U(normal,q)),*N=A(region,m,r);
  const DefinitionExpr *side=A(rem,m,q),*D=U(darts,side);
  const DefinitionExpr *base=AND(U(valid,m),AND(U(planar,m),AND(U(plain,m),AND(U(connected,m),AND(A(simple,m,r),A(proper,m,r))))));
  if(!kind)return E(IMP(base,AND(EQ(D,A(join,N,R0)),A(disjoint,N,R0))));
  Symbol rep=require_map_snip_reverse_representative(s),edge=require_map_edge(s),at=require_graph_apply(s);
  const DefinitionExpr *u=A(rep,PAIR(m,r),x),*ex=A(at,U(edge,m),x);
  if(kind==1){
    Symbol face=require_map_face_orbit(s),step=require_ring_cyclic_successor(s);
    const DefinitionExpr *places=AND(IN(u,N),EQ(A(face,m,u),A(face,m,x)));
    const DefinitionExpr *rows=AND(IMP(IN(x,N),EQ(u,x)),IMP(IN(x,R0),EQ(u,A(at,U(step,r),ex))));
    return E(IMP(AND(base,IN(x,D)),AND(places,rows)));
  }
  Symbol disk=require_map_snip_disk(s);
  return E(IMP(AND(base,IN(x,N)),EQ(A(rep,PAIR(m,r),ex),A(at,U(edge,A(disk,m,r)),x))));
}
static Symbol map_snip_reverse_carrier(DefinitionState *s){return map_snip_reverse_support(s,0);}
static Symbol map_snip_reverse_representative(DefinitionState *s){return map_snip_reverse_support(s,1);}
static Symbol map_snip_reverse_pull_edge(DefinitionState *s){return map_snip_reverse_support(s,2);}
static Symbol map_snip_reverse_face_pull(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),plain=require_map_plain(s),
    connected=require_map_connected(s),simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),darts=require_map_darts(s),
    reverse=require_map_mirror_ring(s),rem=require_map_snip_remainder(s),disk=require_map_snip_disk(s),
    orbit=require_map_face_orbit(s),rep=require_map_snip_reverse_representative(s);
  const DefinitionExpr *m=V0,*r=V1,*x=P0(R(Y)),*y=P1(R(Y)),*a=A(disk,m,r),*b=A(rem,m,A(reverse,m,r));
  const DefinitionExpr *D=U(darts,b),*u=A(rep,PAIR(m,r),x),*v=A(rep,PAIR(m,r),y);
  const DefinitionExpr *base=AND(U(valid,m),AND(U(planar,m),AND(U(plain,m),AND(U(connected,m),AND(A(simple,m,r),A(proper,m,r))))));
  return E(IMP(AND(base,AND(IN(x,D),IN(y,D))),EQ(IN(y,A(orbit,b,x)),IN(v,A(orbit,a,u)))));
}
static Symbol map_snip_reverse_color(DefinitionState *s,bool extension){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),plain=require_map_plain(s),
    connected=require_map_connected(s),simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),
    reverse=require_map_mirror_ring(s),rem=require_map_snip_remainder(s),disk=require_map_snip_disk(s),
    color=require_map_coloring(s),extend=require_map_snip_reverse_extend_coloring(s);
  const DefinitionExpr *m=V0,*r=V1,*k=R(Y),*a=A(disk,m,r),*b=A(rem,m,A(reverse,m,r));
  const DefinitionExpr *base=AND(U(valid,m),AND(U(planar,m),AND(U(plain,m),AND(U(connected,m),AND(A(simple,m,r),A(proper,m,r))))));
  const DefinitionExpr *old=A(color,extension?a:b,k),*new=A(color,extension?b:a,extension?A(extend,PAIR(m,r),k):k);
  return E(IMP(AND(base,old),new));
}
static Symbol map_snip_reverse_extend_color(DefinitionState *s){return map_snip_reverse_color(s,true);}
static Symbol map_snip_reverse_restrict_color(DefinitionState *s){return map_snip_reverse_color(s,false);}
static Symbol map_snip_reverse_traces(DefinitionState *s,bool family){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),plain=require_map_plain(s),
    connected=require_map_connected(s),simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),
    reverse=require_map_mirror_ring(s),rem=require_map_snip_remainder(s),disk=require_map_snip_disk(s),
    realization=require_map_trace_realized(s),normal=require_to_list(s),back=require_ring_rotate_back(s),
    rev=four_color_patch_require(s,PATCH_REVERSE_LIST);
  const DefinitionExpr *m=V0,*r=V1,*t=R(Y),*q=A(reverse,m,r),*a=A(disk,m,r),*b=A(rem,m,q);
  const DefinitionExpr *w=U(back,U(rev,U(normal,q)));
  const DefinitionExpr *base=AND(U(valid,m),AND(U(planar,m),AND(U(plain,m),AND(U(connected,m),AND(A(simple,m,r),A(proper,m,r))))));
  if(family){
    Symbol traces=require_map_trace_family(s);
    return E(IMP(base,EQ(A(traces,a,r),A(traces,b,w))));
  }
  return E(IMP(base,EQ(A(realization,PAIR(a,r),t),A(realization,PAIR(b,w),t))));
}
static Symbol map_snip_reverse_cotrace(DefinitionState *s){return map_snip_reverse_traces(s,false);}
static Symbol map_snip_reverse_trace_family(DefinitionState *s){return map_snip_reverse_traces(s,true);}
static Symbol map_snip_remainder_degree(DefinitionState *s,bool cubic){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    rem=require_map_snip_remainder(s),minimal=require_map_minimal_counterexample(s),norm=require_to_list(s),
    image=require_function_image(s),rev=four_color_patch_require(s,PATCH_REVERSE_LIST);
  const DefinitionExpr *m=V0,*r=V1,*guard=AND(U(valid,m),AND(U(planar,m),A(simple,m,r))),*side=A(rem,m,r),*w=U(norm,r);
  if(cubic){
    Symbol quasi=require_map_quasicubic(s);
    return E(IMP(AND(guard,U(minimal,m)),A(quasi,side,U(rev,w))));
  }
  Symbol darts=require_map_darts(s),interior=require_map_disk_edge_interior(s),select=require_select(s),orbit=require_map_node_orbit(s);
  const DefinitionExpr *x=R(Y),*J=A(select,U(darts,m),NOT(IN(B,L(A(interior,m,r)))));
  return E(IMP(AND(guard,AND(IN(x,J),NOT(IN(x,U(image,w))))),EQ(A(orbit,side,x),A(orbit,m,x))));
}
static Symbol map_snip_remainder_node_orbit(DefinitionState *s){return map_snip_remainder_degree(s,false);}
static Symbol map_snip_remainder_quasicubic(DefinitionState *s){return map_snip_remainder_degree(s,true);}
static Symbol map_snip_kempe_closed(DefinitionState *s,bool disk){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
    simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),normal=require_to_list(s),
    len=require_list_length(s),family=require_map_trace_family(s),closed=require_kempe_closed(s);
  Symbol side=disk?require_map_snip_disk(s):require_map_snip_remainder(s);
  Symbol rev=four_color_patch_require(s,PATCH_REVERSE_LIST);
  const DefinitionExpr *m=V0,*r=V1,*w=U(normal,r);
  const DefinitionExpr *boundary=disk?A(proper,m,r):IN(ZERO,U(len,w));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),AND(A(simple,m,r),boundary)));
  const DefinitionExpr *word=disk?r:U(rev,w);
  return E(IMP(guard,A(closed,U(len,word),A(family,A(side,m,r),word))));
}
static Symbol map_snip_disk_kempe_closed(DefinitionState *s){return map_snip_kempe_closed(s,true);}
static Symbol map_snip_remainder_kempe_closed(DefinitionState *s){return map_snip_kempe_closed(s,false);}
static Symbol map_sew_side_boundary(DefinitionState *s,bool remainder){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),closed=require_closed_under(s),
    inj=require_injective_function(s),norm=require_to_list(s),image=require_function_image(s);
  Symbol field=remainder?require_map_node(s):require_map_edge(s);
  Symbol cycle=remainder?require_map_node_perimeter(s):require_map_simple_edge_cycle(s);
  const DefinitionExpr *m=R(X),*r=R(Y),*w=U(norm,r),*R0=U(image,w);
  return E(IMP(AND(U(valid,m),A(cycle,m,r)),AND(U(inj,w),A(closed,R0,U(field,m)))));
}
static Symbol map_sew_disk_boundary(DefinitionState *s){return map_sew_side_boundary(s,false);}
static Symbol map_sew_remainder_boundary(DefinitionState *s){return map_sew_side_boundary(s,true);}
static Symbol map_sew_injections(DefinitionState *s){
  Operations o=operations(s);Symbol disk=require_map_sew_disk_injection(s),rem=require_map_sew_remainder_injection(s),
    normal=require_to_list(s),rev=four_color_patch_require(s,PATCH_REVERSE_LIST),
    domain=require_function_domain(s),image=require_function_image(s),len=require_list_length(s),
    at=require_graph_apply(s),darts=require_map_darts(s),inj=require_injective_function(s),
    select=require_select(s),guard=require_map_sew_boundary_data(s);
  const DefinitionExpr *d=R(X),*r=R(Y),*wd=U(normal,P1(d)),*wr=U(normal,P1(r));
  const DefinitionExpr *D=U(darts,P0(d)),*C=U(darts,P0(r)),*hd=U(disk,P0(d)),*hr=A(rem,d,r);
  const DefinitionExpr *off=A(select,C,NOT(IN(B,L(U(image,wr)))));
  const DefinitionExpr *a=AND(U(inj,hd),EQ(U(domain,hd),D)),*b=AND(U(inj,hr),EQ(U(domain,hr),C));
  const DefinitionExpr *on=AI(IN(B,L(U(len,wr))),
    EQ(A(at,L(hr),A(at,L(wr),B)),PAIR(ZERO,A(at,L(U(rev,wd)),B))));
  const DefinitionExpr *outside=AI(IN(B,L(off)),EQ(A(at,L(hr),B),PAIR(ONE,B)));
  return E(IMP(A(guard,d,r),AND(AND(a,b),AND(on,outside))));
}
static Symbol map_sew_partition_or_fields(DefinitionState *s,bool fields){
  Operations o=operations(s);Symbol disk=require_map_sew_disk_injection(s),remainder=require_map_sew_remainder_injection(s),
    graph=require_function_graph(s),normal=require_to_list(s),image=require_function_image(s),darts=require_map_darts(s),
    select=require_select(s),join=definition_symbol(s,"set.Union2"),apart=definition_symbol(s,"set.Disjoint"),
    guard=require_map_sew_boundary_data(s);
  const DefinitionExpr *d=R(X),*r=R(Y),*m=P0(d),*n=P0(r);
  const DefinitionExpr *D=U(darts,m),*C=U(darts,n),*hd=U(disk,m),*hr=A(remainder,d,r);
  const DefinitionExpr *Rd=U(image,U(normal,P1(d))),*Rr=U(image,U(normal,P1(r)));
  const DefinitionExpr *a=A(select,D,NOT(IN(B,L(Rd)))),*b=A(select,C,NOT(IN(B,L(Rr))));
  const DefinitionExpr *H=U(image,hd),*J=U(image,hr),*Q=U(image,A(graph,b,PAIR(ONE,B))),*M=A(join,H,Q);
  if(!fields){
    const DefinitionExpr *P=U(image,A(graph,a,PAIR(ZERO,B))),*S=U(image,A(graph,Rd,PAIR(ZERO,B)));
    const DefinitionExpr *pieces=AND(EQ(M,A(join,P,J)),AND(A(apart,P,J),AND(A(apart,H,Q),EQ(J,A(join,Q,S)))));
    return E(IMP(A(guard,d,r),pieces));
  }
  Symbol sew=require_map_sew_map(s),valid=require_is_finite_map(s),edge=require_map_edge(s),node=require_map_node(s),at=require_graph_apply(s);
  const DefinitionExpr *ambient=A(sew,d,r);
  const DefinitionExpr *dx=A(at,L(hd),B),*rx=A(at,L(hr),B);
  const DefinitionExpr *de=AI(AND(IN(B,L(D)),NOT(IN(B,L(Rd)))),EQ(A(at,L(hd),A(at,L(U(edge,m)),B)),A(at,L(U(edge,ambient)),dx)));
  const DefinitionExpr *dn=AI(IN(B,L(D)),EQ(A(at,L(hd),A(at,L(U(node,m)),B)),A(at,L(U(node,ambient)),dx)));
  const DefinitionExpr *re=AI(IN(B,L(C)),EQ(A(at,L(hr),A(at,L(U(edge,n)),B)),A(at,L(U(edge,ambient)),rx)));
  const DefinitionExpr *rn=AI(AND(IN(B,L(C)),NOT(IN(B,L(Rr)))),EQ(A(at,L(hr),A(at,L(U(node,n)),B)),A(at,L(U(node,ambient)),rx)));
  return E(IMP(A(guard,d,r),AND(U(valid,ambient),AND(EQ(U(darts,ambient),M),AND(de,AND(dn,AND(re,rn)))))));
}
static Symbol map_sew_carrier_partitions(DefinitionState *s){return map_sew_partition_or_fields(s,false);}
static Symbol map_sew_field_laws(DefinitionState *s){return map_sew_partition_or_fields(s,true);}
static Symbol map_sew_patch_valid(DefinitionState *s){
  Operations o=operations(s);Symbol guard=require_map_sew_boundary_data(s),sew=require_map_sew_patch(s),
    valid=four_color_patch_require(s,PATCH_VALID);
  return E(IMP(A(guard,R(X),R(Y)),U(valid,A(sew,R(X),R(Y)))));
}
static Symbol face_orbit_color(DefinitionState *s,bool contract){
  Operations o=operations(s);Symbol color=contract?require_map_contract_coloring(s):require_map_coloring(s),clamp=require_to_four_color(s),
    orbit=require_map_face_orbit(s),darts=require_map_darts(s),at=require_graph_apply(s);
  const DefinitionExpr *m=contract?P0(V0):V0,*k=V1,*x=P0(R(Y)),*y=P1(R(Y));
  const DefinitionExpr *guard=AND(A(color,V0,k),AND(IN(x,U(darts,m)),IN(y,A(orbit,m,x))));
  return E(IMP(guard,EQ(U(clamp,A(at,k,y)),U(clamp,A(at,k,x)))));
}
static Symbol map_coloring_face_orbit(DefinitionState *s){return face_orbit_color(s,false);}
static Symbol map_contract_coloring_face_orbit(DefinitionState *s){return face_orbit_color(s,true);}
static Symbol map_closed_edge_node(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),closed=require_closed_under(s),
    edge=require_map_edge(s),node=require_map_node(s),mapClosed=require_map_closed(s);
  const DefinitionExpr *m=R(X),*a=R(Y);
  const DefinitionExpr *stable=AND(A(closed,a,U(edge,m)),A(closed,a,U(node,m)));
  return E(IMP(AND(U(valid,m),AND(SUBSET(a,U(darts,m)),stable)),A(mapClosed,m,a)));
}
static Symbol map_connected_component(DefinitionState *s){
  Operations o=operations(s);Symbol connected=require_map_connected(s),component=require_map_component(s),darts=require_map_darts(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*D=U(darts,m);
  return E(IMP(AND(U(connected,m),IN(x,D)),EQ(A(component,m,x),D)));
}
static Symbol map_snip_disk_edge_cycle(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    cut=require_map_snip_disk(s),cycle=require_map_simple_edge_cycle(s);
  const DefinitionExpr *m=V0,*r=V1,*guard=AND(U(valid,m),AND(U(planar,m),A(simple,m,r)));
  return E(IMP(guard,A(cycle,A(cut,m,r),r)));
}
static Symbol map_snip_remainder_perimeter(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    cut=require_map_snip_remainder(s),perimeter=require_map_node_perimeter(s),normal=require_to_list(s),
    reverse=four_color_patch_require(s,PATCH_REVERSE_LIST);
  const DefinitionExpr *m=V0,*r=V1,*guard=AND(U(valid,m),AND(U(planar,m),A(simple,m,r)));
  return E(IMP(guard,A(perimeter,A(cut,m,r),U(reverse,U(normal,r)))));
}
static Symbol map_snip_patch_valid(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    cut=require_map_snip_patch(s),patch=four_color_patch_require(s,PATCH_VALID);
  const DefinitionExpr *m=V0,*r=V1,*guard=AND(U(valid,m),AND(U(planar,m),A(simple,m,r)));
  return E(IMP(guard,U(patch,A(cut,m,r))));
}
static Symbol map_snip_replacement(DefinitionState *s,bool traces){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
    simple=require_map_simple_rlink_ring(s),disk=require_map_snip_disk(s),rem=require_map_snip_remainder(s),
    chord=require_map_chordless_edge_boundary(s),perim=require_map_node_perimeter(s),len=require_list_length(s),
    norm=require_to_list(s),planar=require_map_planar(s),bridge=require_map_bridgeless(s),plain=require_map_plain(s),
    connected=require_map_connected(s),quasi=require_map_quasicubic(s),darts=require_map_darts(s),
    card=require_nat_cardinality(s),sew=require_map_sew_map(s),colorable=require_map_colorable(s);
  const DefinitionExpr *m=V0,*r=V1,*n=U(len,U(norm,r)),*D=A(disk,m,r),*R0=A(rem,m,r);
  const DefinitionExpr *b=P0(R(Y)),*w=P1(R(Y));
  const DefinitionExpr *ambient=AND(U(valid,m),AND(U(minimal,m),AND(A(simple,m,r),AND(IN(ZERO,n),A(chord,D,r)))));
  const DefinitionExpr *seam=AND(A(perim,b,w),EQ(U(len,U(norm,w)),n));
  const DefinitionExpr *geometry=AND(U(connected,b),AND(U(planar,b),AND(U(bridge,b),AND(U(plain,b),A(quasi,b,w)))));
  const DefinitionExpr *smaller=IN(U(card,U(darts,b)),U(card,U(darts,R0)));
  const DefinitionExpr *replacement=AND(U(valid,b),AND(seam,AND(geometry,smaller)));
  if(traces){
    Symbol family=require_map_trace_family(s),rev=four_color_patch_require(s,PATCH_REVERSE_LIST),rot=require_list_rotate_once(s);
    const DefinitionExpr *t=P0(B),*u=P1(B),*left=A(family,D,r),*right=A(family,b,w);
    return E(IMP(AND(ambient,replacement),EX(AND(IN(t,L(left)),AND(IN(u,L(right)),EQ(u,U(rot,U(rev,t))))))));
  }
  return E(IMP(AND(ambient,replacement),U(colorable,A(sew,PAIR(D,r),R(Y)))));
}
static Symbol map_snip_replacement_colorable(DefinitionState *s){return map_snip_replacement(s,false);}
static Symbol map_snip_replacement_trace_hit(DefinitionState *s){return map_snip_replacement(s,true);}
static Symbol map_snip_opposite_trace_glue(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),plain=require_map_plain(s),
    connected=require_map_connected(s),simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),
    mirror=require_map_mirror_ring(s),disk=require_map_snip_disk(s),family=require_map_trace_family(s),
    reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),colorable=require_map_colorable(s);
  const DefinitionExpr *m=V0,*r=V1,*q=A(mirror,m,r),*x=P0(R(Y)),*y=P1(R(Y));
  const DefinitionExpr *base=AND(U(valid,m),AND(U(planar,m),AND(U(plain,m),
    AND(U(connected,m),AND(A(simple,m,r),A(proper,m,r))))));
  const DefinitionExpr *traces=AND(IN(x,A(family,A(disk,m,r),r)),
    AND(IN(y,A(family,A(disk,m,q),q)),EQ(x,U(reverse,y))));
  return E(IMP(AND(base,traces),U(colorable,m)));
}
static Symbol map_snip_birkhoff_short(DefinitionState *s,unsigned n,bool chordlessPremise){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
    simple=require_map_simple_rlink_ring(s),normal=require_to_list(s),length=require_list_length(s),
    nontrivial=require_map_nontrivial_ring(s),N=four_color_replacement_ordinal(s,n),
    threshold=four_color_replacement_ordinal(s,n==5?1:0);
  const DefinitionExpr *m=V0,*r=V1;
  const DefinitionExpr *seam=EQ(U(length,U(normal,r)),R(N));
  if(chordlessPremise){
    Symbol mirror=require_map_mirror_ring(s),disk=require_map_snip_disk(s),chordless=require_map_chordless_edge_boundary(s);
    const DefinitionExpr *q=A(mirror,m,r);
    seam=AND(seam,AND(A(chordless,A(disk,m,r),r),A(chordless,A(disk,m,q),q)));
    Symbol seamSymbol=E(seam);
    const DefinitionExpr *base=AND(U(valid,m),AND(U(minimal,m),AND(A(simple,m,r),R(seamSymbol))));
    return E(IMP(base,NOT(A(nontrivial,R(X),R(threshold)))));
  }
  const DefinitionExpr *base=AND(U(valid,m),AND(U(minimal,m),
    AND(A(simple,m,r),seam)));
  return E(IMP(base,NOT(A(nontrivial,R(X),R(threshold)))));
}
static Symbol map_snip_birkhoff_two(DefinitionState *s){return map_snip_birkhoff_short(s,2,false);}
static Symbol map_snip_birkhoff_three(DefinitionState *s){return map_snip_birkhoff_short(s,3,false);}
static Symbol map_snip_birkhoff_four(DefinitionState *s){return map_snip_birkhoff_short(s,4,false);}
static Symbol map_snip_birkhoff_five(DefinitionState *s){return map_snip_birkhoff_short(s,5,false);}
static Symbol map_snip_birkhoff_four_chordless(DefinitionState *s){return map_snip_birkhoff_short(s,4,true);}
static Symbol map_snip_birkhoff_five_chordless(DefinitionState *s){return map_snip_birkhoff_short(s,5,true);}
static Symbol map_snip_short_ring_small_side(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
    simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),list=require_to_list(s),len=require_list_length(s),
    inner=require_map_disk_face_interior(s),outer=require_map_disk_face_exterior(s),face=require_map_face_orbit(s),
    card=require_nat_cardinality(s),image=definition_symbol(s,"set.Image");
  Symbol five=four_color_replacement_ordinal(s,5),six=four_color_replacement_ordinal(s,6);
  const DefinitionExpr *m=V0,*r=V1,*n=U(len,U(list,r)),*label=A(face,L(m),B);
  const DefinitionExpr *in=U(card,A(image,A(inner,m,r),label)),*out=U(card,A(image,A(outer,m,r),label));
  const DefinitionExpr *empty=OR(NOT(IN(ZERO,in)),NOT(IN(ZERO,out))),*one=OR(NOT(IN(ONE,in)),NOT(IN(ONE,out)));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),AND(A(simple,m,r),AND(A(proper,m,r),IN(n,R(six))))));
  return E(IMP(guard,OR(empty,AND(EQ(n,R(five)),one))));
}
static Symbol map_disk_strict_face_small_count(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),inner=require_map_disk_face_interior(s),
    face=require_map_face_orbit(s),card=require_nat_cardinality(s),image=definition_symbol(s,"set.Image");
  const DefinitionExpr *m=V0,*r=V1,*area=A(inner,m,r),*count=U(card,A(image,area,A(face,L(m),B)));
  const DefinitionExpr *empty=EQ(area,ZERO),*single=EX(EQ(L(area),A(face,L(m),B)));
  return E(IMP(U(valid,m),AND(IMP(NOT(IN(ZERO,count)),empty),IMP(NOT(IN(ONE,count)),OR(empty,single)))));
}
/* X=(ambient,ring), Y is a live dart in the unique strict face. */
static Symbol map_snip_pentagon_spoke_cycle(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
    simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),darts=require_map_darts(s),
    norm=require_to_list(s),range=require_function_image(s),len=require_list_length(s),spoke=require_map_spoke_ring(s),
    inside=require_map_disk_face_interior(s),face=require_map_face_orbit(s),cycle=require_ring_cyclic_successor(s),
    e=require_map_edge(s),f=require_map_face(s),at=require_graph_apply(s),five=four_color_replacement_ordinal(s,5);
  const DefinitionExpr *m=V0,*r=V1,*u=R(Y),*w=U(norm,r),*rim=U(range,w),*sRim=U(range,U(norm,A(spoke,m,u)));
  const DefinitionExpr *site=AND(IN(u,U(darts,m)),EQ(A(inside,m,r),A(face,m,u)));
  const DefinitionExpr *shape=AND(A(simple,m,r),AND(A(proper,m,r),AND(EQ(U(len,w),R(five)),site)));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),shape));
  const DefinitionExpr *lhs=A(at,L(U(cycle,r)),B),*edge=A(at,L(U(e,m)),B),*F=L(U(f,m));
  return E(IMP(guard,AND(EQ(rim,sRim),AI(IN(B,L(rim)),EQ(lhs,A(at,F,A(at,F,edge)))))));
}
static Symbol map_snip_pentagon_center_band(DefinitionState *s){
  Operations o=operations(s);
  Symbol minimal=require_map_minimal_counterexample(s),simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),
    darts=require_map_darts(s),norm=require_to_list(s),len=require_list_length(s),spoke=require_map_spoke_ring(s),
    band=require_map_face_band(s),face=require_map_face_orbit(s),in=require_map_disk_face_interior(s),
    out=require_map_disk_face_exterior(s),nontrivial=require_map_nontrivial_ring(s),card=require_nat_cardinality(s),
    image=definition_symbol(s,"set.Image"),five=four_color_replacement_ordinal(s,5);
  const DefinitionExpr *m=V0,*r=V1,*label=A(face,L(m),B);
  const DefinitionExpr *n=U(len,U(norm,r)),*a=U(card,A(image,A(in,m,r),label)),*b=U(card,A(image,A(out,m,r),label));
  const DefinitionExpr *small=OR(NOT(IN(ONE,a)),NOT(IN(ONE,b)));
  const DefinitionExpr *shape=AND(EQ(n,R(five)),AND(A(nontrivial,R(X),ZERO),small));
  const DefinitionExpr *guard=AND(U(minimal,m),AND(A(simple,m,r),AND(A(proper,m,r),shape)));
  const DefinitionExpr *row=EQ(L(A(band,m,r)),A(band,L(m),A(spoke,L(m),B)));
  return E(IMP(guard,EA(IN(B,L(U(darts,m))),row)));
}
static Symbol map_snip_edge_region(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),plain=require_map_plain(s),
    simple=require_map_simple_rlink_ring(s),darts=require_map_darts(s),region=require_map_disk_node_region(s),
    edge=require_map_edge(s),at=require_graph_apply(s),normal=require_to_list(s),image=require_function_image(s);
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*p=U(image,U(normal,r)),*inside=A(region,m,r);
  const DefinitionExpr *y=A(at,U(edge,m),x);
  const DefinitionExpr *base=AND(U(valid,m),AND(U(planar,m),AND(U(plain,m),A(simple,m,r))));
  return E(IMP(AND(base,IN(x,U(darts,m))),
    EQ(IN(x,inside),OR(IN(x,p),AND(IN(y,inside),NOT(IN(y,p)))))));
}
/* X=(M,(parent,(first,second))), Y=(chord dart,(left arc,right arc)).
 * The arcs here are their ranges, with no repeated endpoint. */
static Symbol map_snip_chord_region_partition(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),plain=require_map_plain(s),
    connected=require_map_connected(s),simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),
    darts=require_map_darts(s),region=require_map_disk_node_region(s),inside=require_map_disk_edge_interior(s),
    edge=require_map_edge(s),at=require_graph_apply(s),normal=require_to_list(s),image=require_function_image(s),
    join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton"),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *m=V0,*r=P0(V1),*a=P0(P1(V1)),*b=P1(P1(V1)),*z=P0(R(Y)),*ends=P1(R(Y));
  const DefinitionExpr *l=P0(ends),*h=P1(ends),*e=A(at,U(edge,m),z);
  const DefinitionExpr *ambient=AND(U(valid,m),AND(U(planar,m),AND(U(plain,m),U(connected,m))));
  const DefinitionExpr *rings=AND(A(simple,m,r),AND(A(proper,m,r),AND(A(simple,m,a),A(simple,m,b))));
  const DefinitionExpr *split=AND(EQ(U(image,U(normal,r)),A(join,l,h)),
    AND(EQ(U(image,U(normal,a)),A(join,U(single,z),h)),AND(EQ(U(image,U(normal,b)),A(join,U(single,e),l)),A(disjoint,l,h))));
  const DefinitionExpr *guard=AND(ambient,AND(rings,AND(IN(z,A(inside,m,r)),split)));
  const DefinitionExpr *p=IN(B,L(A(region,m,r))),*q=IN(B,L(A(region,m,a))),*t=IN(B,L(A(region,m,b)));
  const DefinitionExpr *united=OR(q,t),*partition=AND(AND(IMP(p,united),IMP(united,p)),NOT(AND(q,t)));
  return E(IMP(guard,AI(IN(B,L(U(darts,m))),partition)));
}
/* X=map, Y=(chord dart,((left head,left tail),(right head,right tail))). */
enum ChordCutResult {CHORD_CUT_PARTITION,CHORD_CUT_STRICT,CHORD_CUT_BANDS};
static Symbol map_snip_chord_cut_statement(DefinitionState *s,enum ChordCutResult kind){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),plain=require_map_plain(s),
    bridge=require_map_bridgeless(s),connected=require_map_connected(s),simple=require_map_simple_rlink_ring(s),
    proper=require_map_proper_ring(s),darts=require_map_darts(s),disk=require_map_disk_node_region(s),
    interior=require_map_disk_edge_interior(s),edge=require_map_edge(s),at=require_graph_apply(s),
    cons=require_list_cons(s),concat=require_list_concat(s),face=require_map_face_orbit(s),
    innerFace=require_map_disk_face_interior(s),meet=require_intersection(s);
  const DefinitionExpr *m=R(X),*z=P0(R(Y)),*arcs=P1(R(Y)),*a=P0(P0(arcs)),*b=P0(P1(arcs));
  const DefinitionExpr *left=A(cons,a,P1(P0(arcs))),*right=A(cons,b,P1(P1(arcs))),*parent=A(concat,left,right);
  const DefinitionExpr *e=A(at,U(edge,m),z),*first=A(cons,z,right),*second=A(cons,e,left);
  const DefinitionExpr *geometry=AND(U(valid,m),AND(U(planar,m),AND(U(plain,m),AND(U(bridge,m),U(connected,m)))));
  const DefinitionExpr *faces=AND(EQ(A(face,m,z),A(face,m,a)),EQ(A(face,m,e),A(face,m,b)));
  const DefinitionExpr *chord=AND(IN(z,A(interior,m,parent)),faces);
  const DefinitionExpr *rings=AND(A(simple,m,parent),AND(A(proper,m,parent),chord));
  const DefinitionExpr *p=IN(B,L(A(disk,m,parent))),*q=IN(B,L(A(disk,m,first))),*r=IN(B,L(A(disk,m,second)));
  const DefinitionExpr *united=OR(q,r),*partition=AND(AND(IMP(p,united),IMP(united,p)),NOT(AND(q,r)));
  const DefinitionExpr *children=AND(AND(A(simple,m,first),A(proper,m,first)),AND(A(simple,m,second),A(proper,m,second)));
  const DefinitionExpr *parentFaces=A(innerFace,m,parent),*firstFaces=A(innerFace,m,first),*secondFaces=A(innerFace,m,second);
  const DefinitionExpr *pieces=AND(EQ(firstFaces,A(meet,parentFaces,A(disk,m,first))),EQ(secondFaces,A(meet,parentFaces,A(disk,m,second))));
  Symbol band=require_map_face_band(s);
  const DefinitionExpr *parentBand=A(band,m,parent),*contained=AND(SUBSET(A(band,m,first),parentBand),SUBSET(A(band,m,second),parentBand));
  const DefinitionExpr *result=kind==CHORD_CUT_STRICT?pieces:kind==CHORD_CUT_BANDS?contained:AND(children,AI(IN(B,L(U(darts,m))),partition));
  return E(IMP(AND(geometry,rings),result));
}
static Symbol map_snip_chord_cut(DefinitionState *s){return map_snip_chord_cut_statement(s,CHORD_CUT_PARTITION);}
static Symbol map_snip_chord_cut_strict(DefinitionState *s){return map_snip_chord_cut_statement(s,CHORD_CUT_STRICT);}
static Symbol map_snip_chord_cut_bands(DefinitionState *s){return map_snip_chord_cut_statement(s,CHORD_CUT_BANDS);}
static Symbol map_snip_chord_band_contained(DefinitionState *s){
  Operations o=operations(s);
  Symbol orbit=require_map_face_orbit(s),band=require_map_face_band(s),
    norm=require_to_list(s),image=require_function_image(s),join=definition_symbol(s,"set.Union2"),
    singleton=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *m=V0,*r=P0(V1),*c=P1(V1),*x=P0(R(Y)),*z=P1(R(Y));
  const DefinitionExpr *parent=U(image,U(norm,r)),*child=U(image,U(norm,c));
  const DefinitionExpr *guard=AND(SUBSET(child,A(join,parent,U(singleton,x))),
    AND(IN(z,parent),EQ(A(orbit,m,x),A(orbit,m,z))));
  return E(IMP(guard,SUBSET(A(band,m,c),A(band,m,r))));
}
static Symbol map_snip_chord_face_transfer(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),region=require_map_disk_node_region(s),
    band=require_map_face_band(s),nontrivial=require_map_nontrivial_ring(s);
  const DefinitionExpr *m=V0,*r=P0(V1),*a=P0(P1(V1)),*b=P1(P1(V1));
  const DefinitionExpr *p=IN(B,L(A(region,m,r))),*q=IN(B,L(A(region,m,a))),*t=IN(B,L(A(region,m,b)));
  const DefinitionExpr *u=OR(q,t),*partition=AND(AND(IMP(p,u),IMP(u,p)),NOT(AND(q,t)));
  const DefinitionExpr *parts=AI(IN(B,L(U(darts,m))),partition);
  const DefinitionExpr *same=AND(SUBSET(A(band,m,a),A(band,m,r)),SUBSET(A(band,m,b),A(band,m,r)));
  const DefinitionExpr *in=AND(U(valid,m),AND(parts,AND(same,A(nontrivial,PAIR(m,r),R(Y)))));
  return E(IMP(in,OR(A(nontrivial,PAIR(m,a),ZERO),A(nontrivial,PAIR(m,b),ZERO))));
}
static Symbol map_snip_chord_witness(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),bridge=require_map_bridgeless(s),
    simple=require_map_simple_rlink_ring(s),disk=require_map_snip_disk(s),chordless=require_map_chordless_edge_boundary(s),
    norm=require_to_list(s),image=require_function_image(s),edge=require_map_edge(s),at=require_graph_apply(s),
    inside=require_map_disk_edge_interior(s),orbit=require_map_face_orbit(s),next=require_ring_cyclic_successor(s),
    darts=require_map_darts(s);
  const DefinitionExpr *m=V0,*r=V1,*D=A(disk,m,r);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(U(bridge,m),AND(A(simple,m,r),NOT(A(chordless,D,r))))));
  const DefinitionExpr *z=P0(B),*x=P0(P1(B)),*y=P1(P1(B)),*cut=U(image,U(norm,L(r)));
  const DefinitionExpr *neighbors=OR(EQ(y,A(at,L(U(next,r)),x)),EQ(x,A(at,L(U(next,r)),y)));
  const DefinitionExpr *ez=A(at,L(U(edge,m)),z),*F=L(m),*carrier=L(U(darts,m));
  const DefinitionExpr *faces=AND(EQ(A(orbit,F,z),A(orbit,F,x)),EQ(A(orbit,F,ez),A(orbit,F,y)));
  const DefinitionExpr *core=AND(IN(z,L(A(inside,m,r))),AND(AND(IN(z,carrier),IN(ez,carrier)),faces));
  const DefinitionExpr *data=AND(IN(x,cut),AND(IN(y,cut),AND(NOT(EQ(x,y)),AND(NOT(neighbors),core))));
  return E(IMP(guard,EX(data)));
}
static Symbol replacement_chord_shortens(DefinitionState *s,unsigned n){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),plain=require_map_plain(s),
    bridge=require_map_bridgeless(s),connected=require_map_connected(s),simple=require_map_simple_rlink_ring(s),
    proper=require_map_proper_ring(s),nontrivial=require_map_nontrivial_ring(s),disk=require_map_snip_disk(s),
    chordless=require_map_chordless_edge_boundary(s),len=require_list_length(s),norm=require_to_list(s);
  Symbol N=four_color_replacement_ordinal(s,n),three=four_color_replacement_ordinal(s,3),four=four_color_replacement_ordinal(s,4);
  const DefinitionExpr *m=V0,*r=V1,*size=U(len,U(norm,r));
  const DefinitionExpr *geom=AND(U(valid,m),AND(U(planar,m),AND(U(plain,m),AND(U(bridge,m),U(connected,m)))));
  const DefinitionExpr *ring=AND(A(simple,m,r),AND(A(proper,m,r),AND(EQ(size,R(N)),A(nontrivial,R(X),R(Y)))));
  const DefinitionExpr *guard=AND(geom,AND(ring,NOT(A(chordless,A(disk,m,r),r))));
  const DefinitionExpr *childSize=U(len,U(norm,B));
  Symbol row=n==4?E(EQ(childSize,R(three))):E(OR(EQ(childSize,R(three)),EQ(childSize,R(four))));
  return E(IMP(guard,EX(AND(A(simple,L(m),B),AND(A(nontrivial,PAIR(L(m),B),ZERO),R(row))))));
}
static Symbol replacement_four_chord_shortens(DefinitionState *s){return replacement_chord_shortens(s,4);}
static Symbol replacement_five_chord_shortens(DefinitionState *s){return replacement_chord_shortens(s,5);}
static Symbol map_rlink_ring_from_face_match(DefinitionState *s){
  Operations o=operations(s);
  Symbol at=require_graph_apply(s),edge=require_map_edge(s),face=require_map_face_orbit(s),
    darts=require_map_darts(s),link=require_map_rlink(s);
  const DefinitionExpr *m=R(X),*x=P0(R(Y)),*y=P1(R(Y)),*D=U(darts,m),*e=A(at,U(edge,m),x);
  const DefinitionExpr *guard=AND(IN(x,D),AND(IN(y,D),EQ(A(face,m,e),A(face,m,y))));
  return E(IMP(guard,A(link,m,R(Y))));
}
/* X=(map,(oldStart,newStart)), Y is the tail. */
static Symbol map_rlink_path_retarget_start(DefinitionState *s){
  Operations o=operations(s);Symbol path=require_map_rlink_path(s),darts=require_map_darts(s),
    edge=require_map_edge(s),at=require_graph_apply(s),orbit=require_map_face_orbit(s);
  const DefinitionExpr *m=V0,*old=P0(V1),*next=P1(V1),*tail=R(Y),*e=U(edge,m);
  const DefinitionExpr *same=EQ(A(orbit,m,A(at,e,old)),A(orbit,m,A(at,e,next)));
  const DefinitionExpr *guard=AND(IN(next,U(darts,m)),AND(A(path,m,PAIR(old,tail)),same));
  return E(IMP(guard,A(path,m,PAIR(next,tail))));
}
/* X=(map,departure), Y=(old destination,new destination). */
static Symbol map_rlink_retarget_end(DefinitionState *s){
  Operations o=operations(s);Symbol link=require_map_rlink(s),face=require_map_face_orbit(s),darts=require_map_darts(s);
  const DefinitionExpr *m=V0,*x=V1,*y=P0(R(Y)),*z=P1(R(Y));
  const DefinitionExpr *known=AND(A(link,m,PAIR(x,y)),AND(IN(z,U(darts,m)),EQ(A(face,m,y),A(face,m,z))));
  return E(IMP(known,A(link,m,PAIR(x,z))));
}
/* X=(map,start), Y=(tail,new terminal). */
static Symbol map_rlink_list_path_snoc(DefinitionState *s){
  Operations o=operations(s);Symbol cons=require_list_cons(s),snoc=require_list_snoc(s),last=require_list_last_or(s),
    path=require_list_path(s),link=require_map_rlink(s);
  const DefinitionExpr *m=V0,*x=V1,*p=P0(R(Y)),*z=P1(R(Y)),*relation=A(link,L(m),B);
  const DefinitionExpr *old=A(path,A(cons,x,p),relation),*new=A(path,A(cons,x,A(snoc,p,z)),relation);
  const DefinitionExpr *close=A(link,m,PAIR(A(last,p,x),z));
  return E(IMP(AND(old,close),new));
}
/* Y=(start,tail). The ordinary list path has start prepended. */
static Symbol map_rlink_path_linear(DefinitionState *s){
  Operations o=operations(s);Symbol path=require_map_rlink_path(s),linear=require_list_path(s),
    cons=require_list_cons(s),list=require_to_list(s),range=require_function_image(s),
    darts=require_map_darts(s),link=require_map_rlink(s);
  const DefinitionExpr *m=R(X),*head=P0(R(Y)),*tail=P1(R(Y)),*word=A(cons,head,U(list,tail));
  const DefinitionExpr *covered=SUBSET(U(range,word),U(darts,m));
  return E(EQ(A(path,m,R(Y)),AND(covered,A(linear,word,A(link,L(m),B)))));
}
static Symbol map_rlink_path_empty_tail(DefinitionState *s){
  Operations o=operations(s);Symbol path=require_map_rlink_path(s),darts=require_map_darts(s);
  return E(IMP(IN(R(Y),U(darts,R(X))),A(path,R(X),PAIR(R(Y),ZERO))));
}
/* X=(map,(new head,old head)), Y=the old tail. */
static Symbol map_rlink_path_prepend_link(DefinitionState *s){
  Operations o=operations(s);Symbol path=require_map_rlink_path(s),link=require_map_rlink(s),cons=require_list_cons(s);
  const DefinitionExpr *m=V0,*x=P0(V1),*y=P1(V1),*p=R(Y);
  return E(IMP(AND(A(link,m,PAIR(x,y)),A(path,m,PAIR(y,p))),A(path,m,PAIR(x,A(cons,y,p)))));
}
/* X=(map,(head,old terminal)), Y=(old intermediate list,new terminal). */
static Symbol map_rlink_path_extend_terminal(DefinitionState *s){
  Operations o=operations(s);Symbol path=require_map_rlink_path(s),link=require_map_rlink(s),snoc=require_list_snoc(s);
  const DefinitionExpr *m=V0,*head=P0(V1),*y=P1(V1),*p=P0(R(Y)),*z=P1(R(Y));
  const DefinitionExpr *tail=A(snoc,p,y);
  return E(IMP(AND(A(path,m,PAIR(head,tail)),A(link,m,PAIR(y,z))),A(path,m,PAIR(head,A(snoc,tail,z)))));
}
static Symbol rlink_face_attachment(DefinitionState *s,bool attach){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),darts=require_map_darts(s),
    edge=require_map_edge(s),at=require_graph_apply(s),orbit=require_map_face_orbit(s),
    meet=require_intersection(s),connected=require_map_rlink_connected(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *m=attach?V0:R(X),*old=V1,*C=P0(R(Y)),*z=P1(R(Y));
  const DefinitionExpr *usable=AND(AND(U(valid,m),U(plain,m)),SUBSET(C,U(darts,m)));
  const DefinitionExpr *face=A(orbit,m,z);
  if(!attach)return E(IMP(usable,A(connected,m,A(meet,face,C))));
  const DefinitionExpr *old_region=A(meet,old,C),*next=A(meet,A(join,old,face),C),*e=A(at,U(edge,m),z);
  const DefinitionExpr *guard=AND(usable,AND(IN(z,C),AND(IN(e,old_region),A(connected,m,old_region))));
  return E(IMP(guard,A(connected,m,next)));
}
static Symbol map_rlink_single_face(DefinitionState *s){return rlink_face_attachment(s,false);}
static Symbol map_rlink_face_attachment(DefinitionState *s){return rlink_face_attachment(s,true);}
/* X=(map,start), Y=tail. Preserve the entire last dart and shorten only the tail. */
static Symbol map_rlink_path_simplify(DefinitionState *s){
  Operations o=operations(s);Symbol typed=require_is_list(s),claim=require_map_rlink_simplification(s);
  return E(IMP(U(typed,R(Y)),R(claim)));
}
static Symbol map_rlink_path_close(DefinitionState *s){
  Operations o=operations(s);Symbol linear=require_list_path(s),cons=require_list_cons(s),norm=require_to_list(s),
    range=require_function_image(s),darts=require_map_darts(s),link=require_map_rlink(s),typed=require_is_list(s),
    len=require_list_length(s),last=require_list_last_or(s),map=require_list_map(s),face=require_map_face_orbit(s),
    inj=require_injective_function(s),prefix=require_list_prefix(s),previous=definition_symbol(s,"set.Bigunion"),
    simple=require_map_simple_rlink_ring(s);
  const DefinitionExpr *m=V0,*start=V1,*tail=R(Y),*d=U(darts,m),*tailRange=U(range,U(norm,tail));
  const DefinitionExpr *w=A(cons,start,tail),*walk=A(linear,w,A(link,L(m),B));
  const DefinitionExpr *classes=A(map,tail,A(face,L(m),B)),*active=IN(ZERO,U(len,tail));
  const DefinitionExpr *same=EQ(A(face,m,A(last,tail,ZERO)),A(face,m,start));
  const DefinitionExpr *end=AND(U(inj,U(norm,classes)),AND(active,same));
  const DefinitionExpr *guard=AND(U(typed,tail),AND(IN(start,d),AND(SUBSET(tailRange,d),AND(walk,end))));
  const DefinitionExpr *p=A(prefix,tail,U(previous,U(len,tail))),*ring=A(cons,start,p),*support=SUBSET(U(range,U(norm,p)),tailRange);
  return E(IMP(guard,AND(U(typed,ring),AND(A(simple,m,ring),support))));
}
static Symbol map_rlink_ring_list_cycle(DefinitionState *s){
  Operations o=operations(s);Symbol simple=require_map_simple_rlink_ring(s),map=require_list_map(s),
    darts=require_map_darts(s),norm=require_to_list(s),range=require_function_image(s),face=require_map_face_orbit(s),
    link=require_map_rlink(s),cycle=require_list_cycle(s),inj=require_injective_function(s);
  const DefinitionExpr *m=R(X),*w=R(Y),*mapped=A(map,w,A(face,L(m),B));
  const DefinitionExpr *rim=U(range,U(norm,w)),*cycleBody=A(link,L(m),B);
  const DefinitionExpr *data=AND(SUBSET(rim,U(darts,m)),AND(U(inj,U(norm,mapped)),A(cycle,w,cycleBody)));
  return E(IMP(R(simple),data));
}
static Symbol map_rlink_ring_from_list_cycle(DefinitionState *s){
  Operations o=operations(s);Symbol simple=require_map_simple_rlink_ring(s),map=require_list_map(s),
    darts=require_map_darts(s),norm=require_to_list(s),range=require_function_image(s),face=require_map_face_orbit(s),
    link=require_map_rlink(s),cycle=require_list_cycle(s),inj=require_injective_function(s);
  const DefinitionExpr *m=R(X),*w=R(Y),*mapped=A(map,w,A(face,L(m),B));
  const DefinitionExpr *rim=U(range,U(norm,w)),*cycleBody=A(link,L(m),B);
  const DefinitionExpr *data=AND(SUBSET(rim,U(darts,m)),AND(U(inj,U(norm,mapped)),A(cycle,w,cycleBody)));
  return E(IMP(data,R(simple)));
}
/* X=(map,start), Y=tail. */
static Symbol map_rlink_cycle_from_tail(DefinitionState *s){
  Operations o=operations(s);Symbol simple=require_map_simple_rlink_ring(s),map=require_list_map(s),
    darts=require_map_darts(s),norm=require_to_list(s),range=require_function_image(s),face=require_map_face_orbit(s),
    link=require_map_rlink(s),path=require_list_path(s),inj=require_injective_function(s),
    cons=require_list_cons(s),last=require_list_last_or(s);
  const DefinitionExpr *m=V0,*x=V1,*p=R(Y),*w=A(cons,x,p),*d=U(darts,m),*mapped=U(norm,A(map,p,A(face,L(m),B)));
  const DefinitionExpr *fresh=NOT(IN(A(face,m,x),U(range,mapped)));
  const DefinitionExpr *row=A(link,m,PAIR(A(last,p,x),x));
  const DefinitionExpr *walk=A(path,w,A(link,L(m),B));
  const DefinitionExpr *known=AND(IN(x,d),AND(SUBSET(U(range,U(norm,p)),d),AND(walk,AND(U(inj,mapped),AND(fresh,row)))));
  return E(IMP(known,A(simple,m,w)));
}
static Symbol map_edge_face_distinct(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),bridge=require_map_bridgeless(s),darts=require_map_darts(s),
    at=require_graph_apply(s),edge=require_map_edge(s),orbit=require_map_face_orbit(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*e=A(at,U(edge,m),x);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(bridge,m),IN(x,U(darts,m))));
  return E(IMP(guard,NOT(EQ(A(orbit,m,x),A(orbit,m,e)))));
}
static Symbol map_minimal_node_third_face(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
    at=require_graph_apply(s),edge=require_map_edge(s),node=require_map_node(s),orbit=require_map_face_orbit(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*e=A(at,U(edge,m),x),*n=A(at,U(node,m),x);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),IN(x,U(darts,m))));
  return E(IMP(guard,AND(NOT(EQ(A(orbit,m,n),A(orbit,m,x))),NOT(EQ(A(orbit,m,n),A(orbit,m,e))))));
}
static Symbol replacement_two_rlink_ring(DefinitionState *s){
  Operations o=operations(s);
  Symbol dart=require_map_darts(s),orbit=require_map_face_orbit(s),link=require_map_rlink(s),simple=require_map_simple_rlink_ring(s),
    cons=require_list_cons(s),norm=require_to_list(s),len=require_list_length(s),image=require_function_image(s),
    upair=definition_symbol(s,"set.Upair"),two=four_color_replacement_ordinal(s,2);
  const DefinitionExpr *m=R(X),*x=P0(R(Y)),*y=P1(R(Y)),*D=U(dart,m),*r=A(cons,x,A(cons,y,ZERO));
  const DefinitionExpr *pairFaces=NOT(EQ(A(orbit,m,x),A(orbit,m,y)));
  const DefinitionExpr *links=AND(A(link,m,R(Y)),A(link,m,PAIR(y,x)));
  const DefinitionExpr *guard=AND(IN(x,D),AND(IN(y,D),AND(pairFaces,links)));
  const DefinitionExpr *shape=AND(EQ(U(len,U(norm,r)),R(two)),EQ(U(image,U(norm,r)),A(upair,x,y)));
  return E(IMP(guard,AND(A(simple,m,r),shape)));
}
static Symbol replacement_three_rlink_ring(DefinitionState *s){
  Operations o=operations(s);
  Symbol dart=require_map_darts(s),orbit=require_map_face_orbit(s),link=require_map_rlink(s),simple=require_map_simple_rlink_ring(s),
    cons=require_list_cons(s),norm=require_to_list(s),len=require_list_length(s),image=require_function_image(s),
    one=definition_symbol(s,"set.Singleton"),upair=definition_symbol(s,"set.Upair"),join=definition_symbol(s,"set.Union2"),
    three=four_color_replacement_ordinal(s,3);
  const DefinitionExpr *m=R(X),*x=P0(R(Y)),*y=P0(P1(R(Y))),*z=P1(P1(R(Y))),*D=U(dart,m);
  const DefinitionExpr *r=A(cons,x,A(cons,y,A(cons,z,ZERO))),*points=A(join,A(upair,x,y),U(one,z));
  const DefinitionExpr *a=A(orbit,m,x),*b=A(orbit,m,y),*c=A(orbit,m,z);
  const DefinitionExpr *live=AND(IN(x,D),AND(IN(y,D),IN(z,D)));
  const DefinitionExpr *different=AND(NOT(EQ(a,b)),AND(NOT(EQ(a,c)),NOT(EQ(b,c))));
  const DefinitionExpr *links=AND(A(link,m,PAIR(x,y)),AND(A(link,m,PAIR(y,z)),A(link,m,PAIR(z,x))));
  const DefinitionExpr *shape=AND(EQ(U(len,U(norm,r)),R(three)),EQ(U(image,U(norm,r)),points));
  return E(IMP(AND(live,AND(different,links)),AND(A(simple,m,r),shape)));
}
static Symbol replacement_four_rlink_ring(DefinitionState *s){
  Operations o=operations(s);
  Symbol dart=require_map_darts(s),orbit=require_map_face_orbit(s),link=require_map_rlink(s),simple=require_map_simple_rlink_ring(s),
    cons=require_list_cons(s),norm=require_to_list(s),len=require_list_length(s),image=require_function_image(s),
    upair=definition_symbol(s,"set.Upair"),join=definition_symbol(s,"set.Union2"),four=four_color_replacement_ordinal(s,4);
  const DefinitionExpr *m=R(X),*v=P1(R(Y)),*w=P1(v),*x=P0(R(Y)),*y=P0(v),*z=P0(w),*t=P1(w),*D=U(dart,m);
  const DefinitionExpr *r=A(cons,x,A(cons,y,A(cons,z,A(cons,t,ZERO)))),*points=A(join,A(upair,x,y),A(upair,z,t));
  const DefinitionExpr *a=A(orbit,m,x),*b=A(orbit,m,y),*c=A(orbit,m,z),*d=A(orbit,m,t);
  const DefinitionExpr *live=AND(IN(x,D),AND(IN(y,D),AND(IN(z,D),IN(t,D))));
  const DefinitionExpr *tail=AND(NOT(EQ(b,c)),AND(NOT(EQ(b,d)),NOT(EQ(c,d))));
  const DefinitionExpr *different=AND(NOT(EQ(a,b)),AND(NOT(EQ(a,c)),AND(NOT(EQ(a,d)),tail)));
  const DefinitionExpr *links=AND(A(link,m,PAIR(x,y)),AND(A(link,m,PAIR(y,z)),AND(A(link,m,PAIR(z,t)),A(link,m,PAIR(t,x)))));
  const DefinitionExpr *shape=AND(EQ(U(len,U(norm,r)),R(four)),EQ(U(image,U(norm,r)),points));
  return E(IMP(AND(live,AND(different,links)),AND(A(simple,m,r),shape)));
}
static Symbol map_double_dart(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
    at=require_graph_apply(s),edge=require_map_edge(s),orbit=require_map_face_orbit(s);
  const DefinitionExpr *m=R(X),*x=P0(R(Y)),*y=P1(R(Y)),*D=U(darts,m),*E0=U(edge,m);
  const DefinitionExpr *same=AND(EQ(A(orbit,m,x),A(orbit,m,y)),EQ(A(orbit,m,A(at,E0,x)),A(orbit,m,A(at,E0,y))));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),AND(IN(x,D),AND(IN(y,D),same))));
  return E(IMP(guard,EQ(x,y)));
}
static Symbol orbit_cycle_word_law(DefinitionState *s){
  Operations o=operations(s);
  Symbol finite=require_finite(s),perm=require_permutation_on(s),orbit=require_finite_orbit(s),word=require_orbit_cycle_word(s);
  Symbol len=require_list_length(s),list=require_is_list(s),norm=require_to_list(s),inj=require_injective_function(s),
    at=require_graph_apply(s),cycle=require_list_cycle(s),image=require_function_image(s),card=require_nat_cardinality(s);
  const DefinitionExpr *d=V0,*f=V1,*x=R(Y),*w=A(word,R(X),x),*p=U(norm,w),*n=U(len,w);
  const DefinitionExpr *a=A(orbit,PAIR(d,f),x),*row=EQ(A(at,L(f),P0(B)),P1(B));
  const DefinitionExpr *guard=AND(U(finite,d),AND(A(perm,d,f),IN(x,d)));
  const DefinitionExpr *shape=AND(U(list,w),AND(IN(ZERO,n),AND(U(inj,p),EQ(A(at,p,ZERO),x))));
  const DefinitionExpr *facts=AND(A(cycle,w,row),AND(EQ(U(image,p),a),EQ(n,U(card,a))));
  return E(IMP(guard,AND(shape,facts)));
}
static Symbol map_spoke_inverse(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s),
    at=require_graph_apply(s),node=require_map_node(s),spoke=require_map_spoke(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*D=U(darts,m),*N=U(node,m),*y=A(spoke,m,x),*z=A(at,N,x);
  return E(IMP(AND(U(valid,m),IN(x,D)),
    AND(IN(y,D),AND(IN(z,D),AND(EQ(A(at,N,y),x),EQ(A(spoke,m,z),x))))));
}
static Symbol map_minimal_spoke_node(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s),
    minimal=require_map_minimal_counterexample(s),at=require_graph_apply(s),node=require_map_node(s),spoke=require_map_spoke(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*N=U(node,m),*y=A(spoke,m,x),*z=A(at,N,x);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),IN(x,U(darts,m))));
  return E(IMP(guard,AND(EQ(y,A(at,N,z)),EQ(A(spoke,m,y),z))));
}
static Symbol map_spoke_ring_shape(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s),
    orbit=require_map_face_orbit(s),ring=require_map_spoke_ring(s),spoke=require_map_spoke(s),len=require_list_length(s),
    norm=require_to_list(s),image=require_function_image(s),card=require_nat_cardinality(s),list=require_is_list(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*w=A(ring,m,x),*n=U(len,w),*center=A(orbit,m,x);
  Symbol setImage=definition_symbol(s,"set.Image");
  const DefinitionExpr *range=EQ(U(image,U(norm,w)),A(setImage,center,A(spoke,L(m),B)));
  return E(IMP(AND(U(valid,m),IN(x,U(darts,m))),AND(U(list,w),AND(IN(ZERO,n),AND(EQ(n,U(card,center)),range)))));
}
static Symbol map_spoke_ring_range(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s),at=require_graph_apply(s),
    node=require_map_node(s),orbit=require_map_face_orbit(s),ring=require_map_spoke_ring(s),
    norm=require_to_list(s),image=require_function_image(s);
  const DefinitionExpr *m=V0,*x=V1,*y=R(Y),*D=U(darts,m),*r=A(ring,m,x),*center=A(orbit,m,x);
  const DefinitionExpr *guard=AND(U(valid,m),AND(IN(x,D),IN(y,D)));
  return E(IMP(guard,EQ(IN(y,U(image,U(norm,r))),IN(A(at,U(node,m),y),center))));
}
static Symbol map_spoke_ring_next(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s),
    minimal=require_map_minimal_counterexample(s),at=require_graph_apply(s),face=require_map_face(s),spoke=require_map_spoke(s),
    ring=require_map_spoke_ring(s),norm=require_to_list(s),len=require_list_length(s),next=require_natural_successor(s);
  const DefinitionExpr *m=V0,*x=V1,*i=R(Y),*r=A(ring,m,x),*w=U(norm,r),*n=U(len,r),*step=U(next,i);
  const DefinitionExpr *j=ITE(EQ(step,n),ZERO,step),*a=A(at,w,i),*b=A(at,w,j);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),AND(IN(x,U(darts,m)),IN(i,n))));
  return E(IMP(guard,EQ(b,A(at,U(face,m),A(spoke,m,a)))));
}
static Symbol map_spoke_ring_simple(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s),
    minimal=require_map_minimal_counterexample(s),ring=require_map_spoke_ring(s),simple=require_map_simple_rlink_ring(s);
  const DefinitionExpr *m=R(X),*x=R(Y);
  return E(IMP(AND(U(valid,m),AND(U(minimal,m),IN(x,U(darts,m)))),A(simple,m,A(ring,m,x))));
}
static Symbol map_spoke_ring_band(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s),ring=require_map_spoke_ring(s),
    band=require_map_face_band(s),adjacent=require_map_face_adjacent(s);
  const DefinitionExpr *m=V0,*x=V1,*y=R(Y),*D=U(darts,m),*r=A(ring,m,x);
  const DefinitionExpr *guard=AND(U(valid,m),AND(IN(x,D),IN(y,D)));
  return E(IMP(guard,EQ(IN(y,A(band,m,r)),A(adjacent,m,PAIR(x,y)))));
}
static Symbol map_spoke_disk_interior(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s),
    minimal=require_map_minimal_counterexample(s),ring=require_map_spoke_ring(s),disk=require_map_disk_face_interior(s),
    orbit=require_map_face_orbit(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*r=A(ring,m,x);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),IN(x,U(darts,m))));
  return E(IMP(guard,EQ(A(disk,m,r),A(orbit,m,x))));
}
static Symbol map_spoke_ring_chordless(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s),
    minimal=require_map_minimal_counterexample(s),ring=require_map_spoke_ring(s),chordless=require_map_chordless_rlink_ring(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*guard=AND(U(valid,m),AND(U(minimal,m),IN(x,U(darts,m))));
  return E(IMP(guard,A(chordless,m,A(ring,m,x))));
}
static Symbol map_spoke_face_arity(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s),
    minimal=require_map_minimal_counterexample(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),
    four=four_color_replacement_ordinal(s,4);
  const DefinitionExpr *m=R(X),*x=R(Y),*guard=AND(U(valid,m),AND(U(minimal,m),IN(x,U(darts,m))));
  return E(IMP(guard,IN(R(four),U(card,A(orbit,m,x)))));
}
static Symbol map_spoke_neighbor_law(DefinitionState *s,bool edges){
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s),
    minimal=require_map_minimal_counterexample(s),adjacent=require_map_face_adjacent(s);
  const DefinitionExpr *m=V0,*x=V1,*y=R(Y),*D=U(darts,m),*a=A(adjacent,m,PAIR(x,y));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),AND(IN(x,D),IN(y,D))));
  if(edges){
    Symbol edge=require_map_edge(s),at=require_graph_apply(s),ring=require_map_spoke_ring(s),
      normal=require_to_list(s),range=require_function_image(s);
    const DefinitionExpr *ey=A(at,U(edge,m),y),*rim=U(range,U(normal,A(ring,m,x)));
    const DefinitionExpr *input=AND(guard,AND(a,A(adjacent,m,PAIR(x,ey))));
    return E(IMP(input,OR(IN(y,rim),IN(ey,rim))));
  }
  Symbol family=require_map_common_neighbor_classes(s),card=require_nat_cardinality(s),two=four_color_replacement_ordinal(s,2);
  return E(IMP(AND(guard,a),EQ(U(card,A(family,m,PAIR(x,y))),R(two))));
}
static Symbol map_spoke_adjacent_common_count(DefinitionState *s){return map_spoke_neighbor_law(s,false);}
static Symbol map_spoke_adjacent_edge_rim(DefinitionState *s){return map_spoke_neighbor_law(s,true);}
static Symbol map_minimal_node_third_adjacent(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s),at=require_graph_apply(s),
    minimal=require_map_minimal_counterexample(s),adjacent=require_map_face_adjacent(s),node=require_map_node(s),edge=require_map_edge(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*next=A(at,U(node,m),x),*mate=A(at,U(edge,m),x);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),IN(x,U(darts,m))));
  return E(IMP(guard,AND(A(adjacent,m,PAIR(next,x)),A(adjacent,m,PAIR(next,mate)))));
}
static Symbol map_minimal_four_cycle_chord(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s),
    minimal=require_map_minimal_counterexample(s),adjacent=require_map_face_adjacent(s),face=require_map_face_orbit(s);
  const DefinitionExpr *m=R(X),*D=U(darts,m),*tail=P1(R(Y)),*last=P1(tail);
  const DefinitionExpr *a=P0(R(Y)),*b=P0(tail),*c=P0(last),*d=P1(last);
  const DefinitionExpr *fa=A(face,m,a),*fb=A(face,m,b),*fc=A(face,m,c),*fd=A(face,m,d);
  const DefinitionExpr *second=AND(NOT(EQ(fb,fc)),AND(NOT(EQ(fb,fd)),NOT(EQ(fc,fd))));
  const DefinitionExpr *apart=AND(NOT(EQ(fa,fb)),AND(NOT(EQ(fa,fc)),AND(NOT(EQ(fa,fd)),second)));
  const DefinitionExpr *sides=AND(A(adjacent,m,PAIR(a,b)),AND(A(adjacent,m,PAIR(b,c)),
    AND(A(adjacent,m,PAIR(c,d)),A(adjacent,m,PAIR(d,a)))));
  const DefinitionExpr *live=AND(IN(a,D),AND(IN(b,D),AND(IN(c,D),IN(d,D))));
  const DefinitionExpr *map=AND(U(valid,m),AND(U(minimal,m),live));
  return E(IMP(AND(map,AND(apart,sides)),OR(A(adjacent,m,PAIR(a,c)),A(adjacent,m,PAIR(b,d)))));
}
static Symbol map_spoke_ring_no_face_triangle(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s),
    minimal=require_map_minimal_counterexample(s),adjacent=require_map_face_adjacent(s),ring=require_map_spoke_ring(s),
    normal=require_to_list(s),range=require_function_image(s);
  const DefinitionExpr *m=V0,*x=V1,*a=P0(R(Y)),*b=P0(P1(R(Y))),*c=P1(P1(R(Y)));
  const DefinitionExpr *r=U(range,U(normal,A(ring,m,x))),*on=AND(IN(a,r),AND(IN(b,r),IN(c,r)));
  const DefinitionExpr *sides=AND(A(adjacent,m,PAIR(a,b)),AND(A(adjacent,m,PAIR(a,c)),A(adjacent,m,PAIR(b,c))));
  return E(IMP(AND(U(valid,m),AND(U(minimal,m),AND(IN(x,U(darts,m)),on))),NOT(sides)));
}
static Symbol map_spoke_common_count_max(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s),
    minimal=require_map_minimal_counterexample(s),family=require_map_common_neighbor_classes(s),
    card=require_nat_cardinality(s),face=require_map_face_orbit(s),two=four_color_replacement_ordinal(s,2);
  const DefinitionExpr *m=V0,*x=V1,*y=R(Y),*D=U(darts,m);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),AND(IN(x,D),IN(y,D))));
  const DefinitionExpr *different=NOT(EQ(A(face,m,x),A(face,m,y)));
  return E(IMP(AND(guard,different),SUBSET(U(card,A(family,m,PAIR(x,y))),R(two))));
}
static Symbol map_snip_strict_points_nontrivial(DefinitionState *s){
  Operations o=operations(s);
  Symbol in=require_map_disk_face_interior(s),out=require_map_disk_face_exterior(s),nontrivial=require_map_nontrivial_ring(s);
  const DefinitionExpr *m=V0,*r=V1,*x=P0(R(Y)),*y=P1(R(Y));
  return E(IMP(AND(IN(x,A(in,m,r)),IN(y,A(out,m,r))),A(nontrivial,PAIR(m,r),ZERO)));
}
static Symbol map_snip_nontrivial_sides(DefinitionState *s){
  Operations o=operations(s);
  Symbol nontrivial=require_map_nontrivial_ring(s),inner=require_map_disk_face_interior(s),outer=require_map_disk_face_exterior(s);
  return E(IMP(A(nontrivial,R(X),R(Y)),AND(NOT(EQ(A(inner,V0,V1),ZERO)),NOT(EQ(A(outer,V0,V1),ZERO)))));
}
/* Y=(A,(B,(C,D))) packs four sets of face classes. */
static Symbol map_independent_face_classes_colorable(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s),edge=require_map_edge(s),
    orbit=require_map_face_orbit(s),at=require_graph_apply(s),colorable=require_map_colorable(s);
  const DefinitionExpr *m=R(X),*sets=L(R(Y)),*a=P0(sets),*b=P0(P1(sets)),*c=P0(P1(P1(sets))),*d=P1(P1(P1(sets)));
  const DefinitionExpr *f=A(orbit,L(m),B),*e=A(orbit,L(m),A(at,L(U(edge,m)),B));
  const DefinitionExpr *cover=OR(IN(f,a),OR(IN(f,b),OR(IN(f,c),IN(f,d))));
  const DefinitionExpr *clash=OR(AND(IN(f,a),IN(e,a)),
    OR(AND(IN(f,b),IN(e,b)),OR(AND(IN(f,c),IN(e,c)),AND(IN(f,d),IN(e,d)))));
  return E(IMP(AND(U(valid,m),AI(IN(B,L(U(darts,m))),AND(cover,NOT(clash)))),U(colorable,m)));
}
static Symbol map_snip_remainder_face_value(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    cut=require_map_snip_remainder(s),edge=require_map_edge(s),face=require_map_face(s),inv=require_inverse(s),at=require_graph_apply(s),
    darts=require_map_darts(s),region=require_map_disk_edge_interior(s),select=require_select(s),normal=require_to_list(s),
    image=require_function_image(s),successor=require_ring_cyclic_successor(s);
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*J=A(select,U(darts,m),NOT(IN(B,L(A(region,m,r)))));
  const DefinitionExpr *z=A(at,U(inv,U(edge,m)),x),*rim=IN(z,U(image,U(normal,r)));
  const DefinitionExpr *f=A(at,U(face,A(cut,m,r)),x),*new=A(at,U(successor,r),z),*old=A(at,U(face,m),x);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(A(simple,m,r),IN(x,J))));
  return E(IMP(guard,AND(IN(z,J),AND(IMP(rim,EQ(f,new)),IMP(NOT(rim),EQ(f,old))))));
}
static Symbol map_snip_remainder_first_return(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    cut=require_map_snip_remainder(s),edge=require_map_edge(s),face=require_map_face(s),inv=require_inverse(s),at=require_graph_apply(s),
    darts=require_map_darts(s),region=require_map_disk_edge_interior(s),select=require_select(s),normal=require_to_list(s),
    image=require_function_image(s),orbit=require_map_face_orbit(s),path=require_finite_orbit_path(s);
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*J=A(select,U(darts,m),NOT(IN(B,L(A(region,m,r)))));
  const DefinitionExpr *z=A(at,U(inv,U(edge,m)),x),*rim=U(image,U(normal,r));
  const DefinitionExpr *old=A(at,U(face,m),x),*end=A(at,U(face,A(cut,m,r)),x);
  const DefinitionExpr *space=PAIR(A(orbit,m,x),U(face,m));
  const DefinitionExpr *segment=A(path,L(space),PAIR(L(old),PAIR(L(end),B)));
  const DefinitionExpr *touch=AI(AND(IN(B,L(U(image,U(normal,B)))),IN(B,L(L(J)))),EQ(B,L(L(end))));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(A(simple,m,r),AND(IN(x,J),IN(z,rim)))));
  return E(IMP(guard,EA(segment,touch)));
}
static Symbol map_snip_remainder_face_orbit(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    cut=require_map_snip_remainder(s),orbit=require_map_face_orbit(s),darts=require_map_darts(s),
    region=require_map_disk_edge_interior(s),select=require_select(s),meet=require_intersection(s);
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*J=A(select,U(darts,m),NOT(IN(B,L(A(region,m,r)))));
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(A(simple,m,r),IN(x,J))));
  return E(IMP(guard,EQ(A(orbit,A(cut,m,r),x),A(meet,A(orbit,m,x),J))));
}
static Symbol map_snip_remainder_plain(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),simple=require_map_simple_rlink_ring(s),
    cut=require_map_snip_remainder(s),plain=require_map_plain(s);
  const DefinitionExpr *m=V0,*r=V1;
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(planar,m),AND(A(simple,m,r),U(plain,m))));
  return E(IMP(guard,U(plain,A(cut,m,r))));
}
static Symbol map_snip_disk_precubic(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),
    simple=require_map_simple_rlink_ring(s),cut=require_map_snip_disk(s),precubic=require_map_precubic(s);
  const DefinitionExpr *m=V0,*r=V1,*base=AND(U(valid,m),AND(U(planar,m),A(simple,m,r)));
  return E(IMP(AND(base,U(precubic,m)),U(precubic,A(cut,m,r))));
}
static Symbol map_snip_disk_plain_off_seam(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),planar=require_map_planar(s),
    simple=require_map_simple_rlink_ring(s),cut=require_map_snip_disk(s),plain=require_map_plain(s),
    list=require_to_list(s),image=require_function_image(s),darts=require_map_darts(s),
    edge=require_map_edge(s),at=require_graph_apply(s);
  const DefinitionExpr *m=V0,*r=V1,*base=AND(U(valid,m),AND(U(planar,m),A(simple,m,r)));
  const DefinitionExpr *disk=A(cut,m,r),*e=U(edge,disk),*rim=U(image,U(list,r));
  const DefinitionExpr *x=B,*y=A(at,L(e),x),*live=AND(IN(x,L(U(darts,disk))),NOT(IN(x,L(rim))));
  return E(IMP(AND(base,U(plain,m)),AI(live,AND(EQ(A(at,L(e),y),x),NOT(EQ(y,x))))));
}
static Symbol map_connected_from_singleton(DefinitionState *s){
  Operations o=operations(s);Symbol comp=require_map_components(s),darts=require_map_darts(s),
    connected=require_map_connected(s),singleton=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *m=V0;
  return E(IMP(EQ(U(comp,m),U(singleton,U(darts,m))),U(connected,m)));
}
static Symbol relabel_map_colorable(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),relabel=require_map_relabel(s),
    inj=require_injective_function(s),domain=require_function_domain(s),colorable=require_map_colorable(s);
  const DefinitionExpr *m=V0,*h=V1,*r=A(relabel,m,h);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(inj,h),EQ(U(domain,h),P0(m))));
  return E(IMP(guard,EQ(U(colorable,m),U(colorable,r))));
}
static Symbol relabel_map_euler(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),relabel=require_map_relabel(s),
    inj=require_injective_function(s),domain=require_function_domain(s),planar=require_map_planar(s),
    darts=require_map_darts(s),card=require_nat_cardinality(s);
  const DefinitionExpr *m=V0,*h=V1,*r=A(relabel,m,h);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(inj,h),EQ(U(domain,h),P0(m))));
  return E(IMP(guard,AND(EQ(U(card,U(darts,r)),U(card,U(darts,m))),EQ(U(planar,r),U(planar,m)))));
}
static Symbol map_relabel_predicate(DefinitionState *s,Symbol predicate){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),relabel=require_map_relabel(s),
    inj=require_injective_function(s),domain=require_function_domain(s);
  const DefinitionExpr *m=V0,*h=V1,*r=A(relabel,m,h);
  const DefinitionExpr *guard=AND(U(valid,m),AND(U(inj,h),EQ(U(domain,h),P0(m))));
  return E(IMP(guard,EQ(U(predicate,r),U(predicate,m))));
}
static Symbol relabel_map_plain(DefinitionState *s){return map_relabel_predicate(s,require_map_plain(s));}
static Symbol relabel_map_bridgeless(DefinitionState *s){return map_relabel_predicate(s,require_map_bridgeless(s));}
static Symbol relabel_map_precubic(DefinitionState *s){return map_relabel_predicate(s,require_map_precubic(s));}
static Symbol relabel_map_eligible(DefinitionState *s){return map_relabel_predicate(s,require_map_eligible(s));}
static Symbol relabel_map_minimal(DefinitionState *s){return map_relabel_predicate(s,require_map_minimal_counterexample(s));}
static Symbol relabel_map_normal(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),relabel=require_map_relabel(s),
    inj=require_injective_function(s),domain=require_function_domain(s),darts=require_map_darts(s),
    normal=require_to_finite_map(s),eligible=require_map_eligible(s),colorable=require_map_colorable(s),
    minimal=require_map_minimal_counterexample(s);
  const DefinitionExpr *m=V0,*h=V1,*n=U(normal,m),*r=A(relabel,n,h);
  const DefinitionExpr *guard=AND(U(inj,h),EQ(U(domain,h),U(darts,m)));
  const DefinitionExpr *e=EQ(U(eligible,r),U(eligible,n)),*c=EQ(U(colorable,r),U(colorable,n)),
    *bad=EQ(U(minimal,r),U(minimal,n));
  return E(IMP(guard,AND(U(valid,r),AND(e,AND(c,bad)))));
}
static Symbol native_mirror_challenge(DefinitionState *s,unsigned kind){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
    mirror=require_map_mirror(s),inv=require_inverse(s),at=require_graph_apply(s),
    conjugate=require_graph_conjugate(s),darts=require_map_darts(s),edge=require_map_edge(s),
    node=require_map_node(s),face=require_map_face(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*d=V0,*e=P0(V1),*n=P0(P1(V1)),*f=P1(P1(V1));
  const DefinitionExpr *guard=AND(U(valid,m),U(plain,m)),*r=U(mirror,m),*newNode=A(conjugate,e,U(inv,n));
  if(kind==0){
    const DefinitionExpr *nodeValue=EQ(A(at,U(inv,n),x),A(at,f,A(at,e,x))),
      *faceValue=EQ(A(at,U(inv,f),x),A(at,e,A(at,n,x)));
    return E(IMP(AND(U(valid,m),IN(x,d)),AND(nodeValue,faceValue)));
  }
  if(kind==1)return E(IMP(AND(guard,IN(x,d)),EQ(A(at,newNode,x),A(at,e,A(at,f,x)))));
  if(kind==2){
    const DefinitionExpr *dEq=EQ(U(darts,r),d),*eEq=EQ(U(edge,r),e),
      *nEq=EQ(U(node,r),newNode),*fEq=EQ(U(face,r),U(inv,f));
    return E(IMP(guard,AND(U(valid,r),AND(U(plain,r),AND(dEq,AND(eEq,AND(nEq,fEq)))))));
  }
  return E(IMP(guard,EQ(U(mirror,r),PAIR(d,PAIR(e,PAIR(n,f))))));
}
static Symbol map_inverse_values(DefinitionState *s){return native_mirror_challenge(s,0);}
static Symbol mirror_node_value(DefinitionState *s){return native_mirror_challenge(s,1);}
static Symbol mirror_valid(DefinitionState *s){return native_mirror_challenge(s,2);}
static Symbol mirror_involution(DefinitionState *s){return native_mirror_challenge(s,3);}
static Symbol native_mirror_color(DefinitionState *s,bool existential){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
    mirror=require_map_mirror(s),coloring=require_map_coloring(s),colorable=require_map_colorable(s);
  const DefinitionExpr *m=R(X),*r=U(mirror,m),*guard=AND(U(valid,m),U(plain,m));
  if(existential)return E(IMP(guard,EQ(U(colorable,r),U(colorable,m))));
  return E(IMP(guard,EQ(A(coloring,r,R(Y)),A(coloring,m,R(Y)))));
}
static Symbol mirror_coloring(DefinitionState *s){return native_mirror_color(s,false);}
static Symbol mirror_colorable(DefinitionState *s){return native_mirror_color(s,true);}
static Symbol native_mirror_sets(DefinitionState *s,unsigned kind){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
    mirror=require_map_mirror(s),closed=require_map_closed(s),component=require_map_component(s),
    components=require_map_components(s);
  const DefinitionExpr *m=R(X),*r=U(mirror,m),*guard=AND(U(valid,m),U(plain,m)),*y=R(Y);
  if(kind==0)return E(IMP(AND(guard,SUBSET(y,V0)),EQ(A(closed,r,y),A(closed,m,y))));
  if(kind==1)return E(IMP(AND(guard,IN(y,V0)),EQ(A(component,r,y),A(component,m,y))));
  return E(IMP(guard,EQ(U(components,r),U(components,m))));
}
static Symbol mirror_closed(DefinitionState *s){return native_mirror_sets(s,0);}
static Symbol mirror_component(DefinitionState *s){return native_mirror_sets(s,1);}
static Symbol mirror_components(DefinitionState *s){return native_mirror_sets(s,2);}
static Symbol native_mirror_predicate(DefinitionState *s,Symbol predicate) {
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
    mirror=require_map_mirror(s);
  const DefinitionExpr *m=R(X),*r=U(mirror,m),*guard=AND(U(valid,m),U(plain,m));
  return E(IMP(guard,EQ(U(predicate,r),U(predicate,m))));
}
static Symbol mirror_planar(DefinitionState *s){return native_mirror_predicate(s,require_map_planar(s));}
static Symbol mirror_connected(DefinitionState *s){return native_mirror_predicate(s,require_map_connected(s));}
static Symbol mirror_bridgeless(DefinitionState *s){return native_mirror_predicate(s,require_map_bridgeless(s));}
static Symbol mirror_precubic(DefinitionState *s){return native_mirror_predicate(s,require_map_precubic(s));}
static Symbol mirror_eligible(DefinitionState *s){return native_mirror_predicate(s,require_map_eligible(s));}
static Symbol mirror_minimal(DefinitionState *s){return native_mirror_predicate(s,require_map_minimal_counterexample(s));}
static Symbol mirror_node_cardinality(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
    mirror=require_map_mirror(s),orbit=require_map_node_orbit(s),at=require_graph_apply(s),
    count=require_nat_cardinality(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*ex=A(at,P0(V1),x);
  return E(IMP(AND(AND(U(valid,m),U(plain,m)),IN(x,V0)),
    EQ(U(count,A(orbit,U(mirror,m),ex)),U(count,A(orbit,m,x)))));
}
static Symbol map_node_face_edge(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
    node=require_map_node(s),face=require_map_face(s),edge=require_map_edge(s),
    darts=require_map_darts(s),at=require_graph_apply(s);
  const DefinitionExpr *m=R(X),*x=R(Y);
  return E(IMP(AND(AND(U(valid,m),U(plain,m)),IN(x,U(darts,m))),
    EQ(A(at,U(node,m),A(at,U(face,m),x)),A(at,U(edge,m),x))));
}
static Symbol map_node_face_inverse_edge(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),node=require_map_node(s),
    face=require_map_face(s),edge=require_map_edge(s),darts=require_map_darts(s),
    inverse=require_inverse(s),at=require_graph_apply(s);
  const DefinitionExpr *m=R(X),*x=R(Y);
  return E(IMP(AND(U(valid,m),IN(x,U(darts,m))),
    EQ(A(at,U(node,m),A(at,U(face,m),x)),A(at,U(inverse,U(edge,m)),x))));
}
static Symbol mirror_face_back(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
    mirror=require_map_mirror(s),face=require_map_face(s),darts=require_map_darts(s),at=require_graph_apply(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*d=U(darts,m),*f=U(face,m),*inverse=U(face,U(mirror,m)),
    *back=A(at,inverse,x);
  const DefinitionExpr *g=AND(AND(U(valid,m),U(plain,m)),IN(x,d));
  return E(IMP(g,AND(IN(back,d),AND(EQ(A(at,f,back),x),EQ(A(at,inverse,A(at,f,x)),x)))));
}
static Symbol ring_reverse_involution(DefinitionState *s){
  Operations o=operations(s);Symbol rev=require_color_reverse_index(s),nat=require_natural(s);
  const DefinitionExpr *n=R(X),*i=R(Y),*j=A(rev,n,i);
  return E(IMP(AND(U(nat,n),IN(i,n)),EQ(A(rev,n,j),i)));
}
static Symbol ring_reverse_cyclic(DefinitionState *s){
  Operations o=operations(s);Symbol rev=require_color_reverse_index(s),len=require_list_length(s),
    next=require_natural_successor(s);
  const DefinitionExpr *n=U(len,R(X)),*i=R(Y),*s_i=U(next,i),*j=ITE(EQ(s_i,n),ZERO,s_i),
    *r=A(rev,n,j),*s_r=U(next,r);
  return E(IMP(IN(i,n),EQ(ITE(EQ(s_r,n),ZERO,s_r),A(rev,n,i))));
}
static Symbol ring_reverse_adjacent(DefinitionState *s){
  Operations o=operations(s);Symbol reverse=require_color_reverse_index(s),nat=require_natural(s),succ=require_successor(s);
  const DefinitionExpr *n=R(X),*i=R(Y),*j=U(succ,i);
  const DefinitionExpr *guard=AND(U(nat,n),AND(IN(i,n),IN(j,n)));
  return E(IMP(guard,EQ(A(reverse,n,i),U(succ,A(reverse,n,j)))));
}
static Symbol map_rlink_mirror_path(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),darts=require_map_darts(s),
    norm=require_to_list(s),range=require_function_image(s),path=require_list_path(s),link=require_map_rlink(s),mirror=require_map_mirror_ring(s);
  const DefinitionExpr *m=V0,*w=V1,*q=A(mirror,m,w),*body=A(link,L(m),B),*d=U(darts,m);
  const DefinitionExpr *before=AND(SUBSET(U(range,U(norm,w)),d),A(path,w,body));
  const DefinitionExpr *after=AND(SUBSET(U(range,U(norm,q)),d),A(path,q,body));
  return E(IMP(AND(U(valid,m),AND(U(plain,m),before)),after));
}
static Symbol ring_mirror_snoc(DefinitionState *s){
  Operations o=operations(s);Symbol mirror=require_map_mirror_ring(s),snoc=require_list_snoc(s),cons=require_list_cons(s),
    at=require_graph_apply(s),edge=require_map_edge(s);
  const DefinitionExpr *m=V0,*w=V1,*z=R(Y),*ez=A(at,U(edge,m),z);
  return E(EQ(A(mirror,m,A(snoc,w,z)),A(cons,ez,A(mirror,m,w))));
}
static Symbol ring_cyclic_inverse(DefinitionState *s){
  Operations o=operations(s);Symbol reverse=require_color_reverse_index(s),length=require_list_length(s),
    next=require_natural_successor(s);
  const DefinitionExpr *n=U(length,R(X)),*i=R(Y),*si=U(next,i),*r=A(reverse,n,i),
    *sr=U(next,r),*k=A(reverse,n,ITE(EQ(sr,n),ZERO,sr)),*sk=U(next,k),*j=ITE(EQ(si,n),ZERO,si),
    *rj=A(reverse,n,j),*srj=U(next,rj),*kj=A(reverse,n,ITE(EQ(srj,n),ZERO,srj));
  return E(IMP(IN(i,n),AND(IN(k,n),AND(EQ(ITE(EQ(sk,n),ZERO,sk),i),EQ(kj,i)))));
}
static Symbol ring_rotation(DefinitionState *s,unsigned kind){
  Operations o=operations(s);Symbol rotate=require_list_rotate_once(s),length=require_list_length(s),
    norm=require_to_list(s),list=require_is_list(s),at=require_graph_apply(s),next=require_natural_successor(s),
    image=require_function_image(s);
  const DefinitionExpr *r=R(X),*rot=U(rotate,r),*n=U(length,r);
  if(kind==0)return E(AND(U(list,rot),EQ(U(length,rot),n)));
  if(kind==1){
    const DefinitionExpr *i=R(Y),*j=U(next,i),*cyclic=ITE(EQ(j,n),ZERO,j);
    return E(IMP(IN(i,n),EQ(A(at,rot,i),A(at,U(norm,r),cyclic))));
  }
  return E(EQ(U(image,U(norm,rot)),U(image,U(norm,r))));
}
static Symbol ring_rotate_shape(DefinitionState *s){return ring_rotation(s,0);}
static Symbol ring_rotate_at(DefinitionState *s){return ring_rotation(s,1);}
static Symbol ring_rotate_range(DefinitionState *s){return ring_rotation(s,2);}
static Symbol ring_rotate_cons(DefinitionState *s){
  Operations o=operations(s);Symbol rotate=require_list_rotate_once(s),cons=require_list_cons(s),snoc=require_list_snoc(s);
  return E(EQ(U(rotate,A(cons,R(X),R(Y))),A(snoc,R(Y),R(X))));
}
static Symbol ring_rotate_concat(DefinitionState *s){
  Operations o=operations(s);Symbol go=require_list_rotate_by(s),cat=require_list_concat(s),
    len=require_list_length(s),list=require_is_list(s);
  return E(IMP(U(list,R(X)),EQ(A(go,A(cat,R(X),R(Y)),U(len,R(X))),A(cat,R(Y),R(X)))));
}
static Symbol ring_rotate_period(DefinitionState *s){
  Operations o=operations(s);Symbol go=require_list_rotate_by(s),len=require_list_length(s),list=require_is_list(s);
  return E(IMP(U(list,R(X)),EQ(A(go,R(X),U(len,R(X))),R(X))));
}
static Symbol ring_rotate_back_shape(DefinitionState *s){
  Operations o=operations(s);Symbol back=require_ring_rotate_back(s),list=require_is_list(s),len=require_list_length(s);
  const DefinitionExpr *x=R(X),*r=U(back,x);
  return E(AND(U(list,r),EQ(U(len,r),U(len,x))));
}
static Symbol ring_rotate_back_at(DefinitionState *s){
  Operations o=operations(s);Symbol back=require_ring_rotate_back(s),normal=require_to_list(s),
    len=require_list_length(s),reverse=require_color_reverse_index(s),succ=require_natural_successor(s),at=require_graph_apply(s);
  const DefinitionExpr *w=R(X),*i=R(Y),*n=U(len,w),*r=A(reverse,n,i),*j=U(succ,r);
  const DefinitionExpr *before=A(reverse,n,ITE(EQ(j,n),ZERO,j));
  return E(IMP(IN(i,n),EQ(A(at,U(back,w),i),A(at,U(normal,w),before))));
}
static Symbol ring_rotate_back_inverses(DefinitionState *s){
  Operations o=operations(s);Symbol back=require_ring_rotate_back(s),left=require_list_rotate_once(s),list=require_is_list(s);
  const DefinitionExpr *w=R(X);
  return E(IMP(U(list,w),AND(EQ(U(left,U(back,w)),w),EQ(U(back,U(left,w)),w))));
}
static Symbol natural_cyclic_indices(DefinitionState *s){
  Operations o=operations(s);Symbol nat=require_natural(s),reverse=require_color_reverse_index(s),
    succ=require_natural_successor(s);
  const DefinitionExpr *n=R(X),*i=R(Y),*si=U(succ,i),*j=ITE(EQ(si,n),ZERO,si);
  const DefinitionExpr *r=A(reverse,n,i),*sr=U(succ,r),*k=A(reverse,n,ITE(EQ(sr,n),ZERO,sr));
  const DefinitionExpr *sk=U(succ,k),*rj=A(reverse,n,j),*srj=U(succ,rj),*kj=A(reverse,n,ITE(EQ(srj,n),ZERO,srj));
  const DefinitionExpr *all=AND(IN(j,n),AND(IN(k,n),AND(EQ(ITE(EQ(sk,n),ZERO,sk),i),EQ(kj,i))));
  return E(IMP(AND(U(nat,n),IN(i,n)),all));
}
static Symbol cyclic_index_graph_value(DefinitionState *s){
  Operations o=operations(s);Symbol graph=require_cyclic_index_graph(s),at=require_graph_apply(s),succ=require_natural_successor(s);
  const DefinitionExpr *j=U(succ,R(Y));
  return E(IMP(IN(R(Y),R(X)),EQ(A(at,U(graph,R(X)),R(Y)),ITE(EQ(j,R(X)),ZERO,j))));
}
static Symbol cyclic_index_graph_permutation(DefinitionState *s){
  Operations o=operations(s);Symbol nat=require_natural(s),graph=require_cyclic_index_graph(s),perm=require_permutation_on(s);
  return E(IMP(U(nat,R(X)),A(perm,R(X),U(graph,R(X)))));
}
static Symbol color_incoming_trace_space(DefinitionState *s){
  Operations o=operations(s);Symbol incoming=require_color_incoming_trace(s),trace=require_color_trace(s),
    word=require_is_color_word(s),len=require_list_length(s),space=require_trace_space(s);
  const DefinitionExpr *w=R(X),*sized=U(space,U(len,w));
  return E(IMP(AND(U(word,w),IN(U(trace,w),sized)),IN(U(incoming,w),sized)));
}
static Symbol ring_rotate_by_head_value(DefinitionState *s){
 Operations o=operations(s);Symbol go=require_list_rotate_by(s),at=require_graph_apply(s),
   list=require_to_list(s),len=require_list_length(s);
 const DefinitionExpr *r=R(X),*i=R(Y);
 return E(IMP(IN(i,U(len,r)),EQ(A(at,U(list,A(go,r,i)),ZERO),A(at,U(list,r),i))));
}
static Symbol ring_rotate_by_properties(DefinitionState *s){
 Operations o=operations(s);Symbol go=require_list_rotate_by(s),list=require_to_list(s),len=require_list_length(s),
   image=require_function_image(s),valid=require_is_list(s),nat=require_natural(s),
   perimeter=require_map_node_perimeter(s),quasi=require_map_quasicubic(s);
 const DefinitionExpr *m=V0,*r=V1,*i=R(Y),*out=A(go,r,i);
 const DefinitionExpr *range=EQ(U(image,U(list,out)),U(image,U(list,r))),*count=EQ(U(len,out),U(len,r));
 const DefinitionExpr *per=EQ(A(perimeter,m,out),A(perimeter,m,r)),*cub=EQ(A(quasi,m,out),A(quasi,m,r));
 return E(IMP(U(nat,i),AND(range,AND(count,AND(per,AND(cub,IMP(U(valid,r),U(valid,out))))))));
}
static Symbol ring_rotate_by_rlink(DefinitionState *s){
  Operations o=operations(s);Symbol go=require_list_rotate_by(s),list=require_to_list(s),len=require_list_length(s),
    image=require_function_image(s),valid=require_is_list(s),nat=require_natural(s),simple=require_map_simple_rlink_ring(s);
  const DefinitionExpr *m=V0,*r=V1,*i=R(Y),*out=A(go,r,i);
  const DefinitionExpr *range=EQ(U(image,U(list,out)),U(image,U(list,r))),*count=EQ(U(len,out),U(len,r));
  const DefinitionExpr *same=EQ(A(simple,m,out),A(simple,m,r)),*typed=IMP(U(valid,r),U(valid,out));
  return E(IMP(U(nat,i),AND(range,AND(count,AND(same,typed)))));
}
static Symbol map_rlink_ring_reroot_at(DefinitionState *s){
  Operations o=operations(s);Symbol list=require_to_list(s),len=require_list_length(s),image=require_function_image(s),
    valid=require_is_list(s),simple=require_map_simple_rlink_ring(s),cons=require_list_cons(s);
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*old=U(image,U(list,r)),*w=A(cons,L(x),B);
  const DefinitionExpr *guard=AND(U(valid,r),AND(A(simple,m,r),IN(x,old)));
  const DefinitionExpr *same=AND(EQ(U(image,U(list,w)),L(old)),EQ(U(len,w),L(U(len,r))));
  return E(IMP(guard,EX(AND(U(valid,B),AND(A(simple,L(m),w),same)))));
}
static Symbol ring_reroot_at(DefinitionState *s){
 Operations o=operations(s);Symbol go=require_list_rotate_by(s),list=require_to_list(s),len=require_list_length(s),
   image=require_function_image(s),valid=require_is_list(s),perimeter=require_map_node_perimeter(s),
   quasi=require_map_quasicubic(s),node=require_map_node(s),at=require_graph_apply(s),cons=require_list_cons(s);
 const DefinitionExpr *m=V0,*r=V1,*z=R(Y),*nz=A(at,U(node,m),z),*rSet=U(image,U(list,r));
 const DefinitionExpr *data=AND(U(valid,r),AND(A(perimeter,m,r),A(quasi,m,r)));
 const DefinitionExpr *guard=AND(data,AND(IN(z,rSet),NOT(EQ(nz,z))));
 const DefinitionExpr *i=P0(B),*tail=P1(B),*out=A(go,L(r),i);
 const DefinitionExpr *shape=EQ(out,A(cons,L(z),A(cons,L(nz),tail)));
 const DefinitionExpr *criteria=AND(A(perimeter,L(m),out),AND(A(quasi,L(m),out),EQ(U(image,U(list,out)),L(rSet))));
 return E(IMP(guard,EA(IN(i,L(U(len,r))),AND(U(valid,tail),AND(shape,criteria)))));
}
static Symbol map_node_perimeter_orbit(DefinitionState *s){
 Operations o=operations(s);Symbol perimeter=require_map_node_perimeter(s),list=require_to_list(s),
   len=require_list_length(s),image=require_function_image(s),orbit=require_map_node_orbit(s),at=require_graph_apply(s);
 const DefinitionExpr *m=R(X),*r=R(Y),*word=U(list,r),*head=A(at,word,ZERO);
 return E(IMP(AND(A(perimeter,m,r),IN(ZERO,U(len,r))),EQ(U(image,word),A(orbit,m,head))));
}
/* X=(map,(carrier,(root,original tail))), Y=((extension tail,end),next). */
static Symbol map_clink_extend(DefinitionState *s){
  Operations o=operations(s);Symbol extension=require_map_clink_extension(s),clink=require_map_clink(s),
    cons=require_list_cons(s),range=require_function_image(s),norm=require_to_list(s);
  const DefinitionExpr *map=V0,*seed=V1,*current=P0(R(Y)),*next=P1(R(Y));
  const DefinitionExpr *original=A(cons,P0(P1(seed)),P1(P1(seed)));
  const DefinitionExpr *move=AND(IN(next,P0(seed)),AND(NOT(IN(next,U(range,U(norm,original)))),A(clink,map,PAIR(P1(current),next))));
  return E(IMP(AND(A(extension,map,PAIR(seed,current)),move),EA(A(extension,L(map),PAIR(L(seed),PAIR(B,L(next)))),ONE)));
}
static Symbol map_clink_extension_singleton(DefinitionState *s){
  Operations o=operations(s);Symbol extension=require_map_clink_extension(s);
  const DefinitionExpr *m=V0,*area=V1,*x=R(Y),*seed=PAIR(area,PAIR(x,ZERO));
  return E(IMP(IN(x,area),A(extension,m,PAIR(seed,PAIR(ZERO,x)))));
}
static Symbol map_face_pair_seed_exists(DefinitionState *s){
  Operations o=operations(s);Symbol invol=require_map_face_involution_on(s),pairFound=require_map_face_pair_in_list(s),
    path=require_map_edge_path_inside(s),seed=require_map_face_pair_seed(s),typed=require_is_list(s);
  const DefinitionExpr *map=R(X),*area=P0(R(Y)),*word=P1(R(Y));
  const DefinitionExpr *guard=AND(A(invol,map,area),AND(U(typed,word),AND(A(path,map,PAIR(area,word)),A(pairFound,map,word))));
  return E(IMP(guard,EA(A(seed,L(map),PAIR(L(area),B)),ONE)));
}
/* X=(map,subset), Y=(pairless nonempty path,terminal dart). */
static Symbol map_face_pair_segment_exists(DefinitionState *s){
  Operations o=operations(s);Symbol invol=require_map_face_involution_on(s),pairFound=require_map_face_pair_in_list(s),
    path=require_map_edge_path_inside(s),segment=require_map_face_pair_segment(s),typed=require_is_list(s),
    closed=require_closed_under(s),darts=require_map_darts(s),edge=require_map_edge(s),face=require_map_face(s),valid=require_is_finite_map(s),
    norm=require_to_list(s),at=require_graph_apply(s),image=require_function_image(s);
  const DefinitionExpr *m=V0,*S=V1,*t=P0(R(Y)),*v=P1(R(Y)),*head=A(at,U(norm,t),ZERO);
  const DefinitionExpr *mapGuard=AND(U(valid,m),AND(SUBSET(S,U(darts,m)),AND(A(closed,S,U(edge,m)),AND(A(closed,S,U(face,m)),A(invol,m,S)))));
  const DefinitionExpr *word=AND(U(typed,t),AND(A(path,m,PAIR(S,t)),AND(NOT(A(pairFound,m,t)),IN(v,U(image,U(norm,t))))));
  const DefinitionExpr *result=A(segment,L(m),PAIR(L(S),PAIR(L(t),PAIR(PAIR(L(head),L(v)),B))));
  return E(IMP(AND(mapGuard,word),EA(result,ONE)));
}
static Symbol map_perimeter_select(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),planar=require_map_planar(s),
    perimeter=require_map_node_perimeter(s),len=require_list_length(s),norm=require_to_list(s),
    face=require_map_face(s),at=require_graph_apply(s),image=require_function_image(s);
  const DefinitionExpr *map=R(X),*ring=R(Y),*range=U(image,U(norm,ring));
  const DefinitionExpr *guard=AND(AND(U(valid,map),AND(U(plain,map),U(planar,map))),
    AND(A(perimeter,map,ring),IN(ZERO,U(len,ring))));
  const DefinitionExpr *other=A(at,L(U(face,map)),B);
  return E(IMP(guard,EA(IN(B,L(range)),OR(EQ(other,B),NOT(IN(other,L(range)))))));
}
/* X=(map,ring), Y=source coloring, witness=(selected dart,(rotation index,tail)). */
static Symbol map_perimeter_selected_reduction(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),planar=require_map_planar(s),
    list=require_is_list(s),len=require_list_length(s),image=require_function_image(s),norm=require_to_list(s),
    perimeter=require_map_node_perimeter(s),quasi=require_map_quasicubic(s),coloring=require_map_coloring(s),
    rotate=require_list_rotate_by(s),cons=require_list_cons(s),walk=require_map_paired_walkup(s),reduced=require_map_paired_perimeter(s),
    at=require_graph_apply(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),darts=require_map_darts(s),
    count=require_nat_cardinality(s),succ=require_successor(s);
  const DefinitionExpr *m=V0,*r=V1,*color=R(Y),*S=U(image,U(norm,r));
  const DefinitionExpr *base=AND(U(valid,m),AND(U(plain,m),U(planar,m)));
  const DefinitionExpr *bound=AND(U(list,r),AND(A(perimeter,m,r),AND(A(quasi,m,r),A(coloring,m,color))));
  const DefinitionExpr *z=P0(B),*i=P0(P1(B)),*tail=P1(P1(B)),*M=L(m),*ring=L(r),*D=U(darts,M);
  const DefinitionExpr *fz=A(at,U(face,M),z),*ez=A(at,U(edge,M),z),*nz=A(at,U(node,M),z),*nez=A(at,U(node,M),ez);
  const DefinitionExpr *h=A(walk,M,z),*w=A(reduced,PAIR(M,z),tail),*old=U(count,D),*size=U(count,U(darts,h));
  const DefinitionExpr *choice=AND(IN(z,P0(M)),AND(IN(i,U(len,ring)),OR(EQ(fz,z),NOT(IN(fz,L(S))))));
  const DefinitionExpr *rot=A(rotate,ring,i),*reroot=AND(U(list,tail),AND(EQ(rot,A(cons,z,A(cons,nz,tail))),EQ(U(image,U(norm,rot)),L(S))));
  const DefinitionExpr *noFix=AND(NOT(EQ(nz,z)),NOT(EQ(nez,ez)));
  const DefinitionExpr *map=AND(U(valid,h),AND(U(plain,h),AND(U(planar,h),AND(EQ(U(succ,U(succ,size)),old),IN(size,old)))));
  const DefinitionExpr *out=AND(U(list,w),AND(A(perimeter,h,w),A(quasi,h,w)));
  const DefinitionExpr *proof=AND(reroot,AND(noFix,AND(map,AND(out,A(coloring,h,L(color))))));
  return E(IMP(AND(base,bound),OR(EQ(U(len,r),ZERO),EA(choice,proof))));
}
/* X=(map,perimeter), Y=incoming trace. The witness is (dart,(turn,(tail,color))). */
static Symbol map_perimeter_reduce_trace(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),planar=require_map_planar(s),
    list=require_is_list(s),len=require_list_length(s),image=require_function_image(s),norm=require_to_list(s),
    perimeter=require_map_node_perimeter(s),quasi=require_map_quasicubic(s),coloring=require_map_coloring(s),
    go=require_list_rotate_by(s),cons=require_list_cons(s),walk=require_map_paired_walkup(s),reduced=require_map_paired_perimeter(s),
    at=require_graph_apply(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),darts=require_map_darts(s),
    count=require_nat_cardinality(s),succ=require_successor(s),family=require_map_incoming_trace_family(s),
    word=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),trace=require_color_incoming_trace(s);
  const DefinitionExpr *m=V0,*r=V1,*t=R(Y),*M=L(m),*R0=L(r),*S=U(image,U(norm,R0));
  const DefinitionExpr *base=AND(U(valid,m),AND(U(plain,m),U(planar,m)));
  const DefinitionExpr *per=AND(U(list,r),AND(A(perimeter,m,r),AND(A(quasi,m,r),IN(t,A(family,m,r)))));
  const DefinitionExpr *z=P0(B),*i=P0(P1(B)),*tail=P0(P1(P1(B))),*k=P1(P1(P1(B)));
  const DefinitionExpr *fz=A(at,U(face,M),z),*ez=A(at,U(edge,M),z),*nz=A(at,U(node,M),z),*nez=A(at,U(node,M),ez);
  const DefinitionExpr *h=A(walk,M,z),*w=A(reduced,PAIR(M,z),tail),*orig=U(count,U(darts,M)),*size=U(count,U(darts,h));
  const DefinitionExpr *old=A(cons,z,A(cons,nz,tail)),*turned=A(go,R0,i),*oldRange=U(image,U(norm,old));
  const DefinitionExpr *choice=AND(IN(z,P0(M)),AND(IN(i,U(len,R0)),OR(EQ(fz,z),NOT(IN(fz,oldRange)))));
  const DefinitionExpr *reroot=AND(U(list,tail),AND(EQ(turned,old),EQ(U(image,U(norm,turned)),S)));
  const DefinitionExpr *nofix=AND(NOT(EQ(nz,z)),NOT(EQ(nez,ez)));
  const DefinitionExpr *maps=AND(U(valid,h),AND(U(plain,h),AND(U(planar,h),AND(EQ(U(succ,U(succ,size)),orig),IN(size,orig)))));
  const DefinitionExpr *out=AND(U(list,w),AND(A(perimeter,h,w),A(quasi,h,w)));
  const DefinitionExpr *oldPer=AND(A(perimeter,M,old),A(quasi,M,old));
  const DefinitionExpr *geometry=AND(choice,AND(reroot,AND(nofix,AND(maps,AND(out,oldPer)))));
  const DefinitionExpr *turnedTrace=A(go,L(t),i),*oldTrace=U(trace,A(word,old,k)),*newTrace=U(trace,A(word,w,k));
  const DefinitionExpr *colors=AND(A(coloring,M,k),AND(A(coloring,h,k),AND(EQ(turnedTrace,oldTrace),IN(newTrace,A(family,h,w)))));
  return E(IMP(AND(base,per),OR(EQ(U(len,r),ZERO),EA(geometry,colors))));
}
static Symbol map_node_perimeter_cycle(DefinitionState *s){
 Operations o=operations(s);Symbol per=require_map_node_perimeter(s),list=require_to_list(s),image=require_function_image(s),
   d=require_map_darts(s),n=require_map_node(s),at=require_graph_apply(s),cycle=require_list_cycle(s),
   inj=require_injective_function(s);
 const DefinitionExpr *m=R(X),*r=R(Y),*word=U(list,r);
 const DefinitionExpr *link=EQ(A(at,L(U(n,m)),P0(B)),P1(B));
 const DefinitionExpr *parts=AND(SUBSET(U(image,word),U(d,m)),AND(U(inj,word),A(cycle,r,link)));
 return E(EQ(A(per,m,r),parts));
}
static Symbol permutation_short_orbit(DefinitionState *s,bool triple){
 Operations o=operations(s);Symbol perm=require_permutation_on(s),finite=require_finite(s),
   orbit=require_finite_orbit(s),card=require_nat_cardinality(s),at=require_graph_apply(s),
   succ=require_successor(s),two=definition_symbol(s,"set.Two"),single=definition_symbol(s,"set.Singleton"),
   join=definition_symbol(s,"set.Union2");
 const DefinitionExpr *d=V0,*p=V1,*x=R(Y),*y=A(at,p,x),*z=A(at,p,y),*w=A(at,p,z);
 const DefinitionExpr *oX=A(orbit,PAIR(d,p),x),*a=U(single,x),*b=U(single,y),*c=U(single,z);
 const DefinitionExpr *typed=AND(U(finite,d),AND(A(perm,d,p),IN(x,d)));
 if(!triple)return E(IMP(AND(typed,EQ(U(card,oX),R(two))),
   AND(EQ(z,x),AND(NOT(EQ(y,x)),EQ(oX,A(join,a,b))))));
 const DefinitionExpr *guard=AND(typed,EQ(U(card,oX),U(succ,R(two))));
 const DefinitionExpr *different=AND(NOT(EQ(y,x)),AND(NOT(EQ(z,x)),NOT(EQ(z,y))));
 return E(IMP(guard,AND(EQ(w,x),AND(different,EQ(oX,A(join,A(join,a,b),c))))));
}
static Symbol permutation_orbit_two(DefinitionState *s){return permutation_short_orbit(s,false);}
static Symbol orbit_period_two_count(DefinitionState *s){
  Operations o=operations(s);Symbol orbit=require_finite_orbit(s),closed=require_closed_under(s),at=require_graph_apply(s),
    count=require_nat_cardinality(s),two=definition_symbol(s,"set.Two");
  const DefinitionExpr *x=R(Y),*y=A(at,V1,x),*next=A(at,V1,y);
  const DefinitionExpr *guard=AND(A(closed,V0,V1),AND(IN(x,V0),AND(EQ(next,x),NOT(EQ(y,x)))));
  return E(IMP(guard,EQ(U(count,A(orbit,PAIR(V0,V1),x)),R(two))));
}
static Symbol permutation_orbit_three(DefinitionState *s){return permutation_short_orbit(s,true);}
static Symbol map_bridgeless_node_nonfixed(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),bridge=require_map_bridgeless(s),
    darts=require_map_darts(s),node=require_map_node(s),at=require_graph_apply(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*n=U(node,m);
  return E(IMP(AND(U(valid,m),AND(U(bridge,m),IN(x,U(darts,m)))),NOT(EQ(A(at,n,x),x))));
}
static Symbol map_suppress_two_valid(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),node=require_map_node(s),
    at=require_graph_apply(s),planar=require_map_planar(s),drop=require_delete_dart_carrier(s),
    supp=require_map_suppress_two(s),on=require_map_suppress_two_on(s),succ=require_successor(s),
    card=require_nat_cardinality(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*z=A(at,U(node,m),x),*h=A(supp,m,x),*d=U(darts,m),*t=U(darts,h);
  const DefinitionExpr *dartsEq=EQ(t,A(drop,A(drop,d,x),z)),*count=EQ(U(succ,U(succ,U(card,t))),U(card,d));
  return E(IMP(A(on,m,x),AND(U(valid,h),AND(dartsEq,AND(count,IMP(U(planar,m),U(planar,h)))))));
}
static Symbol map_suppress_two_node(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),node=require_map_node(s),at=require_graph_apply(s),
    supp=require_map_suppress_two(s),on=require_map_suppress_two_on(s);
  const DefinitionExpr *m=V0,*x=V1,*y=R(Y),*h=A(supp,m,x);
  return E(IMP(AND(A(on,m,x),IN(y,U(darts,h))),EQ(A(at,U(node,h),y),A(at,U(node,m),y))));
}
static Symbol map_suppress_two_face(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),node=require_map_node(s),face=require_map_face(s),
    at=require_graph_apply(s),supp=require_map_suppress_two(s),on=require_map_suppress_two_on(s);
  const DefinitionExpr *m=V0,*x=V1,*y=R(Y),*h=A(supp,m,x),*z=A(at,U(node,m),x),*f=U(face,m);
  const DefinitionExpr *fy=A(at,f,y),*fx=A(at,f,x),*fz=A(at,f,z);
  const DefinitionExpr *expected=ITE(EQ(fy,x),fx,ITE(EQ(fy,z),fz,fy));
  return E(IMP(AND(A(on,m,x),IN(y,U(darts,h))),EQ(A(at,U(face,h),y),expected)));
}
static Symbol map_suppress_two_edge(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),node=require_map_node(s),edge=require_map_edge(s),
    at=require_graph_apply(s),supp=require_map_suppress_two(s),on=require_map_suppress_two_on(s);
  const DefinitionExpr *m=V0,*x=V1,*y=R(Y),*h=A(supp,m,x),*z=A(at,U(node,m),x),*e=U(edge,m);
  const DefinitionExpr *q=A(at,e,x),*r=A(at,e,z),*ey=A(at,e,y);
  const DefinitionExpr *expected=ITE(EQ(y,q),r,ITE(EQ(y,r),q,ey));
  return E(IMP(AND(A(on,m,x),IN(y,U(darts,h))),EQ(A(at,U(edge,h),y),expected)));
}
static Symbol map_suppress_two_orbits(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),node=require_map_node(s),face=require_map_face(s),
    orbit=require_finite_orbit(s),at=require_graph_apply(s),drop=require_delete_dart_carrier(s),
    supp=require_map_suppress_two(s),on=require_map_suppress_two_on(s);
  const DefinitionExpr *m=V0,*x=V1,*z=A(at,U(node,m),x),*y=R(Y),*h=A(supp,m,x),*t=U(darts,h);
  const DefinitionExpr *space=PAIR(U(darts,m),U(node,m)),*nextSpace=PAIR(t,U(node,h));
  const DefinitionExpr *n=EQ(A(orbit,nextSpace,y),A(orbit,space,y));
  space=PAIR(U(darts,m),U(face,m));nextSpace=PAIR(t,U(face,h));
  const DefinitionExpr *f=EQ(A(orbit,nextSpace,y),A(drop,A(drop,A(orbit,space,y),x),z));
  return E(IMP(AND(A(on,m,x),IN(y,t)),AND(n,f)));
}
static Symbol map_suppress_two_eligible(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),eligible=require_map_eligible(s),
    card=require_nat_cardinality(s),supp=require_map_suppress_two(s),on=require_map_suppress_two_on(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*h=A(supp,m,x),*size=U(card,U(darts,h));
  return E(IMP(AND(A(on,m,x),U(eligible,m)),AND(U(eligible,h),IN(size,U(card,U(darts,m))))));
}
static Symbol map_suppress_two_colorable(DefinitionState *s){
  Operations o=operations(s);Symbol coloring=require_map_coloring(s),colorable=require_map_colorable(s),
    supp=require_map_suppress_two(s),on=require_map_suppress_two_on(s);
  const DefinitionExpr *m=V0,*x=V1,*h=A(supp,m,x);
  return E(IMP(AND(A(on,m,x),A(coloring,h,R(Y))),U(colorable,m)));
}
static Symbol map_node_order_two_or_three(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),bridge=require_map_bridgeless(s),
    pre=require_map_precubic(s),darts=require_map_darts(s),node=require_map_node(s),orbit=require_finite_orbit(s),
    card=require_nat_cardinality(s),two=definition_symbol(s,"set.Two"),succ=require_successor(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*d=U(darts,m),*p=U(node,m),*size=U(card,A(orbit,PAIR(d,p),x));
  const DefinitionExpr *on=AND(U(valid,m),AND(U(bridge,m),AND(U(pre,m),IN(x,d))));
  return E(IMP(on,OR(EQ(size,R(two)),EQ(size,U(succ,R(two))))));
}
static Symbol map_minimal_cubic(DefinitionState *s){
  Operations o=operations(s);Symbol minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
    node=require_map_node(s),orbit=require_finite_orbit(s),at=require_graph_apply(s),
    card=require_nat_cardinality(s),two=definition_symbol(s,"set.Two"),succ=require_successor(s);
  const DefinitionExpr *m=R(X),*x=R(Y),*d=U(darts,m),*p=U(node,m),*size=U(card,A(orbit,PAIR(d,p),x));
  const DefinitionExpr *y=A(at,p,x),*z=A(at,p,y),*w=A(at,p,z);
  const DefinitionExpr *apart=AND(NOT(EQ(y,x)),AND(NOT(EQ(z,x)),NOT(EQ(z,y))));
  return E(IMP(AND(U(minimal,m),IN(x,d)),AND(EQ(size,U(succ,R(two))),AND(EQ(w,x),apart))));
}
static Symbol rotate_ring_property(DefinitionState *s,Symbol op){
  Operations o=operations(s);Symbol rotate=require_list_rotate_once(s);
  return E(EQ(A(op,R(X),U(rotate,R(Y))),A(op,R(X),R(Y))));
}
static Symbol ring_rotate_perimeter(DefinitionState *s){
  return rotate_ring_property(s,require_map_node_perimeter(s));
}
static Symbol ring_rotate_simple(DefinitionState *s){return rotate_ring_property(s,require_map_simple_ring(s));}
static Symbol ring_rotate_rlink(DefinitionState *s){return rotate_ring_property(s,require_map_simple_rlink_ring(s));}
static Symbol ring_rotate_quasicubic(DefinitionState *s){return rotate_ring_property(s,require_map_quasicubic(s));}
static Symbol ring_rotate_trace(DefinitionState *s){
  Operations o=operations(s);Symbol rotate=require_list_rotate_once(s),trace=require_color_trace(s),
    word=require_is_color_word(s);
  return E(IMP(U(word,R(X)),EQ(U(trace,U(rotate,R(X))),U(rotate,U(trace,R(X))))));
}
static Symbol color_reverse_trace(DefinitionState *s){
  Operations o=operations(s);Symbol reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),
    rotate=require_list_rotate_once(s),trace=require_color_trace(s),word=require_is_color_word(s);
  return E(IMP(U(word,R(X)),EQ(U(trace,U(reverse,R(X))),U(rotate,U(reverse,U(trace,R(X)))))));
}
static Symbol color_reverse_word(DefinitionState *s){
  Operations o=operations(s);Symbol reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),word=require_is_color_word(s);
  return E(IMP(U(word,R(X)),U(word,U(reverse,R(X)))));
}
static Symbol color_trace_shift_at(DefinitionState *s){
  Operations o=operations(s);Symbol xor=require_four_color_xor(s),at=require_graph_apply(s),
    trace=require_color_trace(s),word=require_is_color_word(s),len=require_list_length(s);
  const DefinitionExpr *a=V0,*b=V1,*i=R(Y),*n=U(len,a);
  const DefinitionExpr *typed=AND(U(word,a),U(word,b));
  const DefinitionExpr *equal=AND(EQ(U(len,b),n),EQ(U(trace,a),U(trace,b)));
  const DefinitionExpr *delta=A(xor,A(at,a,ZERO),A(at,b,ZERO));
  return E(IMP(AND(AND(typed,equal),IN(i,n)),EQ(A(xor,delta,A(at,a,i)),A(at,b,i))));
}
static Symbol mirror_ring_list(DefinitionState *s,unsigned kind){
  Operations o=operations(s);Symbol ring=require_map_mirror_ring(s),list=require_to_list(s),len=require_list_length(s),
    valid=require_is_list(s),at=require_graph_apply(s),reverse=require_color_reverse_index(s),
    edge=require_map_edge(s),range=require_function_image(s),image=definition_symbol(s,"set.Image");
  const DefinitionExpr *m=kind==1?V0:R(X),*data=kind==1?V1:R(Y),*r=U(list,data),*n=U(len,r),
    *target=A(ring,m,data);
  if(kind==0)return E(AND(U(valid,target),EQ(U(len,target),n)));
  if(kind==1)return E(IMP(IN(R(Y),n),
    EQ(A(at,target,R(Y)),A(at,U(edge,m),A(at,r,A(reverse,n,R(Y)))))));
  return E(EQ(U(range,target),A(image,U(range,r),A(at,L(U(edge,m)),B))));
}
static Symbol mirror_ring_shape(DefinitionState *s){return mirror_ring_list(s,0);}
static Symbol mirror_ring_at(DefinitionState *s){return mirror_ring_list(s,1);}
static Symbol mirror_ring_range(DefinitionState *s){return mirror_ring_list(s,2);}
static Symbol mirror_ring_last(DefinitionState *s){
  Operations o=operations(s);Symbol ring=require_map_mirror_ring(s),norm=require_to_list(s),len=require_list_length(s),
    last=require_list_last_or(s),edge=require_map_edge(s),at=require_graph_apply(s);
  const DefinitionExpr *m=R(X),*r=R(Y),*w=U(norm,r),*mirrored=A(ring,m,r);
  return E(IMP(IN(ZERO,U(len,w)),EQ(A(last,mirrored,ZERO),A(at,U(edge,m),A(at,w,ZERO)))));
}
static Symbol mirror_ring_cycle(DefinitionState *s,unsigned kind){
  Operations o=operations(s);Symbol mirror=require_map_mirror(s),ring=require_map_mirror_ring(s),
    valid=require_is_finite_map(s),plain=require_map_plain(s),list=require_to_list(s),len=require_list_length(s),
    at=require_graph_apply(s),node=require_map_node(s),face=require_map_face(s),
    reverse=require_color_reverse_index(s),next=require_natural_successor(s),
    property=kind==2?require_map_node_perimeter(s):require_map_node_ring(s);
  const DefinitionExpr *m=kind==0?V0:R(X),*data=kind==0?V1:R(Y),*old=U(list,data),
    *r=A(ring,m,data),*n=U(len,old),*mapGuard=AND(U(valid,m),U(plain,m)),
    *input=A(property,m,data),*rm=U(mirror,m);
  if(kind==0){
    const DefinitionExpr *i=R(Y),*j=U(next,i),*s_i=ITE(EQ(j,n),ZERO,j);
    const DefinitionExpr *nodeStep=EQ(A(at,U(node,rm),A(at,r,i)),A(at,r,s_i)),
      *faceStep=EQ(A(at,U(face,m),A(at,r,i)),A(at,old,A(reverse,n,s_i)));
    return E(IMP(AND(mapGuard,AND(input,IN(i,n))),AND(nodeStep,faceStep)));
  }
  return E(IMP(AND(mapGuard,input),A(property,rm,r)));
}
static Symbol mirror_ring_steps(DefinitionState *s){return mirror_ring_cycle(s,0);}
static Symbol mirror_node_ring(DefinitionState *s){return mirror_ring_cycle(s,1);}
static Symbol mirror_perimeter(DefinitionState *s){return mirror_ring_cycle(s,2);}
static Symbol mirror_quasicubic(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
    mirror=require_map_mirror(s),ring=require_map_mirror_ring(s),quasi=require_map_quasicubic(s);
  const DefinitionExpr *m=R(X),*r=R(Y),*guard=AND(U(valid,m),U(plain,m));
  return E(IMP(AND(guard,A(quasi,m,r)),A(quasi,U(mirror,m),A(ring,m,r))));
}
static Symbol native_face_orbit(DefinitionState *s,bool mirrored){
  Operations o=operations(s);Symbol mirror=require_map_mirror(s),valid=require_is_finite_map(s),
    plain=require_map_plain(s),orbit=require_map_face_orbit(s),face=require_map_face(s),at=require_graph_apply(s);
  const DefinitionExpr *m=R(X),*x=R(Y);
  if(mirrored)return E(IMP(AND(U(valid,m),U(plain,m)),EQ(A(orbit,U(mirror,m),x),A(orbit,m,x))));
  return E(IMP(AND(U(valid,m),IN(x,V0)),EQ(A(orbit,m,A(at,U(face,m),x)),A(orbit,m,x))));
}
static Symbol map_face_step(DefinitionState *s){return native_face_orbit(s,false);}
static Symbol mirror_face_orbit(DefinitionState *s){return native_face_orbit(s,true);}
static Symbol mirror_ring_face_orbit(DefinitionState *s){
  Operations o=operations(s);Symbol mirror=require_map_mirror(s),ring=require_map_mirror_ring(s),
    valid=require_is_finite_map(s),plain=require_map_plain(s),list=require_to_list(s),
    len=require_list_length(s),at=require_graph_apply(s),orbit=require_map_face_orbit(s),
    reverse=require_color_reverse_index(s),next=require_natural_successor(s),cycle=require_map_node_ring(s);
  const DefinitionExpr *m=V0,*r=V1,*old=U(list,r),*n=U(len,old),*i=R(Y),*j=U(next,i),
    *si=ITE(EQ(j,n),ZERO,j),*k=A(reverse,n,si),*rm=U(mirror,m);
  const DefinitionExpr *g=AND(AND(U(valid,m),U(plain,m)),AND(A(cycle,m,r),IN(i,n)));
  return E(IMP(g,EQ(A(orbit,rm,A(at,A(ring,m,r),i)),A(orbit,m,A(at,old,k)))));
}
static Symbol mirror_ring_property(DefinitionState *s,bool arities){
  Operations o=operations(s);Symbol mirror=require_map_mirror(s),ring=require_map_mirror_ring(s),
    valid=require_is_finite_map(s),plain=require_map_plain(s),cycle=require_map_node_ring(s),
    property=arities?require_map_ring_arities(s):require_map_simple_ring(s);
  const DefinitionExpr *m=R(X),*r=R(Y),*rm=U(mirror,m),*rr=A(ring,m,r);
  const DefinitionExpr *input=arities?AND(A(cycle,m,r),A(property,m,r)):A(property,m,r);
  return E(IMP(AND(AND(U(valid,m),U(plain,m)),input),A(property,rm,rr)));
}
static Symbol mirror_ring_simple(DefinitionState *s){return mirror_ring_property(s,false);}
static Symbol mirror_ring_arities(DefinitionState *s){return mirror_ring_property(s,true);}
static Symbol mirror_ring_kernel(DefinitionState *s){
  Operations o=operations(s);Symbol mirror=require_map_mirror(s),ring=require_map_mirror_ring(s),
    valid=require_is_finite_map(s),plain=require_map_plain(s),cycle=require_map_node_ring(s),
    band=require_map_face_band(s),kernel=require_map_ring_kernel(s);
  const DefinitionExpr *m=R(X),*r=R(Y),*rm=U(mirror,m),*rr=A(ring,m,r);
  const DefinitionExpr *g=AND(AND(U(valid,m),U(plain,m)),A(cycle,m,r));
  return E(IMP(g,AND(EQ(A(band,rm,rr),A(band,m,r)),EQ(A(kernel,rm,rr),A(kernel,m,r)))));
}
static Symbol matching_transport(DefinitionState *s) {
  Operations o=operations(s);Symbol conj=require_graph_conjugate(s),at=require_graph_apply(s),inj=require_injective_function(s),dom=require_function_domain(s),im=require_function_image(s),on=require_noncrossing_matching_on(s);
  const DefinitionExpr *a=P0(B),*b=P1(B),*f=L(R(X)),*d=L(U(dom,R(X)));
  Symbol order=E(AI(AND(IN(a,d),IN(b,d)),EQ(IN(a,b),IN(A(at,f,a),A(at,f,b)))));
  return E(IMP(AND(U(inj,R(X)),AND(A(on,U(dom,R(X)),R(Y)),R(order))),A(on,U(im,R(X)),A(conj,R(X),R(Y)))));
}
static Symbol matching_cyclic_conjugation(DefinitionState *s){
  Operations o=operations(s);Symbol nat=require_natural(s),graph=require_cyclic_index_graph(s),
    inverse=require_inverse(s),conj=require_graph_conjugate(s),on=require_noncrossing_matching_on(s);
  const DefinitionExpr *n=R(X),*m=R(Y),*rotation=U(inverse,U(graph,n)),*changed=A(conj,rotation,m);
  return E(IMP(AND(U(nat,n),A(on,n,m)),A(on,n,changed)));
}
static Symbol matching_inverse_transport(DefinitionState *s) {
  Operations o=operations(s);Symbol conj=require_graph_conjugate(s),at=require_graph_apply(s),inj=require_injective_function(s),dom=require_function_domain(s),im=require_function_image(s),inv=require_inverse(s),on=require_noncrossing_matching_on(s);
  const DefinitionExpr *a=P0(B),*b=P1(B),*f=L(R(X)),*d=L(U(dom,R(X)));
  Symbol order=E(AI(AND(IN(a,d),IN(b,d)),EQ(IN(a,b),IN(A(at,f,a),A(at,f,b)))));
  return E(IMP(AND(U(inj,R(X)),AND(A(on,U(im,R(X)),R(Y)),R(order))),A(on,U(dom,R(X)),A(conj,U(inv,R(X)),R(Y)))));
}
static Symbol matching_shift_transport(DefinitionState *s) {
  Operations o=operations(s);Symbol conj=require_graph_conjugate(s),shift=require_natural_shift(s),inv=require_inverse(s),on=require_noncrossing_matching_on(s),matching=require_noncrossing_matching(s),norm=require_to_nat(s),add=require_integer_add(s),select=require_select(s);
  const DefinitionExpr *n=U(norm,V0),*k=U(norm,V1),*interval=A(select,A(add,k,n),NOT(IN(B,L(k))));
  return E(IMP(A(on,interval,R(Y)),A(matching,V0,A(conj,U(inv,A(shift,V0,V1)),R(Y)))));
}
static Symbol matching_shift_forward(DefinitionState *s) {
  Operations o=operations(s);Symbol conj=require_graph_conjugate(s),shift=require_natural_shift(s),on=require_noncrossing_matching_on(s),
    matching=require_noncrossing_matching(s),norm=require_to_nat(s),add=require_integer_add(s),select=require_select(s);
  const DefinitionExpr *n=U(norm,V0),*k=U(norm,V1),*interval=A(select,A(add,k,n),NOT(IN(B,L(k))));
  return E(IMP(A(matching,V0,R(Y)),A(on,interval,A(conj,A(shift,V0,V1),R(Y)))));
}
static Symbol matching_selection_transport(DefinitionState *s) {
  Operations o=operations(s);Symbol conj=require_graph_conjugate(s),at=require_graph_apply(s),inj=require_injective_function(s),dom=require_function_domain(s),on=require_noncrossing_matching_on(s),sel=require_select(s),selected=require_matching_selection(s);
  const DefinitionExpr *pulled=A(sel,U(dom,V0),IN(A(at,L(V0),B),L(R(Y))));
  return E(IMP(AND(U(inj,V0),A(on,U(dom,V0),V1)),
    EQ(A(selected,A(conj,V0,V1),R(Y)),A(selected,V1,pulled))));
}
static Symbol matching_carrier(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),
    on=require_noncrossing_matching_on(s),n=require_to_nat(s);
  return E(EQ(A(m,R(X),R(Y)),A(on,U(n,R(X)),R(Y))));
}
static Symbol matching_set_finite(DefinitionState*s){
  return E(U(require_finite(s),U(require_color_matching_set(s),R(X))));
}
static Symbol matching_set_membership(DefinitionState*s){
  Operations o=operations(s);
  return E(EQ(IN(R(Y),U(require_color_matching_set(s),R(X))),A(require_noncrossing_matching(s),R(X),R(Y))));
}
static Symbol matching_empty(DefinitionState*s){
  Operations o=operations(s);return E(A(require_noncrossing_matching(s),ZERO,ZERO));
}
static Symbol matching_set_empty(DefinitionState*s){
  Operations o=operations(s);return E(EQ(U(require_color_matching_set(s),ZERO),U(definition_symbol(s,"set.Singleton"),ZERO)));
}
static Symbol matching_product_fold(DefinitionState*s){
  Operations o=operations(s);Symbol product=require_color_matching_product(s),chord=require_color_matching_chord(s),fold=require_natural_and_fold(s),len=require_list_length(s);
  const DefinitionExpr *weight=A(chord,PAIR(L(R(X)),L(R(Y))),B);
  return E(EQ(A(product,R(X),R(Y)),A(fold,U(len,R(X)),weight)));
}
/* X=(ports,matching), Y=(prefix length,suffix length). */
static Symbol matching_product_interval(DefinitionState*s){
  Operations o=operations(s);Symbol product=require_color_matching_product(s),chord=require_color_matching_chord(s),fold=require_natural_and_fold(s),len=require_list_length(s),normal=require_to_nat(s),add=require_integer_add(s);
  const DefinitionExpr *m=U(normal,P0(R(Y))),*n=U(normal,P1(R(Y))),*data=PAIR(L(V0),L(V1)),
    *prefix=A(chord,data,B),*suffix=A(chord,data,A(add,L(m),B));
  return E(IMP(EQ(U(len,V0),A(add,m,n)),EQ(A(product,V0,V1),AND(A(fold,m,prefix),A(fold,n,suffix)))));
}
static Symbol matching_factor_empty(DefinitionState*s){
  Operations o=operations(s);return E(EQ(U(require_color_matching_factor(s),ZERO),ONE));
}
static Symbol matching_chord_restrict(DefinitionState*s){
  Operations o=operations(s);Symbol chord=require_color_matching_chord(s),restrictOp=require_graph_restrict(s),
    function=require_function(s),domain=require_function_domain(s);
  const DefinitionExpr *i=P1(R(Y)),*mask=P0(R(Y));
  return E(IMP(AND(U(function,V1),AND(IN(i,U(domain,V1)),IN(i,mask))),
    EQ(A(chord,PAIR(V0,A(restrictOp,V1,mask)),i),A(chord,R(X),i))));
}
static Symbol matching_chord_zero_mate(DefinitionState*s){
  Operations o=operations(s);return E(IMP(EQ(A(require_graph_apply(s),V1,R(Y)),ZERO),
    EQ(A(require_color_matching_chord(s),R(X),R(Y)),ONE)));
}
/* Semantic views used by polynomial reflection. The source coefficients stay
 * raw; rounding occurs only at this proposition boundary. */
static Symbol matching_product_round(DefinitionState*s){
 Operations o=operations(s);Symbol product=require_color_matching_product(s),chord=require_color_matching_chord(s),
  len=require_list_length(s),round=definition_symbol(s,"ite.RoundBool");
 return E(EQ(U(round,A(product,R(X),R(Y))),AI(IN(B,L(U(len,R(X)))),A(chord,L(PAIR(R(X),R(Y))),B))));
}
static Symbol matching_factor_round(DefinitionState*s){
 Operations o=operations(s);Symbol factor=require_color_matching_factor(s),product=require_color_matching_product(s),
  matching=require_noncrossing_matching(s),len=require_list_length(s),round=definition_symbol(s,"ite.RoundBool");
 return E(EQ(U(round,U(factor,R(X))),EA(A(matching,L(U(len,R(X))),B),A(product,L(R(X)),B))));
}
static Symbol move_coverage_round(DefinitionState*s){
 Operations o=operations(s);Symbol coverage=require_color_move_coverage(s),factor=require_color_matching_factor(s),
  ports=require_color_mask_ports(s),norm=require_to_list(s),range=require_function_image(s),round=definition_symbol(s,"ite.RoundBool");
 return E(EQ(U(round,A(coverage,R(X),R(Y))),EA(IN(B,L(U(range,U(norm,P0(R(Y)))))),
  U(factor,A(ports,L(R(X)),PAIR(P0(B),L(P1(R(Y)))))))));
}
static Symbol mask_selection_member(DefinitionState*s){
 Operations o=operations(s);Symbol selection=require_color_mask_selection(s),len=require_list_length(s),
  norm=require_to_list(s),at=require_graph_apply(s),round=definition_symbol(s,"ite.RoundBool");
 return E(EQ(IN(R(Y),U(selection,R(X))),AND(IN(R(Y),U(len,R(X))),U(round,A(at,U(norm,R(X)),R(Y))))));
}
static Symbol mask_bit_member(DefinitionState*s){
 Operations o=operations(s);Symbol selection=require_color_mask_selection(s),len=require_list_length(s),
  norm=require_to_list(s),at=require_graph_apply(s),round=definition_symbol(s,"ite.RoundBool");
 return E(EQ(U(round,ITE(IN(R(Y),U(len,R(X))),A(at,U(norm,R(X)),R(Y)),ZERO)),IN(R(Y),U(selection,R(X)))));
}
static Symbol mask_valid_selection(DefinitionState*s){
 Operations o=operations(s);Symbol selection=require_color_mask_selection(s),len=require_list_length(s),
  norm=require_to_list(s),at=require_graph_apply(s),valid=require_color_mask_valid(s);
 return E(IMP(U(valid,R(X)),EQ(IN(R(Y),U(selection,R(X))),
  AND(IN(R(Y),U(len,R(X))),EQ(A(at,U(norm,R(X)),R(Y)),ONE)))));
}
static Symbol mask_trace(DefinitionState*s){
 Operations o=operations(s);Symbol result=o.one;
 for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){
  unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);
  Symbol claim=define_color_mask_trace_claim(s,d,p);result=E(AND(R(result),R(claim)));
 }
 return result;
}
static Symbol matching_chord_round(DefinitionState*s){
 Operations o=operations(s);Symbol chord=require_color_matching_chord(s),at=require_graph_apply(s),norm=require_to_list(s),
  rows=require_color_chord_rows_tail(s),reverse=require_color_reverse_index(s),round=definition_symbol(s,"ite.RoundBool");
 const DefinitionExpr *i=R(Y),*j=A(at,V1,i),*v=A(at,U(norm,V0),i),*w=A(at,U(norm,V0),j),
  *weight=P0(A(rows,P1(v),A(reverse,j,i)));
 return E(EQ(U(round,A(chord,R(X),R(Y))),IMP(IN(i,j),AND(EQ(U(round,P0(v)),U(round,P0(w))),U(round,weight)))));
}
/* Every finite table can be supplied as the nested-pair row data expected by
 * the polynomial. This asserts representability, not a compiler trace. */
static Symbol chord_rows_realize(DefinitionState*s){
 Operations o=operations(s);Symbol rows=require_color_chord_rows_tail(s),len=require_list_length(s),
  norm=require_to_list(s),at=require_graph_apply(s);
 return E(EX(AI(IN(B,L(L(U(len,R(X))))),
  EQ(P0(A(rows,L(B),B)),A(at,L(L(U(norm,R(X)))),B)))));
}
static Symbol chord_matrix_realize(DefinitionState*s){
 Operations o=operations(s);Symbol rows=require_color_chord_rows_tail(s),len=require_list_length(s),
  norm=require_to_list(s),at=require_graph_apply(s);
 const DefinitionExpr *row=A(at,L(L(U(norm,R(X)))),B),*data=P0(A(rows,L(B),B));
 return E(EX(AI(IN(B,L(L(U(len,R(X))))),AI(IN(B,L(U(len,row))),
  EQ(P0(A(rows,L(data),B)),A(at,L(U(norm,row)),B))))));
}
static Symbol chord_valuation(DefinitionState*s){
 Operations o=operations(s);Symbol rows=require_color_chord_rows_tail(s),norm=require_to_nat(s),
  at=require_graph_apply(s),reverse=require_color_reverse_index(s);
 const DefinitionExpr *i=P0(B),*j=P1(B),*n=L(L(U(norm,R(X)))),
  *weight=P0(A(rows,P0(A(rows,L(B),i)),A(reverse,j,i)));
 return E(EX(AI(AND(IN(i,n),AND(IN(j,n),IN(i,j))),EQ(weight,EQ(j,A(at,L(L(R(Y))),i))))));
}
static Symbol matching_oriented_law(DefinitionState*s,bool equality){
 Operations o=operations(s);Symbol matching=require_noncrossing_matching(s),selection=require_matching_selection(s),
  norm=require_to_nat(s),at=require_graph_apply(s);
 const DefinitionExpr *i=B,*j=A(at,L(V1),i),
  *point=equality?EQ(j,A(at,L(R(Y)),i)):EQ(IN(i,L(R(Y))),IN(j,L(R(Y)))),
  *forward=AI(IN(i,L(U(norm,V0))),IMP(IN(i,j),point));
 return E(IMP(AND(A(matching,V0,V1),equality?AND(A(matching,V0,R(Y)),forward):forward),
  equality?EQ(V1,R(Y)):A(selection,V1,R(Y))));
}
static Symbol matching_oriented_selection(DefinitionState*s){return matching_oriented_law(s,false);}
static Symbol matching_oriented_equality(DefinitionState*s){return matching_oriented_law(s,true);}
/* X=(ticks,(chord rows,matching)), Y=mask. An isolating valuation turns the
 * weighted factor into the semantic assertion that the mask is a selection. */
static Symbol matching_factor_selected(DefinitionState*s){
 Operations o=operations(s);Symbol rows=require_color_chord_rows_tail(s),len=require_list_length(s),
  at=require_graph_apply(s),reverse=require_color_reverse_index(s),round=definition_symbol(s,"ite.RoundBool");
 const DefinitionExpr *ticks=V0,*data=P0(V1),*m=P1(V1),*n=U(len,ticks),*i=P0(B),*j=P1(B),
  *weight=P0(A(rows,P0(A(rows,L(data),i)),A(reverse,j,i))),
  *valuation=AI(AND(IN(i,L(n)),AND(IN(j,L(n)),IN(i,j))),EQ(weight,EQ(j,A(at,L(m),i))));
 return E(IMP(AND(A(require_noncrossing_matching(s),n,m),valuation),
  EQ(U(round,U(require_color_matching_factor(s),A(require_color_mask_ports(s),ticks,PAIR(R(Y),data)))),
   A(require_matching_selection(s),m,U(require_color_mask_selection(s),R(Y))))));
}
static Symbol matching_coverage_reflection(DefinitionState*s){
 Operations o=operations(s);
 return E(IMP(A(require_color_closed_move_cover(s),R(X),R(Y)),A(require_color_semantic_move_cover(s),R(X),R(Y))));
}
static Symbol matching_choices_empty(DefinitionState*s){
  Operations o=operations(s);return E(EQ(A(require_color_matching_choices(s),R(X),PAIR(ZERO,R(Y))),ZERO));
}
/* A permutation suffices for this local weight calculation. Off-domain
 * values of the original word are allowed: both sides observe the same
 * total application. */
static Symbol matching_chord_shift(DefinitionState*s){
  Operations o=operations(s);Symbol chord=require_color_matching_chord(s),at=require_graph_apply(s),
    graph=require_function_graph(s),normal=require_to_list(s),nat=require_natural(s),
    add=require_integer_add(s),shift=require_natural_shift(s),conj=require_graph_conjugate(s),perm=require_permutation_on(s);
  const DefinitionExpr *n=P0(R(Y)),*offset=P0(P1(R(Y))),*i=P1(P1(R(Y))),
    *slice=A(graph,n,A(at,L(U(normal,V0)),A(add,L(offset),B))),
    *translated=A(conj,A(shift,n,offset),V1);
  return E(IMP(AND(AND(U(nat,n),U(nat,offset)),AND(A(perm,n,V1),IN(i,n))),
    EQ(A(chord,PAIR(slice,V1),i),A(chord,PAIR(V0,translated),A(add,offset,i)))));
}
/* X=(word,permutation), Y=(count,offset). The entire weighted product
 * transports by the same local equality; no matching enumeration is involved. */
static Symbol matching_product_shift(DefinitionState*s){
  Operations o=operations(s);Symbol chord=require_color_matching_chord(s),product=require_color_matching_product(s),
    fold=require_natural_and_fold(s),at=require_graph_apply(s),graph=require_function_graph(s),
    normal=require_to_list(s),nat=require_natural(s),add=require_integer_add(s),
    shift=require_natural_shift(s),conj=require_graph_conjugate(s),perm=require_permutation_on(s);
  const DefinitionExpr *n=P0(R(Y)),*offset=P1(R(Y)),
    *slice=A(graph,n,A(at,L(U(normal,V0)),A(add,L(offset),B))),
    *translated=A(conj,A(shift,n,offset),V1),
    *weights=A(chord,PAIR(L(V0),L(translated)),A(add,L(offset),B));
  return E(IMP(AND(AND(U(nat,n),U(nat,offset)),A(perm,n,V1)),
    EQ(A(product,slice,V1),A(fold,n,weights))));
}
/* X=(word,graph), Y=(inside size,outside size). Only the returning mate
 * and total length are needed to split the raw weights at the first chord. */
static Symbol matching_product_cut(DefinitionState*s){
  Operations o=operations(s);Symbol chord=require_color_matching_chord(s),product=require_color_matching_product(s),
    fold=require_natural_and_fold(s),nat=require_natural(s),len=require_list_length(s),at=require_graph_apply(s),
    add=require_integer_add(s),succ=require_successor(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*j=A(add,ONE,a),*sj=U(succ,j),
    *inside=A(fold,a,A(chord,L(R(X)),A(add,ONE,B))),
    *outside=A(fold,b,A(chord,L(R(X)),A(add,L(sj),B)));
  return E(IMP(AND(AND(U(nat,a),U(nat,b)),AND(EQ(U(len,V0),A(add,sj,b)),EQ(A(at,V1,j),ZERO))),
    EQ(A(product,V0,V1),AND(A(chord,R(X),ZERO),AND(inside,outside)))));
}
/* X=(word,ambient graph), Y=(count,(offset,local permutation)). A functional
 * supergraph preserves all observed mates of the translated local graph. */
static Symbol matching_product_subgraph(DefinitionState*s){
  Operations o=operations(s);Symbol chord=require_color_matching_chord(s),product=require_color_matching_product(s),
    fold=require_natural_and_fold(s),at=require_graph_apply(s),graph=require_function_graph(s),
    normal=require_to_list(s),nat=require_natural(s),add=require_integer_add(s),
    shift=require_natural_shift(s),conj=require_graph_conjugate(s),perm=require_permutation_on(s),
    function=require_function(s),subset=definition_symbol(s,"set.Subset");
  const DefinitionExpr *n=P0(R(Y)),*offset=P0(P1(R(Y))),*m=P1(P1(R(Y))),
    *slice=A(graph,n,A(at,L(U(normal,V0)),A(add,L(offset),B))),
    *translated=A(conj,A(shift,n,offset),m),
    *weights=A(chord,L(R(X)),A(add,L(offset),B));
  return E(IMP(AND(AND(U(nat,n),U(nat,offset)),AND(A(perm,n,m),AND(U(function,V1),A(subset,translated,V1)))),
    EQ(A(product,slice,m),A(fold,n,weights))));
}
/* X=word, Y=((inside size,outside size),(inside matching,outside matching)). */
static Symbol matching_product_join(DefinitionState*s){
  Operations o=operations(s);Symbol product=require_color_matching_product(s),chord=require_color_matching_chord(s),
    nat=require_natural(s),matching=require_noncrossing_matching(s),add=require_integer_add(s),succ=require_successor(s),
    shift=require_natural_shift(s),conj=require_graph_conjugate(s),len=require_list_length(s),
    join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton"),
    graph=require_function_graph(s),at=require_graph_apply(s),norm=require_to_list(s);
  const DefinitionExpr *a=P0(P0(R(Y))),*b=P1(P0(R(Y))),*mi=P0(P1(R(Y))),*mo=P1(P1(R(Y))),
    *j=A(add,ONE,a),*sj=U(succ,j),*n=A(add,sj,b),
    *inside=A(conj,A(shift,a,ONE),mi),*outside=A(conj,A(shift,b,sj),mo),
    *edge=A(join,U(single,PAIR(ZERO,j)),U(single,PAIR(j,ZERO))),*m=A(join,A(join,edge,inside),outside),
    *wi=A(graph,a,A(at,L(U(norm,R(X))),A(add,ONE,B))),
    *wo=A(graph,b,A(at,L(U(norm,R(X))),A(add,L(sj),B)));
  return E(IMP(AND(AND(U(nat,a),U(nat,b)),AND(AND(A(matching,a,mi),A(matching,b,mo)),EQ(U(len,R(X)),n))),
    EQ(A(product,R(X),m),AND(A(chord,PAIR(R(X),m),ZERO),AND(A(product,wi,mi),A(product,wo,mo))))));
}
/* A single paired existential carries the two sizes and local matchings.
 * The witnesses are semantic objects, not indices in a matching enumeration. */
static Symbol matching_product_decomposition(DefinitionState*s){
  Operations o=operations(s);Symbol product=require_color_matching_product(s),chord=require_color_matching_chord(s),
    nat=require_natural(s),matching=require_noncrossing_matching(s),add=require_integer_add(s),succ=require_successor(s),
    len=require_list_length(s),graph=require_function_graph(s),at=require_graph_apply(s),norm=require_to_list(s);
  const DefinitionExpr *n=U(len,V0),*a=P0(P0(B)),*b=P1(P0(B)),*mi=P0(P1(B)),*mo=P1(P1(B)),
    *j=A(add,ONE,a),*sj=U(succ,j),
    *wi=A(graph,a,A(at,L(L(U(norm,V0))),A(add,ONE,B))),
    *wo=A(graph,b,A(at,L(L(U(norm,V0))),A(add,L(sj),B)));
  const DefinitionExpr *valid=AND(AND(U(nat,a),U(nat,b)),AND(A(matching,a,mi),A(matching,b,mo))),
    *sizes=AND(EQ(L(A(at,V1,ZERO)),j),EQ(L(n),A(add,sj,b))),
    *weights=EQ(L(A(product,V0,V1)),AND(A(chord,L(R(X)),ZERO),AND(A(product,wi,mi),A(product,wo,mo))));
  return E(IMP(AND(A(matching,n,V1),IN(ZERO,n)),EA(valid,AND(sizes,weights))));
}
static Symbol matching_choices_last(DefinitionState*s){
  Operations o=operations(s);Symbol choices=require_color_matching_choices(s),factor=require_color_matching_factor(s),cons=require_list_cons(s);
  const DefinitionExpr *same=OR(AND(P0(V0),P0(V1)),AND(NOT(P0(V0)),NOT(P0(V1))));
  return E(EQ(A(choices,V0,PAIR(A(cons,V1,ZERO),R(Y))),
    AND(same,AND(P0(P1(V0)),AND(U(factor,R(Y)),U(factor,ZERO))))));
}
static Symbol matching_suffix_cons(DefinitionState*s){
 Operations o=operations(s);Symbol norm=require_to_list(s),len=require_list_length(s),at=require_graph_apply(s),
  graph=require_function_graph(s),next=require_natural_successor(s),succ=require_successor(s),add=require_integer_add(s),
  reverse=require_color_reverse_index(s),cons=require_list_cons(s);
 const DefinitionExpr *word=A(cons,V0,V1),*k=R(Y),*sk=U(succ,k),
  *left=A(graph,A(reverse,U(len,U(norm,word)),sk),A(at,L(U(norm,word)),A(add,L(U(next,sk)),B))),
  *right=A(graph,A(reverse,U(len,U(norm,V1)),k),A(at,L(U(norm,V1)),A(add,L(U(next,k)),B)));
 return E(IMP(IN(k,U(len,V1)),EQ(left,right)));
}
/* X=(head,tail), Y=(matching,offset in tail). */
static Symbol matching_first_weight(DefinitionState*s){
 Operations o=operations(s);Symbol cons=require_list_cons(s),norm=require_to_list(s),at=require_graph_apply(s),
  len=require_list_length(s),succ=require_successor(s),rows=require_color_chord_rows_tail(s),chord=require_color_matching_chord(s);
 const DefinitionExpr *m=P0(R(Y)),*k=P1(R(Y)),*v=V0,*w=A(at,U(norm,V1),k),
  *same=OR(AND(P0(v),P0(w)),AND(NOT(P0(v)),NOT(P0(w)))),
  *weight=AND(same,P0(A(rows,P1(v),k)));
 return E(IMP(AND(IN(k,U(len,V1)),EQ(A(at,m,ZERO),U(succ,k))),
  EQ(A(chord,PAIR(A(cons,v,V1),m),ZERO),weight)));
}
static Symbol matching_first_offset(DefinitionState*s){
 Operations o=operations(s);Symbol cons=require_list_cons(s),len=require_list_length(s),nat=require_natural(s),
  at=require_graph_apply(s),succ=require_successor(s),matching=require_noncrossing_matching(s),parity=require_natural_parity(s);
 const DefinitionExpr *m=P0(R(Y)),*k=P1(R(Y)),*word=A(cons,V0,V1);
 return E(IMP(AND(AND(U(nat,k),A(matching,U(len,word),m)),EQ(A(at,m,ZERO),U(succ,k))),
  AND(IN(k,U(len,V1)),EQ(U(parity,k),ZERO))));
}
static Symbol matching_cons_slices(DefinitionState*s){
 Operations o=operations(s);Symbol cons=require_list_cons(s),len=require_list_length(s),nat=require_natural(s),
  at=require_graph_apply(s),succ=require_successor(s),next=require_natural_successor(s),add=require_integer_add(s),
  norm=require_to_list(s),graph=require_function_graph(s),reverse=require_color_reverse_index(s);
 const DefinitionExpr *k=P0(R(Y)),*b=P1(R(Y)),*word=A(cons,V0,V1),*sk=U(succ,k),*ssk=U(succ,sk),
  *leftIn=A(graph,k,A(at,L(U(norm,word)),A(add,ONE,B))),
  *rightIn=A(graph,k,A(at,L(U(norm,V1)),B)),
  *leftOut=A(graph,b,A(at,L(U(norm,word)),A(add,L(ssk),B))),
  *rightOut=A(graph,A(reverse,U(len,U(norm,V1)),k),A(at,L(U(norm,V1)),A(add,L(U(next,k)),B)));
 return E(IMP(AND(IN(k,U(len,V1)),AND(U(nat,b),EQ(U(len,word),A(add,ssk,b)))),
  AND(EQ(leftIn,rightIn),EQ(leftOut,rightOut))));
}
static Symbol matching_cons_join(DefinitionState*s){
 Operations o=operations(s);Symbol cons=require_list_cons(s),len=require_list_length(s),at=require_graph_apply(s),
  succ=require_successor(s),next=require_natural_successor(s),add=require_integer_add(s),norm=require_to_list(s),
  graph=require_function_graph(s),reverse=require_color_reverse_index(s),matching=require_noncrossing_matching(s),
  product=require_color_matching_product(s),shift=require_natural_shift(s),conj=require_graph_conjugate(s),rows=require_color_chord_rows_tail(s),
  join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
 const DefinitionExpr *k=P0(R(Y)),*mi=P0(P1(R(Y))),*mo=P1(P1(R(Y))),*word=A(cons,V0,V1),*d=A(reverse,U(len,V1),k),
  *j=A(add,ONE,k),*sj=U(succ,j),*edge=A(join,U(single,PAIR(ZERO,j)),U(single,PAIR(j,ZERO))),
  *m=A(join,A(join,edge,A(conj,A(shift,k,ONE),mi)),A(conj,A(shift,d,sj),mo)),
  *wi=A(graph,k,A(at,L(U(norm,V1)),B)),
  *wo=A(graph,A(reverse,U(len,U(norm,V1)),k),A(at,L(U(norm,V1)),A(add,L(U(next,k)),B))),
  *w=A(at,U(norm,V1),k),*same=OR(AND(P0(V0),P0(w)),AND(NOT(P0(V0)),NOT(P0(w)))),
  *weight=AND(same,P0(A(rows,P1(V0),k)));
 return E(IMP(AND(IN(k,U(len,V1)),AND(A(matching,k,mi),A(matching,d,mo))),
  AND(A(matching,U(len,word),m),EQ(A(product,word,m),AND(weight,AND(A(product,wi,mi),A(product,wo,mo)))))));
}
static Symbol matching_choice_value(DefinitionState*s,Symbol v,Symbol r,Symbol inside,Symbol k){
 Operations o=operations(s);Symbol norm=require_to_list(s),len=require_list_length(s),at=require_graph_apply(s),
  graph=require_function_graph(s),next=require_natural_successor(s),add=require_integer_add(s),reverse=require_color_reverse_index(s),
  cat=require_list_concat(s),rows=require_color_chord_rows_tail(s),factor=require_color_matching_factor(s),parity=require_natural_parity(s);
 const DefinitionExpr *word=U(norm,R(r)),*w=A(at,word,R(k)),
  *prefix=A(graph,R(k),A(at,L(word),B)),
  *suffix=A(graph,A(reverse,U(len,word),R(k)),A(at,L(word),A(add,L(U(next,R(k))),B))),
  *b=P0(R(v)),*c=P0(w),*same=OR(AND(b,c),AND(NOT(b),NOT(c)));
 return E(AND(NOT(U(parity,R(k))),AND(same,AND(P0(A(rows,P1(R(v)),R(k))),
  AND(U(factor,A(cat,R(inside),prefix)),U(factor,suffix))))));
}
static Symbol matching_choices_shift(DefinitionState*s){
 Operations o=operations(s);Symbol cons=require_list_cons(s),succ=require_successor(s),append=require_color_code_append(s),len=require_list_length(s);
 Symbol v=E(V0),w=E(P0(V1)),z=E(P0(P1(V1))),r=E(P1(P1(V1))),inside=E(P0(R(Y))),k=E(P1(R(Y)));
 Symbol word=E(A(cons,R(w),A(cons,R(z),R(r)))),ssk=E(U(succ,U(succ,R(k)))),
  nextv=E(PAIR(P0(R(v)),P1(P1(P1(R(v)))))),nextInside=E(A(append,R(inside),A(cons,R(w),A(cons,R(z),ZERO))));
 Symbol left=matching_choice_value(s,v,word,inside,ssk),right=matching_choice_value(s,nextv,r,nextInside,k);
 return E(IMP(IN(R(k),U(len,R(r))),EQ(R(left),R(right))));
}
static Symbol matching_chord_normalized(DefinitionState*s){
  Operations o=operations(s);Symbol chord=require_color_matching_chord(s),normal=require_to_list(s);
  return E(EQ(A(chord,PAIR(U(normal,V0),V1),R(Y)),R(chord)));
}
static Symbol matching_product_normalized(DefinitionState*s){
  Operations o=operations(s);Symbol product=require_color_matching_product(s),normal=require_to_list(s);
  return E(EQ(A(product,U(normal,R(X)),R(Y)),R(product)));
}
static Symbol matching_factor_normalized(DefinitionState*s){
  Operations o=operations(s);Symbol factor=require_color_matching_factor(s),normal=require_to_list(s);
  return E(EQ(U(factor,U(normal,R(X))),U(factor,R(X))));
}
/* X=(first,(candidate,(skipped,rest))), Y=inside; native five-input layout. */
static Symbol matching_next(DefinitionState*s,Symbol partners){
  Operations o=operations(s);Symbol factor=require_color_matching_factor(s),cons=require_list_cons(s),append=require_color_code_append(s);
  const DefinitionExpr *v=V0,*w=P0(V1),*z=P0(P1(V1)),*r=P1(P1(V1)),*rest=A(cons,z,r),
   *same=OR(AND(P0(v),P0(w)),AND(NOT(P0(v)),NOT(P0(w)))),
   *branch=AND(same,AND(P0(P1(v)),AND(U(factor,R(Y)),U(factor,rest)))),
   *nextv=PAIR(P0(v),P1(P1(P1(v)))),*inside=A(append,R(Y),A(cons,w,A(cons,z,ZERO)));
  return E(EQ(A(partners,v,PAIR(A(cons,w,rest),R(Y))),OR(branch,A(partners,nextv,PAIR(r,inside)))));
}
static Symbol matching_choices_next(DefinitionState*s){return matching_next(s,require_color_matching_choices(s));}
/* X=(carrier,matching), Y=mask. No subset condition on the mask. */
static Symbol matching_restriction(DefinitionState *s) {
  Operations o=operations(s);Symbol on=require_noncrossing_matching_on(s),
    selection=require_matching_selection(s),meet=require_intersection(s),restrict_op=require_graph_restrict(s);
  return E(IMP(AND(A(on,V0,V1),A(selection,V1,R(Y))),
    A(on,A(meet,V0,R(Y)),A(restrict_op,V1,R(Y)))));
}
static Symbol matching_chord_restriction(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),
    on=require_noncrossing_matching_on(s),n=require_to_nat(s),at=require_graph_apply(s),
    select=require_select(s),restrict_op=require_graph_restrict(s),meet=require_intersection(s);
  const DefinitionExpr *inside=A(select,A(at,V1,R(Y)),IN(L(R(Y)),B));
  return E(IMP(AND(A(m,V0,V1),IN(R(Y),U(n,V0))),
    A(on,A(meet,U(n,V0),inside),A(restrict_op,V1,inside))));
}
static Symbol matching_even(DefinitionState *s) {
  Operations o=operations(s);Symbol on=require_noncrossing_matching_on(s),
    finite=require_finite(s),parity=require_set_parity(s),zero=definition_symbol(s,"bool.False");
  return E(IMP(AND(U(finite,R(X)),A(on,R(X),R(Y))),EQ(U(parity,R(X)),R(zero))));
}
/* X=m, Y=(S,T): invariance commutes with union, without any matching premise. */
static Symbol matching_selection_union(DefinitionState *s) {
  Operations o=operations(s);Symbol selected=require_matching_selection(s),join=definition_symbol(s,"set.Union2");
  return E(IMP(AND(A(selected,R(X),P0(R(Y))),A(selected,R(X),P1(R(Y)))),
    A(selected,R(X),A(join,P0(R(Y)),P1(R(Y))))));
}
static Symbol matching_selection_edges(DefinitionState *s){
  Operations o=operations(s);Symbol fn=require_function(s),selection=require_matching_selection(s);
  const DefinitionExpr *graph=R(X),*mask=L(R(Y));
  const DefinitionExpr *same=AI(IN(B,L(graph)),EQ(IN(P0(B),mask),IN(P1(B),mask)));
  return E(IMP(U(fn,graph),EQ(A(selection,graph,R(Y)),same)));
}
static Symbol matching_edge_selection(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),selected=require_matching_selection(s),
    n=require_to_nat(s),at=require_graph_apply(s),upair=definition_symbol(s,"set.Upair");
  return E(IMP(AND(A(m,V0,V1),IN(R(Y),U(n,V0))),A(selected,V1,A(upair,R(Y),A(at,V1,R(Y))))));
}
/* Original port labels are retained on both sides of the first chord. */
static Symbol matching_first_split(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),on=require_noncrossing_matching_on(s),
    n=require_to_nat(s),at=require_graph_apply(s),select=require_select(s),next=require_successor(s),
    restrict_op=require_graph_restrict(s),parity=require_natural_parity(s);
  const DefinitionExpr *j=A(at,V1,ZERO),*carrier=U(n,V0);
  const DefinitionExpr *inside=A(select,j,IN(ZERO,B));
  const DefinitionExpr *outside=A(select,carrier,NOT(IN(B,L(U(next,j)))));
  return E(IMP(AND(A(m,V0,V1),IN(ZERO,carrier)),
    AND(AND(IN(j,carrier),EQ(U(parity,j),ONE)),
      AND(A(on,inside,A(restrict_op,V1,inside)),A(on,outside,A(restrict_op,V1,outside))))));
}
/* Both sizes are quantified together; the restrictions keep the original
 * graph until the checked interval conjugation relabels its vertices. */
static Symbol matching_first_decomposition_kind(DefinitionState *s,bool recover) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),nat=require_natural(s),
    norm=require_to_nat(s),at=require_graph_apply(s),sel=require_select(s),succ=require_successor(s),
    res=require_graph_restrict(s),conj=require_graph_conjugate(s),shift=require_natural_shift(s),
    inv=require_inverse(s),add=require_integer_add(s);
  const DefinitionExpr *n=U(norm,V0),*j=A(at,V1,ZERO),*sj=U(succ,j);
  const DefinitionExpr *inside=A(sel,j,IN(ZERO,B));
  const DefinitionExpr *outside=A(sel,n,NOT(IN(B,L(sj))));
  const DefinitionExpr *a=P0(B),*b=P1(B);
  const DefinitionExpr *inner=A(conj,U(inv,A(shift,a,ONE)),L(A(res,V1,inside)));
  const DefinitionExpr *outer=A(conj,U(inv,A(shift,b,L(sj))),L(A(res,V1,outside)));
  if(recover){
    Symbol join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
    const DefinitionExpr *chord=A(join,U(single,PAIR(ZERO,L(j))),U(single,PAIR(L(j),ZERO)));
    const DefinitionExpr *restored=A(join,A(join,chord,A(conj,A(shift,a,ONE),inner)),A(conj,A(shift,b,L(sj)),outer));
    return E(IMP(AND(A(m,V0,V1),IN(ZERO,n)),
      EA(AND(U(nat,a),U(nat,b)),
        AND(AND(EQ(L(j),A(add,ONE,a)),EQ(L(n),A(add,L(sj),b))),
          AND(AND(A(m,a,inner),A(m,b,outer)),EQ(restored,L(V1)))))));
  }
  return E(IMP(AND(A(m,V0,V1),IN(ZERO,n)),
    EA(AND(U(nat,a),U(nat,b)),
      AND(AND(EQ(L(j),A(add,ONE,a)),EQ(L(n),A(add,L(sj),b))),
        AND(A(m,a,inner),A(m,b,outer))))));
}
static Symbol matching_first_decomposition(DefinitionState *s){return matching_first_decomposition_kind(s,false);}
static Symbol matching_first_round_trip(DefinitionState *s){return matching_first_decomposition_kind(s,true);}
/* X=(A,f), Y=(B,g). Cross-block noncrossing is the only geometric premise;
 * all other obligations are discharged uniformly by disjoint graph union. */
static Symbol matching_disjoint_union(DefinitionState *s) {
  Operations o=operations(s);Symbol on=require_noncrossing_matching_on(s),at=require_graph_apply(s),
    join=definition_symbol(s,"set.Union2"),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a=V0,*f=V1,*b=P0(R(Y)),*g=P1(R(Y)),*i=P0(B),*j=P1(B);
  const DefinitionExpr *fi=A(at,L(f),i),*gj=A(at,L(g),j);
  const DefinitionExpr *cross=AND(NOT(AND(IN(i,j),AND(IN(j,fi),IN(fi,gj)))),
    NOT(AND(IN(j,i),AND(IN(i,gj),IN(gj,fi)))));
  return E(IMP(AND(AND(A(on,a,f),A(on,b,g)),
    AND(A(disjoint,a,b),AI(AND(IN(i,L(a)),IN(j,L(b))),cross))),
    A(on,A(join,a,b),A(join,f,g))));
}
static Symbol matching_separated_union(DefinitionState *s) {
  Operations o=operations(s);Symbol on=require_noncrossing_matching_on(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *a=V0,*f=V1,*b=P0(R(Y)),*g=P1(R(Y)),*i=P0(B),*j=P1(B);
  return E(IMP(AND(AND(A(on,a,f),A(on,b,g)),AI(AND(IN(i,L(a)),IN(j,L(b))),IN(i,j))),
    A(on,A(join,a,b),A(join,f,g))));
}
static Symbol matching_single_chord(DefinitionState *s) {
  Operations o=operations(s);Symbol on=require_noncrossing_matching_on(s),join=definition_symbol(s,"set.Union2"),
    single=definition_symbol(s,"set.Singleton"),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *graph=A(join,U(single,PAIR(R(X),R(Y))),U(single,PAIR(R(Y),R(X))));
  return E(IMP(NOT(EQ(R(X),R(Y))),A(on,A(upair,R(X),R(Y)),graph)));
}
static Symbol matching_enclosed_union(DefinitionState *s) {
  Operations o=operations(s);Symbol on=require_noncrossing_matching_on(s),join=definition_symbol(s,"set.Union2"),
    single=definition_symbol(s,"set.Singleton"),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*edge=A(upair,a,b);
  const DefinitionExpr *graph=A(join,U(single,PAIR(a,b)),U(single,PAIR(b,a)));
  return E(IMP(AND(A(on,V0,V1),AND(IN(a,b),AI(IN(B,L(V0)),AND(IN(L(a),B),IN(B,L(b)))))),
    A(on,A(join,edge,V0),A(join,graph,V1))));
}
static Symbol matching_first_reconstruction(DefinitionState *s) {
  Operations o=operations(s);Symbol on=require_noncrossing_matching_on(s),m=require_noncrossing_matching(s),
    norm=require_to_nat(s),succ=require_successor(s),sel=require_select(s),join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *n=U(norm,V0),*j=V1,*inside=A(sel,j,IN(ZERO,B)),*outside=A(sel,n,NOT(IN(B,L(U(succ,j)))));
  const DefinitionExpr *chord=A(join,U(single,PAIR(ZERO,j)),U(single,PAIR(j,ZERO)));
  return E(IMP(AND(AND(IN(j,n),IN(ZERO,j)),AND(A(on,inside,P0(R(Y))),A(on,outside,P1(R(Y))))),
    A(m,V0,A(join,A(join,chord,P0(R(Y))),P1(R(Y))))));
}
static Symbol matching_prepend_pair(DefinitionState *s){
  Operations o=operations(s);Symbol op=require_matching_prepend_pair(s),m=require_noncrossing_matching(s),
    natural=require_natural(s),next=require_natural_successor(s);
  const DefinitionExpr *n=R(X),*graph=R(Y),*total=U(next,U(next,n));
  return E(IMP(AND(U(natural,n),A(m,n,graph)),A(m,total,A(op,n,graph))));
}
static Symbol matching_prepend_pair_selection(DefinitionState *s){
  Operations o=operations(s);Symbol op=require_matching_prepend_pair(s),m=require_noncrossing_matching(s),
    natural=require_natural(s),next=require_natural_successor(s),select=require_matching_selection(s),tail=require_list_tail_mask(s);
  const DefinitionExpr *n=V0,*graph=V1,*mask=R(Y),*ext=A(op,n,graph),*keep=A(tail,n,A(tail,U(next,n),mask));
  const DefinitionExpr *start=AND(U(natural,n),A(m,n,graph));
  return E(IMP(AND(start,A(select,ext,mask)),AND(EQ(IN(ZERO,mask),IN(ONE,mask)),A(select,graph,keep))));
}
static Symbol matching_leading_mates(DefinitionState *s){
  Operations o=operations(s);Symbol at=require_graph_apply(s),m=require_noncrossing_matching(s),natural=require_natural(s);
  const DefinitionExpr *n=R(X),*graph=R(Y),*a=A(at,graph,ZERO),*b=A(at,graph,ONE);
  const DefinitionExpr *start=AND(U(natural,n),AND(A(m,n,graph),IN(ONE,n)));
  const DefinitionExpr *live=AND(IN(ZERO,n),AND(IN(a,n),IN(b,n)));
  const DefinitionExpr *back=AND(EQ(A(at,graph,a),ZERO),EQ(A(at,graph,b),ONE));
  const DefinitionExpr *paired=EQ(EQ(a,ONE),EQ(b,ZERO)),*order=IMP(NOT(EQ(a,ONE)),AND(IN(ONE,b),IN(b,a)));
  return E(IMP(start,AND(live,AND(back,AND(NOT(EQ(a,b)),AND(paired,order))))));
}
static Symbol matching_smooth_interval(DefinitionState *s){
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),natural=require_natural(s),
    two=definition_symbol(s,"set.Two"),on=require_noncrossing_matching_on(s),sel=require_select(s);
  const DefinitionExpr *n=R(X),*graph=R(Y),*rest=A(sel,n,NOT(IN(B,R(two))));
  const DefinitionExpr *start=AND(U(natural,n),AND(A(m,n,graph),IN(ONE,n)));
  return E(IMP(start,A(on,rest,A(require_matching_smooth_interval(s),n,graph))));
}
static Symbol matching_smooth_interval_selection(DefinitionState *s){
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),natural=require_natural(s),
    two=definition_symbol(s,"set.Two"),select=require_select(s),compatible=require_matching_selection(s),
    smooth=require_matching_smooth_interval(s);
  const DefinitionExpr *n=V0,*graph=V1,*kept=R(Y),*u=A(select,n,NOT(IN(B,R(two))));
  const DefinitionExpr *start=AND(U(natural,n),AND(A(m,n,graph),IN(ONE,n)));
  const DefinitionExpr *agree=AI(IN(B,L(L(u))),EQ(IN(B,L(B)),IN(B,L(L(kept)))));
  const DefinitionExpr *lift=EA(A(compatible,L(graph),B),AND(EQ(IN(ZERO,B),IN(ONE,B)),agree));
  return E(IMP(AND(start,A(compatible,A(smooth,n,graph),kept)),lift));
}
static Symbol matching_smooth_leading(DefinitionState *s){
  Operations o=operations(s);Symbol matching=require_noncrossing_matching(s),natural=require_natural(s),
    next=require_natural_successor(s),smooth=require_matching_smooth_leading(s);
  const DefinitionExpr *n=R(X),*graph=R(Y),*total=U(next,U(next,n));
  return E(IMP(AND(U(natural,n),A(matching,total,graph)),A(matching,n,A(smooth,n,graph))));
}
static Symbol matching_smooth_leading_selection(DefinitionState *s){
  Operations o=operations(s);Symbol matching=require_noncrossing_matching(s),natural=require_natural(s),
    next=require_natural_successor(s),compatible=require_matching_selection(s),smooth=require_matching_smooth_leading(s),
    tail=require_list_tail_mask(s);
  const DefinitionExpr *n=V0,*graph=V1,*mask=R(Y),*n1=U(next,n),*total=U(next,n1);
  const DefinitionExpr *start=AND(U(natural,n),A(matching,total,graph));
  const DefinitionExpr *kept=A(tail,L(n),A(tail,L(n1),B));
  const DefinitionExpr *agree=AI(IN(B,L(L(n))),EQ(IN(B,L(kept)),IN(B,L(L(mask)))));
  const DefinitionExpr *lift=EA(A(compatible,L(graph),B),AND(EQ(IN(ZERO,B),IN(ONE,B)),agree));
  return E(IMP(AND(start,A(compatible,A(smooth,n,graph),mask)),lift));
}
static Symbol matching_first_recovery(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),norm=require_to_nat(s),at=require_graph_apply(s),
    succ=require_successor(s),sel=require_select(s),r=require_graph_restrict(s),join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *n=U(norm,V0),*j=A(at,V1,ZERO),*inside=A(sel,j,IN(ZERO,B)),*outside=A(sel,n,NOT(IN(B,L(U(succ,j)))));
  const DefinitionExpr *chord=A(join,U(single,PAIR(ZERO,j)),U(single,PAIR(j,ZERO)));
  return E(IMP(AND(A(m,V0,V1),IN(ZERO,n)),EQ(A(join,A(join,chord,A(r,V1,inside)),A(r,V1,outside)),V1)));
}
static Symbol matching_pair_reconstruction(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),nat=require_natural(s),add=require_integer_add(s),succ=require_successor(s),
    conj=require_graph_conjugate(s),shift=require_natural_shift(s),join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *j=A(add,ONE,V0),*sj=U(succ,j),*n=A(add,sj,V1);
  const DefinitionExpr *inside=A(conj,A(shift,V0,ONE),P0(R(Y))),*outside=A(conj,A(shift,V1,sj),P1(R(Y)));
  const DefinitionExpr *chord=A(join,U(single,PAIR(ZERO,j)),U(single,PAIR(j,ZERO)));
  return E(IMP(AND(AND(U(nat,V0),U(nat,V1)),AND(A(m,V0,P0(R(Y))),A(m,V1,P1(R(Y))))),
    A(m,n,A(join,A(join,chord,inside),outside))));
}
static Symbol edge_irreflexive(DefinitionState*s) {
  Operations o=operations(s);Symbol edge=require_diagram_edge_check(s);
  return E(EQ(A(edge,PAIR(R(X),R(X)),R(Y)),ZERO));
}
static Symbol colors_partition(DefinitionState*s) {
  Operations o=operations(s);Symbol a[4];
  for(unsigned c=0;c<4;++c)a[c]=require_diagram_color_test(s,c);
  return E(OR(R(a[0]),OR(R(a[1]),OR(R(a[2]),R(a[3])))));
}
static Symbol path_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_diagram_bit_at(s);return E(EQ(A(op,ZERO,R(Y)),R(Y)));
}
static Symbol seeds_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_diagram_seed_evaluation(s);return E(EQ(A(op,ZERO,R(Y)),ZERO));
}
static Symbol interior_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_diagram_interior_check(s);return E(EQ(A(op,ZERO,R(Y)),ONE));
}
static Symbol code_append_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_color_code_append(s);return E(EQ(A(op,ZERO,R(Y)),R(Y)));
}
static Symbol code_head_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_color_code_head(s);return E(EQ(U(op,ZERO),ZERO));
}
static Symbol code_head_cons(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_color_code_head(s),cons=require_list_cons(s);
  return E(EQ(U(op,A(cons,R(X),R(Y))),R(X)));
}
static Symbol code_append_normalized(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_color_code_append(s),norm=require_to_list(s),cat=require_list_concat(s);
  return E(EQ(U(norm,R(op)),A(cat,R(X),R(Y))));
}
static Symbol code_append_cons(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_color_code_append(s),cons=require_list_cons(s);
  return E(EQ(A(op,A(cons,P0(R(X)),P1(R(X))),R(Y)),A(cons,P0(R(X)),A(op,P1(R(X)),R(Y)))));
}
static Symbol mask_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_color_mask_valid(s);return E(EQ(U(op,ZERO),ONE));
}
static Symbol mask_cons(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_color_mask_valid(s),cons=require_list_cons(s),two=definition_symbol(s,"set.Two");
  return E(EQ(U(op,A(cons,R(X),R(Y))),AND(IN(R(X),R(two)),U(op,R(Y)))));
}
static Symbol chord_rows_zero(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_color_chord_rows_tail(s);return E(EQ(A(op,R(X),ZERO),R(X)));
}
static Symbol chord_rows_shift(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_color_chord_rows_tail(s),nat=require_natural(s),succ=require_successor(s);
  return E(IMP(U(nat,R(Y)),EQ(A(op,R(X),U(succ,R(Y))),A(op,P1(R(X)),R(Y)))));
}
static Symbol mask_cons_bit(DefinitionState*s,bool bit){
  Operations o=operations(s);Symbol op=require_color_mask_valid(s),cons=require_list_cons(s);
  return E(EQ(U(op,A(cons,bit?ONE:ZERO,R(X))),U(op,R(X))));
}
static Symbol mask_cons_zero(DefinitionState*s){return mask_cons_bit(s,false);}
static Symbol mask_cons_one(DefinitionState*s){return mask_cons_bit(s,true);}
static Symbol mask_ports_empty(DefinitionState*s){
  Operations o=operations(s);Symbol op=require_color_mask_ports(s);return E(EQ(A(op,ZERO,R(Y)),ZERO));
}
static Symbol mask_ports_cons(DefinitionState*s){
  Operations o=operations(s);Symbol op=require_color_mask_ports(s),cons=require_list_cons(s),head=require_color_code_head(s),tail=require_list_tail(s);
  return E(EQ(A(op,A(cons,ZERO,P0(R(X))),PAIR(P1(R(X)),R(Y))),
    A(cons,PAIR(U(head,P1(R(X))),P0(R(Y))),A(op,P0(R(X)),PAIR(U(tail,P1(R(X))),P1(R(Y)))))));
}
static Symbol mask_action_bases(DefinitionState*s,bool shape){
  Operations o=operations(s);Symbol result=o.one,len=require_list_length(s),valid=require_is_list(s);
  for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){
    unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);Symbol action=define_color_mask_action(s,d,p);
    const DefinitionExpr *value=A(action,R(X),R(Y));
    result=shape?E(AND(R(result),AND(U(valid,value),EQ(U(len,value),U(len,R(X)))))):
      E(AND(R(result),EQ(A(action,ZERO,R(Y)),ZERO)));
  }
  return result;
}
static Symbol mask_action_empty(DefinitionState*s){return mask_action_bases(s,false);}
static Symbol mask_program_empty(DefinitionState*s){
  Operations o=operations(s);Symbol result=o.one;
  for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){
    unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);
    Symbol program=require_color_mask_program(s,d,p),base=define_color_palette_program(s,p);
    result=E(AND(R(result),EQ(U(program,ZERO),R(base))));
  }
  return result;
}
static Symbol reverse_index_last(DefinitionState*s){
  Operations o=operations(s);Symbol op=require_color_reverse_index(s),nat=require_natural(s),succ=require_successor(s);
  return E(IMP(U(nat,R(X)),EQ(A(op,U(succ,R(X)),R(X)),ZERO)));
}
static Symbol reverse_index_step(DefinitionState*s){
  Operations o=operations(s);Symbol op=require_color_reverse_index(s),nat=require_natural(s),succ=require_successor(s);
  return E(IMP(AND(U(nat,R(X)),IN(R(Y),R(X))),EQ(A(op,U(succ,R(X)),R(Y)),U(succ,R(op)))));
}
static Symbol reverse_index_bound(DefinitionState*s){
  Operations o=operations(s);Symbol op=require_color_reverse_index(s),nat=require_natural(s);
  return E(IMP(AND(U(nat,R(X)),IN(R(Y),R(X))),AND(U(nat,R(op)),IN(R(op),R(X)))));
}
static Symbol reverse_index_translate(DefinitionState*s){
  Operations o=operations(s);Symbol op=require_color_reverse_index(s),nat=require_natural(s),succ=require_successor(s);
  return E(IMP(AND(U(nat,R(X)),U(nat,R(Y))),EQ(A(op,U(succ,R(X)),U(succ,R(Y))),R(op))));
}
static Symbol reverse_index_partition(DefinitionState*s){
  Operations o=operations(s);Symbol op=require_color_reverse_index(s),nat=require_natural(s),succ=require_successor(s),add=require_integer_add(s);
  return E(IMP(AND(U(nat,R(X)),IN(R(Y),R(X))),EQ(A(add,U(succ,R(Y)),R(op)),R(X))));
}
/* X=(endpoint,index), Y=common prefix. Only the nonempty directed interval
 * is needed by a lower chord endpoint. */
static Symbol reverse_index_offset(DefinitionState*s){
 Operations o=operations(s);Symbol op=require_color_reverse_index(s),nat=require_natural(s),add=require_integer_add(s);
 return E(IMP(AND(AND(U(nat,V0),U(nat,R(Y))),IN(V1,V0)),
  EQ(A(op,A(add,R(Y),V0),A(add,R(Y),V1)),A(op,V0,V1))));
}
static Symbol mask_program_cons(DefinitionState*s){
  Operations o=operations(s);Symbol core=require_color_mask_program_core(s),step=require_color_mask_program_step(s),cons=require_list_cons(s);
  return E(EQ(A(core,A(cons,V0,V1),R(Y)),
    A(step,ITE(EQ(V0,ONE),P1(P1(R(Y))),P0(P1(R(Y)))),A(core,V1,R(Y)))));
}
static Symbol mask_program_bits(DefinitionState*s){
 Operations o=operations(s);Symbol result=o.one,cons=require_list_cons(s),succ=require_successor(s),colors[]={o.zero,o.one,0,0};
 colors[2]=definition_unary(s,succ,o.one);colors[3]=definition_unary(s,succ,colors[2]);
 for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){
  unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);Symbol op=require_color_mask_program(s,d,p);
  for(unsigned bit=0;bit<2;++bit){
   Symbol rows[4];for(unsigned c=0;c<4;++c){unsigned e=c==3?0:c+1;bool active=e&&e!=d;
    rows[c]=E(PAIR(R(colors[(p>>(2*(e^(active&&bit?d:0))))&3]),PAIR(active?ZERO:ONE,active?U(op,R(X)):ZERO)));}
   result=E(AND(R(result),EQ(U(op,A(cons,bit?ONE:ZERO,R(X))),PAIR(PAIR(R(rows[0]),R(rows[1])),PAIR(R(rows[2]),R(rows[3]))))));
  }
 }
 return result;
}
static Symbol mask_program_normalized(DefinitionState*s){
 Operations o=operations(s);Symbol op=require_color_mask_program_core(s),norm=require_to_list(s);
 return E(EQ(A(op,U(norm,R(X)),R(Y)),R(op)));
}
static Symbol nonzero_membership(DefinitionState*s){
 Operations o=operations(s);Symbol nz=require_nonzero_colors(s),two=four_color_digit(s,2),three=four_color_digit(s,3);
 return E(EQ(IN(R(X),R(nz)),OR(EQ(R(X),ONE),OR(EQ(R(X),R(two)),EQ(R(X),R(three))))));
}
static Symbol mask_program_rows(DefinitionState*s){
 Operations o=operations(s);Symbol result=o.one,len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),tail=require_list_tail(s),succ=require_successor(s),digits[]={o.zero,o.one,0,0};
 digits[2]=definition_unary(s,succ,o.one);digits[3]=definition_unary(s,succ,digits[2]);
 for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){
  unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);Symbol op=require_color_mask_program(s,d,p);
  for(unsigned i=0;i<4;++i){
   unsigned c=i==3?0:i+1;bool active=c&&c!=d;Symbol rows[3];
   for(unsigned bit=0;bit<3;++bit){bool empty=bit==2;unsigned value=(p>>(2*(c^(active&&bit==1?d:0))))&3;
    rows[bit]=E(PAIR(R(digits[value]),PAIR(empty||!active?ONE:ZERO,empty||!active?ZERO:U(op,U(tail,R(X))))));}
   const DefinitionExpr*part=i<2?P0(U(op,R(X))):P1(U(op,R(X)));part=i&1?P1(part):P0(part);
   result=E(AND(R(result),EQ(part,ITE(EQ(U(len,R(X)),ZERO),R(rows[2]),ITE(EQ(A(at,U(norm,R(X)),ZERO),ONE),R(rows[1]),R(rows[0]))))));
  }
 }
 return result;
}
static Symbol mask_program_decomposition(DefinitionState*s){
 Operations o=operations(s);Symbol op=require_color_mask_program_core(s),step=require_color_mask_program_step(s),
  len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),tail=require_list_tail(s);
 const DefinitionExpr*head=A(at,U(norm,R(X)),ZERO),*selected=ITE(EQ(head,ONE),P1(P1(R(Y))),P0(P1(R(Y))));
 return E(EQ(R(op),ITE(EQ(U(len,R(X)),ZERO),P0(R(Y)),A(step,selected,A(op,U(tail,R(X)),R(Y))))));
}
static Symbol mask_program_empty_tail(DefinitionState*s){
 Operations o=operations(s);Symbol op=require_color_mask_program_core(s),len=require_list_length(s),tail=require_list_tail(s);
 return E(IMP(EQ(U(len,R(X)),ZERO),EQ(A(op,U(tail,R(X)),R(Y)),R(op))));
}
static Symbol mask_program_advance(DefinitionState*s){
 Operations o=operations(s);Symbol result=o.one,advance=require_color_program_advance(s),tail=require_list_tail(s),nz=require_nonzero_colors(s);
 for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);
  Symbol op=require_color_mask_program(s,d,p),dir=four_color_digit(s,d);
  const DefinitionExpr*active=AND(IN(R(Y),R(nz)),NOT(EQ(R(Y),R(dir))));
  result=E(AND(R(result),EQ(A(advance,U(op,R(X)),R(Y)),ITE(active,U(op,U(tail,R(X))),U(op,R(X))))));
 }return result;
}
static Symbol mask_action_shape(DefinitionState*s){return mask_action_bases(s,true);}
static Symbol mask_program_emit(DefinitionState*s){
 Operations o=operations(s);Symbol result=o.one,emit=require_color_program_emit(s),nz=require_nonzero_colors(s),
  len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),xor=require_four_color_xor(s);
 for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);
  Symbol op=require_color_mask_program(s,d,p),dir=four_color_digit(s,d),rename=define_four_color_relabel(s,p);
  const DefinitionExpr*active=AND(IN(R(Y),R(nz)),NOT(EQ(R(Y),R(dir)))),
   *bit=AND(IN(ZERO,U(len,R(X))),EQ(A(at,U(norm,R(X)),ZERO),ONE)),
   *head=ITE(IN(R(Y),R(nz)),U(rename,ITE(AND(active,bit),A(xor,R(Y),R(dir)),R(Y))),R(Y));
  result=E(AND(R(result),EQ(A(emit,U(op,R(X)),R(Y)),head)));
 }return result;
}
static Symbol mask_program_action(DefinitionState*s){
 Operations o=operations(s);Symbol result=o.one,run=require_color_program_run(s);
 for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);
  Symbol op=require_color_mask_program(s,d,p),action=define_color_mask_action(s,d,p);
  result=E(AND(R(result),EQ(A(run,R(X),U(op,R(Y))),R(action))));
 }return result;
}
static Symbol mask_action_cons(DefinitionState*s){
  Operations o=operations(s);Symbol result=o.one,cons=require_list_cons(s),tail=require_list_tail(s),
    len=require_list_length(s),normal=require_to_list(s),at=require_graph_apply(s),nz=require_nonzero_colors(s),xor=require_four_color_xor(s);
  for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){
    unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);Symbol action=define_color_mask_action(s,d,p),dir=four_color_digit(s,d),rename=define_four_color_relabel(s,p);
    const DefinitionExpr *active=AND(IN(V0,R(nz)),NOT(EQ(V0,R(dir)))),
      *bit=AND(IN(ZERO,U(len,R(Y))),EQ(A(at,U(normal,R(Y)),ZERO),ONE)),
      *head=ITE(IN(V0,R(nz)),U(rename,ITE(AND(active,bit),A(xor,V0,R(dir)),V0)),V0),
      *rest=ITE(active,A(action,V1,U(tail,R(Y))),A(action,V1,R(Y)));
    result=E(AND(R(result),EQ(A(action,A(cons,V0,V1),R(Y)),A(cons,head,rest))));
  }
  return result;
}
static Symbol factor_fold(DefinitionState*s){
 Operations o=operations(s);Symbol factor=require_color_matching_factor(s),matches=require_color_matching_set(s),
  product=require_color_matching_product(s),fold=require_finite_or_fold(s),len=require_list_length(s);
 return E(EQ(U(factor,R(X)),A(fold,U(matches,U(len,R(X))),A(product,L(R(X)),B))));
}
static Symbol factor_bound(DefinitionState*s){
 Operations o=operations(s);Symbol factor=require_color_matching_factor(s),product=require_color_matching_product(s),
  matching=require_noncrossing_matching(s),len=require_list_length(s);
 return E(EQ(EQ(OR(U(factor,R(X)),R(Y)),R(Y)),
  AI(A(matching,L(U(len,R(X))),B),EQ(OR(A(product,L(R(X)),B),L(R(Y))),L(R(Y))))));
}
static Symbol factor_cons_bound(DefinitionState*s){
 Operations o=operations(s);Symbol factor=require_color_matching_factor(s),choices=require_color_matching_choices(s),cons=require_list_cons(s);
 const DefinitionExpr *right=A(choices,V0,PAIR(V1,ZERO));
 return E(EQ(OR(U(factor,A(cons,V0,V1)),right),right));
}
static Symbol factor_cons(DefinitionState*s){
 Operations o=operations(s);Symbol factor=require_color_matching_factor(s),choices=require_color_matching_choices(s),cons=require_list_cons(s);
 return E(EQ(U(factor,A(cons,V0,V1)),A(choices,V0,PAIR(V1,ZERO))));
}
static Symbol factor_weighted_bound(DefinitionState*s){
 Operations o=operations(s);Symbol factor=require_color_matching_factor(s),product=require_color_matching_product(s),
  matching=require_noncrossing_matching(s),len=require_list_length(s);
 const DefinitionExpr *weight=P0(R(Y)),*p=P1(R(Y));
 return E(EQ(EQ(OR(AND(weight,U(factor,R(X))),p),p),
  AI(A(matching,L(U(len,R(X))),B),EQ(OR(AND(L(weight),A(product,L(R(X)),B)),L(p)),L(p)))));
}
static Symbol coverage_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_color_move_coverage(s);return E(EQ(A(op,R(X),PAIR(ZERO,R(Y))),ZERO));
}
static Symbol coverage_constructor(DefinitionState*s,bool concat){
 Operations o=operations(s);Symbol sum=require_color_move_coverage(s),factor=require_color_matching_factor(s),ports=require_color_mask_ports(s),
  list=concat?require_list_concat(s):require_list_cons(s);
 const DefinitionExpr *ticks=V0,*a=P0(V1),*b=P1(V1);
 const DefinitionExpr *left=concat?A(sum,ticks,PAIR(a,R(Y))):U(factor,A(ports,ticks,PAIR(P0(a),R(Y))));
 return E(EQ(A(sum,ticks,PAIR(A(list,a,b),R(Y))),OR(left,A(sum,ticks,PAIR(b,R(Y))))));
}
static Symbol coverage_cons(DefinitionState*s){return coverage_constructor(s,false);}
static Symbol coverage_concat(DefinitionState*s){return coverage_constructor(s,true);}
static Symbol cover_definition(DefinitionState*s){
 Operations o=operations(s);Symbol cover=require_color_move_cover(s),sum=require_color_move_coverage(s),factor=require_color_matching_factor(s),ports=require_color_mask_ports(s);
 return E(EQ(A(cover,V0,PAIR(V1,R(Y))),IMP(U(factor,A(ports,V0,PAIR(ZERO,R(Y)))),A(sum,V0,PAIR(V1,R(Y))))));
}
static Symbol cover_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_color_move_cover(s),factor=require_color_matching_factor(s),ports=require_color_mask_ports(s);
  return E(EQ(A(op,R(X),PAIR(ZERO,R(Y))),NOT(U(factor,A(ports,R(X),PAIR(ZERO,R(Y)))))));
}
static Symbol predecessors_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol good=require_diagram_good_at_trace(s);
  Symbol view=E(A(good,R(X),P0(R(Y))));
  Symbol pred=define_color_move_predecessors(s,1,view);
  return E(EQ(A(pred,R(X),ZERO),ONE));
}
static Symbol predecessors_round(DefinitionState*s){
 Operations o=operations(s);Symbol good=E(A(require_diagram_good_at_trace(s),R(X),P0(R(Y)))),result=o.one;
 Symbol round=definition_symbol(s,"ite.RoundBool");
 for(unsigned d=1;d<4;++d){Symbol pred=define_color_move_predecessors(s,d,good),all=define_color_all_predecessors(s,d,good);
  result=E(AND(R(result),EQ(U(round,R(pred)),R(all))));}
 return result;
}
static Symbol predecessors_semantic(DefinitionState*s){
 Operations o=operations(s);Symbol good=E(A(require_diagram_code_good(s),P0(R(X)),P0(R(Y)))),result=o.one;
 for(unsigned d=1;d<4;++d){Symbol pred=define_color_move_predecessors(s,d,good),all=define_color_all_predecessors(s,d,good);
  result=E(AND(R(result),EQ(R(pred),R(all))));}
 return result;
}
static Symbol sufficient_flips(DefinitionState*s){
 Operations o=operations(s);Symbol good=E(A(require_diagram_code_good(s),P0(R(X)),P0(R(Y)))),result=o.one;
 for(unsigned d=1;d<4;++d){Symbol claim=define_color_sufficient_claim(s,d,good);result=E(AND(R(result),R(claim)));}
 return result;
}
static Symbol predecessor_constructor(DefinitionState*s,bool append){
 Operations o=operations(s);Symbol good=E(A(require_diagram_good_at_trace(s),R(X),P0(R(Y)))),result=o.one,
  cons=require_list_cons(s),cat=require_list_concat(s);
 for(unsigned d=1;d<4;++d){Symbol pred=define_color_move_predecessors(s,d,good),condition=define_color_move_condition(s,d,good),row;
  if(append)row=E(EQ(A(pred,R(Y),A(cat,V0,V1)),AND(A(pred,R(Y),V0),A(pred,R(Y),V1))));
  else row=E(EQ(A(pred,R(X),A(cons,P0(R(Y)),P1(R(Y)))),AND(A(condition,R(X),P0(R(Y))),A(pred,R(X),P1(R(Y))))));
  result=E(AND(R(result),R(row)));}
 return result;
}
static Symbol predecessors_cons(DefinitionState*s){return predecessor_constructor(s,false);}
static Symbol predecessors_append(DefinitionState*s){return predecessor_constructor(s,true);}
static Symbol predecessors_palettes(DefinitionState*s){
 Operations o=operations(s);Symbol good=E(A(require_diagram_good_at_trace(s),R(X),P0(R(Y)))),result=o.one,
  cons=require_list_cons(s),valid=require_color_mask_valid(s),run=require_color_program_run(s);
 for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){
  unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);Symbol pred=define_color_move_predecessors(s,d,good),
   table=define_color_palette_program(s,p),program=require_color_mask_program(s,d,p);
  const DefinitionExpr *mask=P0(R(Y)),*tail=P1(R(Y)),*value=A(run,P1(R(X)),U(program,mask));
  Symbol row=E(EQ(A(pred,R(X),A(cons,PAIR(mask,R(table)),tail)),
   AND(AND(U(valid,mask),A(good,P0(R(X)),PAIR(value,value))),A(pred,R(X),tail))));
  result=E(AND(R(result),R(row)));}
 return result;
}
static Symbol decoded_graph(DefinitionState*s) {
  Operations o=operations(s);Symbol decode=require_diagram_decode(s),graph=require_diagram_code_graph(s);
  return E(EQ(P0(U(decode,R(X))),U(graph,R(X))));
}
static Symbol decoded_ring(DefinitionState*s) {
  Operations o=operations(s);Symbol decode=require_diagram_decode(s),ring=require_diagram_code_ring(s);
  return E(EQ(P1(U(decode,R(X))),U(ring,R(X))));
}
static Symbol bad_valid(DefinitionState*s) {
  Operations o=operations(s);Symbol bad=require_diagram_code_bad(s),valid=require_diagram_code_valid(s);
  return E(IMP(A(bad,R(X),R(Y)),U(valid,R(X))));
}
static Symbol invalid_good(DefinitionState*s) {
  Operations o=operations(s);Symbol good=require_diagram_code_good(s),valid=require_diagram_code_valid(s);
  return E(IMP(NOT(U(valid,R(X))),A(good,R(X),R(Y))));
}
static Symbol model_definition(DefinitionState*s) {
 Operations o=operations(s);Symbol model=require_diagram_model_good(s),good=require_diagram_code_good(s),seed=require_diagram_seed_evaluation(s);
 return E(EQ(A(model,PAIR(V0,V1),R(Y)),OR(A(seed,V1,PAIR(V0,PAIR(ZERO,R(Y)))),A(good,V0,R(Y)))));
}
static Symbol model_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol model=require_diagram_model_good(s),good=require_diagram_code_good(s);
  return E(EQ(A(model,PAIR(R(X),ZERO),R(Y)),A(good,R(X),R(Y))));
}
static Symbol matrix_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol matrix=require_color_matching_matrix(s);
  return E(EQ(A(matrix,ZERO,R(Y)),ZERO));
}
static Symbol witness_data(DefinitionState*s) {
  Operations o=operations(s);Symbol witness=require_diagram_matching_witness(s,1);
  return E(EQ(A(witness,R(X),R(Y)),A(witness,R(X),ZERO)));
}
static Symbol contract_off(DefinitionState*s) {
  Operations o=operations(s);Symbol valid=require_map_valid_contract(s),off=require_map_contract_off_ring(s);
  return E(IMP(A(valid,R(X),R(Y)),A(off,R(X),R(Y))));
}
static Symbol contract_sparse(DefinitionState*s) {
  Operations o=operations(s);Symbol valid=require_map_valid_contract(s),sparse=require_map_contract_sparse(s);
  return E(IMP(A(valid,R(X),R(Y)),A(sparse,V0,R(Y))));
}
static Symbol contract_size(DefinitionState*s) {
  Operations o=operations(s);Symbol valid=require_map_valid_contract(s),size=require_contract_size(s);
  return E(IMP(A(valid,R(X),R(Y)),U(size,R(Y))));
}
static Symbol contract_triad(DefinitionState*s) {
  Operations o=operations(s);Symbol valid=require_map_valid_contract(s),len=require_list_length(s),four=require_four_colors(s),triad=require_map_contract_triad_exists(s);
  return E(IMP(A(valid,R(X),R(Y)),IMP(EQ(U(len,R(Y)),R(four)),A(triad,R(X),R(Y)))));
}
static Symbol contract_endpoints_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol ends=require_map_contract_darts(s);
  return E(EQ(A(ends,R(X),ZERO),ZERO));
}
static Symbol contract_size_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol size=require_contract_size(s);
  return E(NOT(U(size,ZERO)));
}
static Symbol contract_face(DefinitionState*s) {
  Operations o=operations(s);Symbol col=require_map_contract_coloring(s),d=require_map_darts(s),face=require_map_face(s),at=require_graph_apply(s),color=require_to_four_color(s);
  return E(IMP(A(col,R(X),R(Y)),AI(IN(B,L(U(d,V0))),
    EQ(U(color,A(at,L(R(Y)),A(at,L(U(face,V0)),B))),U(color,A(at,L(R(Y)),B))))));
}
static Symbol kernel_apart(DefinitionState*s) {
  Symbol band=require_map_face_band(s),kernel=require_map_ring_kernel(s),disjoint=definition_symbol(s,"set.Disjoint");
  return E(A(disjoint,A(band,R(X),R(Y)),A(kernel,R(X),R(Y))));
}
/* Consumer fields stay folded: the structural certificate generator will
 * assemble these predicates, while occurrence transport can select them. */
#define EMB_FIELD(fn,get) \
static Symbol fn(DefinitionState*s) { \
 Operations o=operations(s);Symbol emb=require_map_embeddable(s),field=get(s); \
 return E(IMP(A(emb,R(X),R(Y)),A(field,R(X),R(Y)))); \
}
EMB_FIELD(embedding_geometry,require_map_patch_geometry)
EMB_FIELD(embedding_arities,require_map_ring_arities)
static Symbol embedding_dart_valid(DefinitionState *s) {
  Operations o=operations(s);Symbol darts=require_map_darts(s),valid=require_is_finite_map(s);
  return E(IMP(IN(R(Y),U(darts,R(X))),U(valid,R(X))));
}
static Symbol embedding_patch_valid(DefinitionState *s) {
  Operations o=operations(s);Symbol emb=require_map_embeddable(s),valid=require_is_finite_map(s);
  return E(IMP(A(emb,R(X),R(Y)),U(valid,R(X))));
}
/* An edge that starts on the source perimeter ends off the perimeter. */
static Symbol embedding_patch_perimeter_edge_off(DefinitionState *s){
  Operations o=operations(s);Symbol patch=require_map_embeddable(s),normal=require_to_list(s),range=require_function_image(s),
    at=require_graph_apply(s),edge=require_map_edge(s);
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*rim=U(range,U(normal,r));
  return E(IMP(AND(A(patch,m,r),IN(x,rim)),NOT(IN(A(at,U(edge,m),x),rim))));
}
static Symbol embedding_patch_off_perimeter_node(DefinitionState *s){
  Operations o=operations(s);Symbol patch=require_map_embeddable(s),carrier=require_map_embedding_disk_carrier(s),
    at=require_graph_apply(s),node=require_map_node(s);
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*D=A(carrier,m,r),*N=U(node,m);
  const DefinitionExpr *nx=A(at,N,x),*nnx=A(at,N,nx),*nnnx=A(at,N,nnx);
  return E(IMP(AND(A(patch,m,r),IN(x,D)),AND(IN(nx,D),EQ(nnnx,x))));
}
static Symbol embedding_patch_off_perimeter_kernel_cases(DefinitionState *s){
  Operations o=operations(s);Symbol patch=require_map_embeddable(s),carrier=require_map_embedding_disk_carrier(s),
    at=require_graph_apply(s),node=require_map_node(s),edge=require_map_edge(s),kernel=require_map_ring_kernel(s),
    norm=require_to_list(s),range=require_function_image(s);
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*D=A(carrier,m,r),*Rim=U(range,U(norm,r)),*K=A(kernel,m,r);
  const DefinitionExpr *ex=A(at,U(edge,m),x),*nx=A(at,U(node,m),x);
  const DefinitionExpr *guard=AND(A(patch,m,r),AND(IN(x,D),AND(NOT(IN(x,K)),NOT(IN(ex,K)))));
  return E(IMP(guard,AND(IN(ex,Rim),IN(nx,K))));
}
static Symbol embedding_patch_kernel_off_perimeter(DefinitionState *s){
  Operations o=operations(s);Symbol patch=require_map_embeddable(s),carrier=require_map_embedding_disk_carrier(s),kernel=require_map_ring_kernel(s);
  return E(IMP(A(patch,V0,V1),SUBSET(A(kernel,V0,V1),A(carrier,V0,V1))));
}
static Symbol embedding_patch_kernel_mate_off(DefinitionState *s){
  Operations o=operations(s);
  Symbol patch=require_map_embeddable(s),kernel=require_map_ring_kernel(s),carrier=require_map_embedding_disk_carrier(s),
    edge=require_map_edge(s),at=require_graph_apply(s);
  const DefinitionExpr *x=R(Y),*e=A(at,U(edge,V0),x);
  return E(IMP(AND(A(patch,V0,V1),IN(x,A(kernel,V0,V1))),IN(e,A(carrier,V0,V1))));
}
static Symbol embedding_patch_disk_face_membership(DefinitionState *s){
  Operations o=operations(s);
  Symbol patch=require_map_embeddable(s),disk=require_map_embedding_disk_map(s),
    carrier=require_map_embedding_disk_carrier(s),face=require_map_face_orbit(s);
  const DefinitionExpr *x=P0(R(Y)),*y=P1(R(Y)),*d=A(carrier,V0,V1);
  const DefinitionExpr *source=IN(y,A(face,V0,x));
  const DefinitionExpr *guard=AND(A(patch,V0,V1),AND(IN(x,d),AND(IN(y,d),source)));
  return E(IMP(guard,IN(y,A(face,A(disk,V0,V1),x))));
}
static Symbol embedding_patch_disk_data(DefinitionState *s){
  Operations o=operations(s);Symbol patch=require_map_embeddable(s),rim=require_map_embedding_disk_rim(s),disk=require_map_embedding_disk_map(s),
    carrier=require_map_embedding_disk_carrier(s),typed=require_is_list(s),len=require_list_length(s),valid=require_is_finite_map(s),
    darts=require_map_darts(s),boundary=require_map_simple_edge_cycle(s),node=require_map_node(s),edge=require_map_edge(s),
    at=require_graph_apply(s),normal=require_to_list(s),image=require_function_image(s),connected=require_map_connected(s);
  const DefinitionExpr *m=V0,*r=V1,*q=A(rim,m,r),*d=A(disk,m,r),*D=A(carrier,m,r);
  const DefinitionExpr *S=U(image,U(normal,q)),*edgeLaw=EQ(A(at,L(U(edge,d)),B),A(at,L(U(edge,m)),B));
  const DefinitionExpr *nodeLaw=EQ(A(at,L(U(node,d)),B),A(at,L(U(node,m)),B));
  const DefinitionExpr *rows=AI(IN(B,L(D)),AND(nodeLaw,IMP(NOT(IN(B,L(S))),edgeLaw)));
  const DefinitionExpr *properties=AND(U(valid,d),AND(EQ(U(darts,d),D),AND(A(boundary,d,q),AND(U(connected,d),rows))));
  return E(IMP(A(patch,m,r),AND(U(typed,q),AND(EQ(U(len,q),U(len,r)),properties))));
}
static Symbol embedding_patch_disk_coloring(DefinitionState *s){
  Operations o=operations(s);Symbol patch=require_map_embeddable(s),disk=require_map_embedding_disk_map(s),color=require_map_coloring(s);
  const DefinitionExpr *m=V0,*r=V1,*k=R(Y);
  return E(IMP(AND(A(patch,m,r),A(color,m,k)),A(color,A(disk,m,r),k)));
}
static Symbol embedding_patch_disk_color_words(DefinitionState *s,bool contract){
  Operations o=operations(s);Symbol patch=require_map_embeddable(s),rim=require_map_embedding_disk_rim(s),
    color=contract?require_map_contract_coloring(s):require_map_coloring(s),
    colors=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),back=require_ring_rotate_back(s),trace=require_color_trace(s);
  const DefinitionExpr *m=V0,*r=V1,*k=contract?P1(R(Y)):R(Y),*before=A(colors,r,k),*after=A(colors,A(rim,m,r),k);
  const DefinitionExpr *same=AND(EQ(after,U(back,before)),EQ(U(trace,after),U(back,U(trace,before))));
  const DefinitionExpr *args=contract?PAIR(m,P0(R(Y))):m;
  return E(IMP(AND(A(patch,m,r),A(color,args,k)),same));
}
static Symbol embedding_patch_disk_colors(DefinitionState *s){return embedding_patch_disk_color_words(s,false);}
static Symbol embedding_patch_contract_disk_colors(DefinitionState *s){return embedding_patch_disk_color_words(s,true);}
/* Edge images in the original perimeter order, with no orientation reversal. */
static Symbol embedding_patch_perimeter_edge_ring(DefinitionState *s){
  Operations o=operations(s);Symbol patch=require_map_embeddable(s),edge=require_map_edge(s),at=require_graph_apply(s),
    map=require_list_map(s),typed=require_is_list(s),len=require_list_length(s),simple=require_map_simple_rlink_ring(s),
    band=require_map_face_band(s);
  const DefinitionExpr *m=V0,*r=V1,*q=A(map,r,A(at,L(U(edge,m)),B));
  const DefinitionExpr *data=AND(U(typed,q),AND(EQ(U(len,q),U(len,r)),AND(A(simple,m,q),EQ(A(band,m,q),A(band,m,r)))));
  return E(IMP(A(patch,m,r),data));
}
/* A nonempty source perimeter cuts off precisely the complement of its node orbit. */
static Symbol embedding_patch_perimeter_edge_disk(DefinitionState *s){
  Operations o=operations(s);Symbol patch=require_map_embeddable(s),edge=require_map_edge(s),at=require_graph_apply(s),
    map=require_list_map(s),len=require_list_length(s),proper=require_map_proper_ring(s),mir=require_map_mirror_ring(s),
    normal=require_to_list(s),range=require_function_image(s),darts=require_map_darts(s),select=require_select(s),
    disk=require_map_disk_node_region(s),kernel=require_map_ring_kernel(s),strict=require_map_disk_face_interior(s);
  const DefinitionExpr *m=V0,*r=V1,*q=A(map,r,A(at,L(U(edge,m)),B)),*mirror=A(mir,m,q);
  const DefinitionExpr *rim=U(range,U(normal,r)),*off=A(select,U(darts,m),NOT(IN(B,L(rim))));
  const DefinitionExpr *data=AND(A(proper,m,q),AND(EQ(U(range,U(normal,mirror)),rim),
    AND(EQ(A(disk,m,q),off),EQ(A(strict,m,q),A(kernel,m,r)))));
  return E(IMP(AND(A(patch,m,r),IN(ZERO,U(len,r))),data));
}
/* The rooted disk has an ordinary source-edge-image tail and no strict face. */
static Symbol embedding_patch_source_interior(DefinitionState *s,bool descend){
  Operations o=operations(s);Symbol patch=require_map_embeddable(s),edge=require_map_edge(s),at=require_graph_apply(s),
    map=require_list_map(s),normal=require_to_list(s),range=require_function_image(s),darts=require_map_darts(s),
    len=require_list_length(s),simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s),cons=require_list_cons(s),
    disk=require_map_disk_node_region(s),inner=require_map_disk_face_interior(s),select=require_select(s),typed=require_is_list(s);
  const DefinitionExpr *m=V0,*r=V1,*x=P0(R(Y)),*p=P1(R(Y)),*word=A(cons,x,p);
  const DefinitionExpr *edgeWord=A(map,r,A(at,L(U(edge,m)),B)),*allowed=U(range,U(normal,edgeWord));
  const DefinitionExpr *rim=U(range,U(normal,r)),*away=A(select,U(darts,m),NOT(IN(B,L(rim))));
  const DefinitionExpr *support=SUBSET(U(range,U(normal,p)),allowed),*inside=SUBSET(A(disk,m,word),away);
  const DefinitionExpr *empty=EQ(A(inner,m,word),ZERO),*bounds=descend?AND(support,AND(inside,empty)):AND(support,inside);
  const DefinitionExpr *parent=AND(U(typed,p),AND(A(simple,m,word),AND(A(proper,m,word),bounds)));
  const DefinitionExpr *q=P1(B),*child=A(cons,P0(B),q),*lifted=L(m);
  const DefinitionExpr *smaller=IN(U(len,child),L(U(len,word)));
  const DefinitionExpr *judgment=AND(SUBSET(U(range,U(normal,q)),L(allowed)),AND(SUBSET(A(disk,lifted,child),L(away)),
    AND(EQ(A(inner,lifted,child),ZERO),smaller)));
  const DefinitionExpr *result=AND(U(typed,q),AND(A(simple,lifted,child),AND(A(proper,lifted,child),judgment)));
  return E(IMP(AND(A(patch,m,r),parent),descend?EX(result):NOT(empty)));
}
static Symbol embedding_patch_source_empty_child(DefinitionState *s){return embedding_patch_source_interior(s,true);}
static Symbol embedding_patch_source_disk_nonempty(DefinitionState *s){return embedding_patch_source_interior(s,false);}
static Symbol embedding_patch_source_chordless(DefinitionState *s){
  Operations o=operations(s);Symbol patch=require_map_embeddable(s),edge=require_map_edge(s),at=require_graph_apply(s),
    list=require_to_list(s),range=require_function_image(s),darts=require_map_darts(s),select=require_select(s),
    kernel=require_map_ring_kernel(s);
  const DefinitionExpr *m=V0,*r=V1,*z=R(Y),*e=A(at,U(edge,m),z),*rim=U(range,U(list,r));
  const DefinitionExpr *off=A(select,U(darts,m),NOT(IN(B,L(rim)))),*core=A(kernel,m,r);
  return E(IMP(AND(A(patch,m,r),AND(IN(z,off),IN(e,off))),OR(IN(z,core),IN(e,core))));
}
static Symbol embedding_patch_incidence_statement(DefinitionState *s,bool kernelBounds){
  Operations o=operations(s);Symbol patch=require_map_embeddable(s),edge=require_map_edge(s),node=require_map_node(s),at=require_graph_apply(s),
    list=require_to_list(s),range=require_function_image(s),darts=require_map_darts(s),select=require_select(s),
    kernel=require_map_ring_kernel(s),band=require_map_face_band(s),face=require_map_face_orbit(s),card=require_nat_cardinality(s),
    two=definition_symbol(s,"set.Two"),four=require_four_colors(s),succ=require_successor(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *m=V0,*r=V1,*x=R(Y),*core=A(kernel,m,r),*outside=A(band,m,r),*faceClass=A(face,m,x);
  const DefinitionExpr *rim=U(range,U(list,r)),*mate=A(at,L(U(edge,m)),B),*perimeter=A(select,faceClass,IN(mate,L(outside)));
  const DefinitionExpr *perimeterMate=A(at,L(U(edge,m)),A(at,L(U(node,m)),B)),*incidences=A(upair,B,perimeterMate);
  const DefinitionExpr *present=AND(EQ(L(faceClass),A(face,L(m),B)),EQ(L(perimeter),incidences));
  const DefinitionExpr *perimeterCount=AND(EQ(U(card,perimeter),R(two)),EA(IN(B,L(rim)),present));
  const DefinitionExpr *inside=A(select,faceClass,IN(mate,L(core))),*hasMate=EA(IN(B,L(core)),IN(mate,L(faceClass)));
  const DefinitionExpr *kernelCount=AND(IN(U(card,inside),U(succ,R(four))),hasMate);
  return E(IMP(AND(A(patch,m,r),AND(IN(x,U(darts,m)),NOT(IN(x,core)))),kernelBounds?kernelCount:perimeterCount));
}
static Symbol embedding_patch_perimeter_dart_count(DefinitionState *s){return embedding_patch_incidence_statement(s,false);}
static Symbol embedding_patch_kernel_incidence_bounds(DefinitionState *s){return embedding_patch_incidence_statement(s,true);}
/* X=(source,perimeter), Y=(first kernel dart,last kernel dart). */
static Symbol embedding_patch_kernel_radius_path(DefinitionState *s){
  Operations o=operations(s);Symbol patch=require_map_embeddable(s),kernel=require_map_ring_kernel(s),
    at=require_graph_apply(s),edge=require_map_edge(s),path=require_list_path(s),link=require_map_rlink(s),cons=require_list_cons(s),
    normal=require_to_list(s),range=require_function_image(s),valid=require_is_list(s),len=require_list_length(s),
    last=require_list_last_or(s),next=require_natural_successor(s);
  const DefinitionExpr *m=V0,*k=A(kernel,m,V1),*x=P0(R(Y)),*y=P1(R(Y)),*e=A(at,U(edge,m),x);
  const DefinitionExpr *five=U(next,U(next,U(next,U(next,U(next,ZERO)))));
  const DefinitionExpr *guard=AND(A(patch,m,V1),AND(IN(x,k),IN(y,k)));
  const DefinitionExpr *walk=A(path,A(cons,L(e),B),A(link,L(L(m)),B));
  const DefinitionExpr *tail=AND(U(valid,B),AND(EQ(U(len,B),L(five)),AND(SUBSET(U(range,U(normal,B)),L(k)),
    AND(walk,EQ(A(last,B,L(e)),L(y))))));
  return E(IMP(guard,EX(tail)));
}
static Symbol mirror_embedding_equation(DefinitionState *s,Symbol op) {
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
   mirror=require_map_mirror(s);
 const DefinitionExpr *m=R(X),*r=U(mirror,m),*guard=AND(U(valid,m),U(plain,m));
 return E(IMP(guard,EQ(A(op,r,R(Y)),A(op,m,R(Y)))));
}
static Symbol mirror_region(DefinitionState *s){return mirror_embedding_equation(s,require_map_region(s));}
static Symbol mirror_rlink(DefinitionState *s){return mirror_embedding_equation(s,require_map_rlink(s));}
static Symbol mirror_adjacent(DefinitionState *s){return mirror_embedding_equation(s,require_map_face_adjacent(s));}
static Symbol mirror_face_closure(DefinitionState *s){return mirror_embedding_equation(s,require_map_face_closure(s));}
static Symbol mirror_rlink_path(DefinitionState *s){return mirror_embedding_equation(s,require_map_rlink_path(s));}
static Symbol mirror_radius(DefinitionState *s){return mirror_embedding_equation(s,require_map_radius_two(s));}
static Symbol mirror_rlink_connected(DefinitionState *s){return mirror_embedding_equation(s,require_map_rlink_connected(s));}
static Symbol mirror_at_radius(DefinitionState *s) {
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),
   mirror=require_map_mirror(s),at=require_at_radius_two(s);
 const DefinitionExpr *m=V0,*r=U(mirror,m),*guard=AND(U(valid,m),U(plain,m));
 return E(IMP(guard,EQ(A(at,PAIR(r,V1),R(Y)),A(at,R(X),R(Y)))));
}
static Symbol mirror_embeddable(DefinitionState *s) {
 Operations o=operations(s);Symbol emb=require_map_embeddable(s),mirror=require_map_mirror(s),
   ring=require_map_mirror_ring(s),kernel=require_map_ring_kernel(s);
 const DefinitionExpr *m=R(X),*r=R(Y),*rm=U(mirror,m),*rr=A(ring,m,r);
 return E(IMP(A(emb,m,r),AND(A(emb,rm,rr),EQ(A(kernel,rm,rr),A(kernel,m,r)))));
}
static Symbol mirror_kernel_step(DefinitionState *s) {
 Operations o=operations(s);Symbol mirror=require_map_mirror(s),valid=require_is_finite_map(s),
   plain=require_map_plain(s),region=require_map_region(s),kernel=require_map_ring_kernel(s),
   face=require_map_face(s),at=require_graph_apply(s);
 const DefinitionExpr *m=V0,*r=V1,*a=A(region,m,A(kernel,m,r)),*x=R(Y);
 const DefinitionExpr *ix=A(at,U(face,U(mirror,m)),x);
 const DefinitionExpr *g=AND(AND(U(valid,m),U(plain,m)),IN(x,a));
 return E(IMP(g,AND(IN(ix,a),EQ(A(at,U(face,m),ix),x))));
}
static Symbol mirror_preembedding(DefinitionState *s) {
 Operations o=operations(s);Symbol mirror=require_map_mirror(s),valid=require_is_finite_map(s),
   plain=require_map_plain(s),pre=require_map_preembedding(s),kernel=require_map_ring_kernel(s);
 const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=V1,*k=A(kernel,m,r);
 const DefinitionExpr *source=PAIR(m,PAIR(a,k)),*target=PAIR(U(mirror,m),PAIR(U(mirror,a),k));
 const DefinitionExpr *g=AND(AND(U(valid,m),U(plain,m)),AND(AND(U(valid,a),U(plain,a)),A(pre,source,R(Y))));
 return E(IMP(g,A(pre,target,R(Y))));
}
static Symbol mirror_occurrence(DefinitionState *s) {
 Operations o=operations(s);Symbol mirror=require_map_mirror(s),valid=require_is_finite_map(s),
   plain=require_map_plain(s),occurs=require_map_configuration_occurs(s),ring=require_map_mirror_ring(s);
 const DefinitionExpr *m=V0,*r=V1,*a=P0(R(Y)),*h=P1(R(Y));
 const DefinitionExpr *g=AND(AND(U(valid,a),U(plain,a)),A(occurs,R(X),R(Y)));
 return E(IMP(g,A(occurs,PAIR(U(mirror,m),A(ring,m,r)),PAIR(U(mirror,a),h))));
}
static Symbol occurs_normal_ring(DefinitionState *s) {
 Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),norm=require_to_list(s);
 return E(EQ(A(occurs,PAIR(V0,U(norm,V1)),R(Y)),A(occurs,R(X),R(Y))));
}
static Symbol occurs_ambient_valid(DefinitionState *s) {
 Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),valid=require_is_finite_map(s);
 return E(IMP(A(occurs,R(X),R(Y)),U(valid,P0(R(Y)))));
}
static Symbol embedding_radius(DefinitionState*s) {
 Operations o=operations(s);Symbol emb=require_map_embeddable(s),radius=require_map_radius_two(s),kernel=require_map_ring_kernel(s);
 return E(IMP(A(emb,R(X),R(Y)),A(radius,R(X),A(kernel,R(X),R(Y)))));
}
#define PRE_FIELD(fn,get) \
static Symbol fn(DefinitionState*s) { \
 Operations o=operations(s);Symbol pre=require_map_preembedding(s),field=get(s); \
 return E(IMP(A(pre,R(X),R(Y)),A(field,R(X),R(Y)))); \
}
PRE_FIELD(embedding_typed,require_map_preembedding_typed)
PRE_FIELD(embedding_faces,require_map_preembedding_faces)
PRE_FIELD(embedding_pre_arities,require_map_preembedding_arities)
PRE_FIELD(embedding_cover,require_map_preembedding_cover)
PRE_FIELD(embedding_connected,require_map_preembedding_connected)
static Symbol embedding_occurs_patch(DefinitionState*s) {
 Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),emb=require_map_embeddable(s);
 return E(IMP(A(occurs,R(X),R(Y)),A(emb,V0,V1)));
}
static Symbol embedding_occurs_pre(DefinitionState*s) {
 Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),pre=require_map_preembedding(s),kernel=require_map_ring_kernel(s);
 return E(IMP(A(occurs,R(X),R(Y)),A(pre,PAIR(V0,PAIR(P0(R(Y)),A(kernel,V0,V1))),P1(R(Y)))));
}
static Symbol map_ring_kernel_face_closed(DefinitionState *s){
  Operations o=operations(s);Symbol kernel=require_map_ring_kernel(s),darts=require_map_darts(s),
    face=require_map_face(s),closed=require_closed_under(s);
  const DefinitionExpr *m=R(X),*k=A(kernel,m,R(Y));
  return E(AND(SUBSET(k,U(darts,m)),A(closed,k,U(face,m))));
}
static Symbol map_ring_kernel_face_contained(DefinitionState *s){
  Operations o=operations(s);Symbol kernel=require_map_ring_kernel(s),face=require_map_face_orbit(s);
  const DefinitionExpr *k=A(kernel,V0,V1),*x=R(Y);
  return E(IMP(IN(x,k),SUBSET(A(face,V0,x),k)));
}
/* X=((source,ring),(ambient,h)). */
static Symbol embedding_occurs_face_image(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    orbit=require_map_face_orbit(s),at=require_graph_apply(s),image=definition_symbol(s,"set.Image");
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*x=R(Y),*allowed=A(kernel,m,r);
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),IN(x,allowed));
  return E(IMP(guard,EQ(A(image,A(orbit,m,x),A(at,L(h),B)),A(orbit,a,A(at,h,x)))));
}
/* Y is the pair of candidate darts in a single kernel face. */
static Symbol embedding_occurs_face_injective(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    orbit=require_map_face_orbit(s),at=require_graph_apply(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*h=P1(V1),*x=P0(R(Y)),*y=P1(R(Y)),*allowed=A(kernel,m,r);
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(IN(x,allowed),AND(IN(y,A(orbit,m,x)),EQ(A(at,h,x),A(at,h,y)))));
  return E(IMP(guard,EQ(x,y)));
}
/* X=((source,ring),(ambient,h)), Y is the departing node dart. */
static Symbol embedding_occurs_central_triangle(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    minimal=require_map_minimal_counterexample(s),node=require_map_node(s),at=require_graph_apply(s),central=require_map_edge_central(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*x=R(Y),*allowed=A(kernel,m,r);
  const DefinitionExpr *N=U(node,m),*y=A(at,N,x),*z=A(at,N,y),*c=A(central,PAIR(m,a),h);
  const DefinitionExpr *inside=AND(IN(x,allowed),AND(IN(y,allowed),IN(z,allowed)));
  const DefinitionExpr *known=AND(IN(y,c),IN(z,c));
  return E(IMP(AND(A(occurs,V0,V1),AND(U(minimal,a),AND(inside,known))),IN(x,c)));
}
/* For X=((source,ring),(ambient,h)), Y lies in the source kernel. */
static Symbol embedding_occurs_central_cover(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    orbit=require_map_face_orbit(s),central=require_map_edge_central(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*k=A(kernel,m,r),*c=A(central,PAIR(m,a),h);
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),IN(R(Y),k));
  return E(IMP(guard,EX(AND(IN(B,L(k)),AND(IN(B,L(c)),EQ(A(orbit,L(m),B),A(orbit,L(m),L(R(Y)))))))));
}
/* Compare a departure dart and its edge mate. */
static Symbol embedding_occurs_central_edge(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),
    edge=require_map_edge(s),at=require_graph_apply(s),central=require_map_edge_central(s),darts=require_map_darts(s);
  const DefinitionExpr *m=P0(V0),*a=P0(V1),*h=P1(V1),*x=R(Y),*ex=A(at,U(edge,m),x),*c=A(central,PAIR(m,a),h);
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(U(minimal,a),IN(x,U(darts,m))));
  return E(IMP(guard,EQ(IN(ex,c),IN(x,c))));
}
/* Y=(start,terminal target face). The edge mate of start lies in the kernel. */
static Symbol embedding_occurs_central_walk(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    orbit=require_map_face_orbit(s),central=require_map_edge_central(s),darts=require_map_darts(s),edge=require_map_edge(s),
    at=require_graph_apply(s),path=require_map_rlink_path(s),typed=require_is_list(s),len=require_list_length(s),
    range=require_function_image(s),norm=require_to_list(s),last=require_list_last_or(s),meet=require_intersection(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*k=A(kernel,m,r),*c=A(central,PAIR(m,a),h);
  const DefinitionExpr *start=P0(R(Y)),*end=P1(R(Y));
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(IN(start,U(darts,m)),AND(IN(A(at,U(edge,m),start),k),IN(end,k))));
  const DefinitionExpr *links=A(path,L(m),PAIR(L(start),B)),*cover=SUBSET(U(range,U(norm,B)),L(A(meet,k,c)));
  const DefinitionExpr *ends=EQ(A(orbit,L(m),A(last,B,ZERO)),A(orbit,L(m),L(end)));
  return E(IMP(guard,EX(AND(U(typed,B),AND(IN(ZERO,U(len,B)),AND(links,AND(cover,ends)))))));
}
/* Start at Y. Both it and its edge mate are in the kernel. */
static Symbol embedding_occurs_central_cycle(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    central=require_map_edge_central(s),edge=require_map_edge(s),at=require_graph_apply(s),cons=require_list_cons(s),
    range=require_function_image(s),norm=require_to_list(s),meet=require_intersection(s),simple=require_map_simple_rlink_ring(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*k=A(kernel,m,r),*x=R(Y),*c=A(central,PAIR(m,a),h);
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(IN(x,k),IN(A(at,U(edge,m),x),k)));
  const DefinitionExpr *ring=A(simple,L(m),A(cons,L(x),B)),*tails=SUBSET(U(range,U(norm,B)),L(A(meet,k,c)));
  return E(IMP(guard,EX(AND(ring,tails))));
}
/* Y=(exceptional head,central tail). */
static Symbol embedding_occurs_exceptional_proper(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    central=require_map_edge_central(s),at=require_graph_apply(s),edge=require_map_edge(s),minimal=require_map_minimal_counterexample(s),
    cons=require_list_cons(s),range=require_function_image(s),norm=require_to_list(s),meet=require_intersection(s),
    simple=require_map_simple_rlink_ring(s),proper=require_map_proper_ring(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*k=A(kernel,m,r),*c=A(central,PAIR(m,a),h);
  const DefinitionExpr *x=P0(R(Y)),*p=P1(R(Y)),*w=A(cons,x,p),*rim=U(range,U(norm,w));
  const DefinitionExpr *tail=SUBSET(U(range,U(norm,p)),A(meet,k,c)),*ex=A(at,U(edge,m),x);
  const DefinitionExpr *exception=AND(IN(x,k),AND(NOT(IN(x,c)),AND(A(simple,m,w),tail)));
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(U(minimal,a),exception));
  return E(IMP(guard,AND(A(proper,m,w),AND(SUBSET(rim,k),NOT(IN(ex,rim))))));
}
/* Y starts at an internal kernel edge that fails its edge equation. */
static Symbol embedding_occurs_oriented_exception(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    central=require_map_edge_central(s),at=require_graph_apply(s),edge=require_map_edge(s),minimal=require_map_minimal_counterexample(s),
    range=require_function_image(s),norm=require_to_list(s),simple=require_map_simple_rlink_ring(s),disk=require_map_disk_node_region(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*k=A(kernel,m,r),*c=A(central,PAIR(m,a),h);
  const DefinitionExpr *x=R(Y),*ex=A(at,U(edge,m),x);
  const DefinitionExpr *point=P0(B),*word=P1(B),*rim=U(range,U(norm,word));
  const DefinitionExpr *remaining=AI(AND(IN(B,L(rim)),NOT(EQ(B,L(point)))),IN(B,L(L(c))));
  const DefinitionExpr *inside=SUBSET(A(disk,L(m),word),L(k));
  const DefinitionExpr *loop=AND(A(simple,L(m),word),AND(IN(point,rim),AND(NOT(IN(point,L(c))),AND(remaining,inside))));
  const DefinitionExpr *bad=AND(IN(x,k),AND(IN(ex,k),NOT(IN(x,c))));
  return E(IMP(AND(A(occurs,V0,V1),AND(U(minimal,a),bad)),EX(loop)));
}
static Symbol embedding_occurs_rooted_exception(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    central=require_map_edge_central(s),at=require_graph_apply(s),edge=require_map_edge(s),minimal=require_map_minimal_counterexample(s),
    range=require_function_image(s),norm=require_to_list(s),simple=require_map_simple_rlink_ring(s),disk=require_map_disk_node_region(s),
    cons=require_list_cons(s),typed=require_is_list(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*k=A(kernel,m,r),*c=A(central,PAIR(m,a),h);
  const DefinitionExpr *x=R(Y),*ex=A(at,U(edge,m),x);
  const DefinitionExpr *head=P0(B),*tail=P1(B),*word=A(cons,head,tail),*rim=U(range,U(norm,tail));
  const DefinitionExpr *inside=SUBSET(A(disk,L(m),word),L(k));
  const DefinitionExpr *loop=AND(U(typed,tail),AND(A(simple,L(m),word),AND(NOT(IN(head,L(c))),AND(SUBSET(rim,L(c)),inside))));
  const DefinitionExpr *bad=AND(IN(x,k),AND(IN(ex,k),NOT(IN(x,c))));
  return E(IMP(AND(A(occurs,V0,V1),AND(U(minimal,a),bad)),EX(loop)));
}
/* Y=(head,tail) of a simple rlink ring with its node disk in the kernel. */
static Symbol embedding_occurs_splice_data(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    at=require_graph_apply(s),edge=require_map_edge(s),range=require_function_image(s),norm=require_to_list(s),
    simple=require_map_simple_rlink_ring(s),disk=require_map_disk_node_region(s),node=require_map_node(s),
    cons=require_list_cons(s),snoc=require_list_snoc(s),typed=require_is_list(s),path=require_list_path(s),
    map=require_list_map(s),face=require_map_face_orbit(s),inj=require_injective_function(s),link=require_map_rlink(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*k=A(kernel,m,r),*x=P0(R(Y)),*p=P1(R(Y)),*w=A(cons,x,p);
  const DefinitionExpr *u=A(at,U(node,m),x),*v=A(at,U(node,m),u),*t=A(at,U(edge,m),u),*tail=A(snoc,p,t);
  const DefinitionExpr *moved=EQ(A(face,m,t),A(face,m,x)),*classes=A(map,tail,A(face,L(m),B));
  const DefinitionExpr *darts=AND(IN(x,k),AND(IN(u,k),IN(v,k))),*inside=SUBSET(U(range,U(norm,tail)),k);
  const DefinitionExpr *walk=A(path,A(cons,x,tail),A(link,L(m),B));
  const DefinitionExpr *word=AND(U(typed,tail),AND(walk,AND(U(inj,U(norm,classes)),inside)));
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(A(simple,m,w),SUBSET(A(disk,m,w),k)));
  return E(IMP(guard,AND(darts,AND(moved,word))));
}
typedef enum { CHILD_FIRST, CHILD_SECOND_NO_CONTACT, CHILD_SECOND_CONTACT, CHILD_ANY } ChildDescent;
/* Y=(head,tail) of the parent exceptional loop. */
static Symbol embedding_occurs_child(DefinitionState *s,ChildDescent kind){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    central=require_map_edge_central(s),at=require_graph_apply(s),edge=require_map_edge(s),node=require_map_node(s),
    minimal=require_map_minimal_counterexample(s),range=require_function_image(s),norm=require_to_list(s),
    simple=require_map_simple_rlink_ring(s),disk=require_map_disk_node_region(s),cons=require_list_cons(s),
    snoc=require_list_snoc(s),typed=require_is_list(s),face=require_map_face_orbit(s),card=require_nat_cardinality(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*k=A(kernel,m,r),*c=A(central,PAIR(m,a),h);
  const DefinitionExpr *x=P0(R(Y)),*p=P1(R(Y)),*w=A(cons,x,p),*P=A(disk,m,w);
  const DefinitionExpr *N=U(node,m),*edges=U(edge,m),*u=A(at,N,x),*v=A(at,N,u),*t=A(at,edges,u),*b=A(at,edges,v);
  const DefinitionExpr *extended=A(snoc,p,t),*lastRange=U(range,U(norm,kind==CHILD_SECOND_CONTACT?p:extended)),*target=A(face,m,b);
  const DefinitionExpr *hit=EA(IN(B,L(lastRange)),EQ(A(face,L(m),B),L(target)));
  const DefinitionExpr *pRange=U(range,U(norm,p));
  const DefinitionExpr *good=kind==CHILD_ANY?AND(NOT(IN(x,c)),U(typed,p)):kind==CHILD_FIRST?AND(NOT(IN(u,c)),U(typed,p)):
    kind==CHILD_SECOND_CONTACT?AND(NOT(IN(v,c)),AND(U(typed,p),hit)):AND(IN(u,c),AND(NOT(IN(v,c)),NOT(hit)));
  const DefinitionExpr *base=AND(A(simple,m,w),AND(SUBSET(pRange,c),AND(SUBSET(P,k),good)));
  const DefinitionExpr *head=P0(B),*tail=P1(B),*child=A(cons,head,tail),*Q=A(disk,L(m),child);
  const DefinitionExpr *smaller=IN(U(card,Q),L(U(card,P))),*inside=SUBSET(Q,L(k)),*all=SUBSET(U(range,U(norm,tail)),L(c));
  const DefinitionExpr *result=AND(U(typed,tail),AND(A(simple,L(m),child),AND(NOT(IN(head,L(c))),AND(all,AND(inside,smaller)))));
  return E(IMP(AND(A(occurs,V0,V1),AND(U(minimal,a),base)),EX(result)));
}
static Symbol embedding_occurs_first_child(DefinitionState *s){return embedding_occurs_child(s,CHILD_FIRST);}
static Symbol embedding_occurs_second_child_nohit(DefinitionState *s){return embedding_occurs_child(s,CHILD_SECOND_NO_CONTACT);}
static Symbol embedding_occurs_second_child_contact(DefinitionState *s){return embedding_occurs_child(s,CHILD_SECOND_CONTACT);}
static Symbol embedding_occurs_exception_descent(DefinitionState *s){return embedding_occurs_child(s,CHILD_ANY);}
/* The occurrence supplies a face morphism and the edge law at central darts.
 * Every edge with both ends in the kernel satisfies the edge law. */
static Symbol embedding_occurs_kernel_edge_preserving(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    at=require_graph_apply(s),edge=require_map_edge(s),minimal=require_map_minimal_counterexample(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*k=A(kernel,m,r),*x=R(Y);
  const DefinitionExpr *ex=A(at,U(edge,m),x),*hx=A(at,h,x);
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(U(minimal,a),AND(IN(x,k),IN(ex,k))));
  return E(IMP(guard,EQ(A(at,h,ex),A(at,U(edge,a),hx))));
}
static Symbol embedding_occurs_kernel_face_step(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),at=require_graph_apply(s),
    face=require_map_face(s),darts=require_map_darts(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*x=R(Y),*hx=A(at,h,x),*fx=A(at,U(face,m),x);
  const DefinitionExpr *result=AND(IN(hx,U(darts,a)),EQ(A(at,h,fx),A(at,U(face,a),hx)));
  return E(IMP(AND(A(occurs,V0,V1),IN(x,A(kernel,m,r))),result));
}
static Symbol kernel_face_predecessor_body(DefinitionState *s,bool occurs_only){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    at=require_graph_apply(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face_orbit(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*x=R(Y),*hx=A(at,h,x),*k=A(kernel,m,r);
  const DefinitionExpr *u=A(at,U(edge,m),A(at,U(node,m),x)),*v=A(at,U(edge,a),A(at,U(node,a),hx));
  const DefinitionExpr *result=AND(IN(u,k),AND(EQ(A(face,m,u),A(face,m,x)),EQ(A(at,h,u),v)));
  if(occurs_only)return E(IMP(AND(A(occurs,V0,V1),IN(x,k)),result));
  Symbol valid=require_is_finite_map(s),typed=require_map_preembedding_typed(s),faces=require_map_preembedding_faces(s);
  const DefinitionExpr *pre=PAIR(m,PAIR(a,k));
  return E(IMP(AND(AND(U(valid,m),U(valid,a)),AND(AND(A(typed,pre,h),A(faces,pre,h)),IN(x,k))),result));
}
static Symbol embedding_occurs_kernel_face_predecessor(DefinitionState *s){return kernel_face_predecessor_body(s,true);}
static Symbol embedding_kernel_face_predecessor(DefinitionState *s){return kernel_face_predecessor_body(s,false);}
static Symbol map_ring_kernel_node_cubic(DefinitionState *s){
  Operations o=operations(s);Symbol kernel=require_map_ring_kernel(s),quasi=require_map_quasicubic(s),
    n=require_map_node(s),at=require_graph_apply(s);
  const DefinitionExpr *node=U(n,V0),*x=R(Y),*third=A(at,node,A(at,node,A(at,node,x)));
  return E(IMP(AND(A(quasi,V0,V1),IN(x,A(kernel,V0,V1))),EQ(third,x)));
}
/* X=(source,(ambient,region)), Y=(graph,dart). Only typing is needed. */
static Symbol embedding_central_edge_typed(DefinitionState *s){
  Operations o=operations(s);Symbol plain=require_map_plain(s),typed=require_map_preembedding_typed(s),
    central=require_map_edge_central(s),darts=require_map_darts(s),at=require_graph_apply(s),edge=require_map_edge(s);
  const DefinitionExpr *m=V0,*a=P0(V1),*h=P0(R(Y)),*x=P1(R(Y));
  const DefinitionExpr *C=A(central,PAIR(m,a),h),*ex=A(at,U(edge,m),x);
  const DefinitionExpr *premise=AND(AND(U(plain,m),U(plain,a)),AND(A(typed,R(X),h),IN(x,U(darts,m))));
  return E(IMP(premise,EQ(IN(x,C),IN(ex,C))));
}
static Symbol embedding_central_carrier(DefinitionState *s){
  Operations o=operations(s);Symbol central=require_map_edge_central(s),darts=require_map_darts(s);
  return E(SUBSET(A(central,R(X),R(Y)),U(darts,V0)));
}
static Symbol embedding_occurs_lift_face_dart(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    face=require_map_face_orbit(s),at=require_graph_apply(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*x=P0(R(Y)),*y=P1(R(Y)),*k=A(kernel,m,r);
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(IN(x,k),IN(y,A(face,a,A(at,h,x)))));
  const DefinitionExpr *result=EA(IN(B,L(A(face,m,x))),AND(IN(B,L(k)),EQ(A(at,L(h),B),L(y))));
  return E(IMP(guard,result));
}
static Symbol embedding_occurs_kernel_rlink(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    at=require_graph_apply(s),edge=require_map_edge(s),minimal=require_map_minimal_counterexample(s),link=require_map_rlink(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*k=A(kernel,m,r),*x=P0(R(Y)),*y=P1(R(Y));
  const DefinitionExpr *inside=AND(IN(x,k),AND(IN(y,k),A(link,m,PAIR(x,y))));
  const DefinitionExpr *result=AND(IN(A(at,U(edge,m),x),k),A(link,a,PAIR(A(at,h,x),A(at,h,y))));
  return E(IMP(AND(A(occurs,V0,V1),AND(U(minimal,a),inside)),result));
}
static Symbol embedding_occurs_kernel_path_image(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),at=require_graph_apply(s),
    minimal=require_map_minimal_counterexample(s),link=require_map_rlink(s),map=require_list_map(s),normal=require_to_list(s),
    range=require_function_image(s),path=require_list_path(s),darts=require_map_darts(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*k=A(kernel,m,r),*w=R(Y);
  const DefinitionExpr *mapped=A(map,w,A(at,L(h),B)),*walk=A(path,w,A(link,L(m),B));
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(U(minimal,a),AND(SUBSET(U(range,U(normal,w)),k),walk)));
  const DefinitionExpr *result=AND(SUBSET(U(range,U(normal,mapped)),U(darts,a)),A(path,mapped,A(link,L(a),B)));
  return E(IMP(guard,result));
}
static Symbol embedding_occurs_hom_ring_intro(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),hom=require_map_occurrence_hom_ring(s),
    kernel=require_map_ring_kernel(s),at=require_graph_apply(s),minimal=require_map_minimal_counterexample(s),
    link=require_map_rlink(s),path=require_list_path(s),map=require_list_map(s),normal=require_to_list(s),range=require_function_image(s),
    face=require_map_face_orbit(s),cons=require_list_cons(s),inj=require_injective_function(s),last=require_list_last_or(s),typed=require_is_list(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*x=P0(R(Y)),*p=P1(R(Y)),*w=A(cons,x,p);
  const DefinitionExpr *image=A(map,w,A(at,L(h),B)),*classes=A(map,image,A(face,L(a),B));
  const DefinitionExpr *walk=A(path,w,A(link,L(m),B)),*cover=SUBSET(U(range,U(normal,w)),A(kernel,m,r));
  const DefinitionExpr *closed=A(link,a,PAIR(A(at,h,A(last,p,x)),A(at,h,x)));
  const DefinitionExpr *pathData=AND(U(typed,p),AND(cover,AND(walk,AND(U(inj,U(normal,classes)),closed))));
  return E(IMP(AND(A(occurs,V0,V1),AND(U(minimal,a),pathData)),A(hom,R(X),R(Y))));
}
static Symbol embedding_occurs_hom_ring_proper(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),hom=require_map_occurrence_hom_ring(s),
    at=require_graph_apply(s),minimal=require_map_minimal_counterexample(s),proper=require_map_proper_ring(s),
    link=require_map_rlink(s),last=require_list_last_or(s),map=require_list_map(s),cons=require_list_cons(s);
  const DefinitionExpr *m=P0(V0),*a=P0(V1),*h=P1(V1),*x=P0(R(Y)),*p=P1(R(Y)),*w=A(cons,x,p);
  const DefinitionExpr *image=A(map,w,A(at,L(h),B)),*closed=A(link,m,PAIR(A(last,p,x),x));
  return E(IMP(AND(A(occurs,V0,V1),AND(U(minimal,a),AND(A(hom,R(X),R(Y)),NOT(closed)))),A(proper,a,image)));
}
/* X=(ambient,h), Y=source word. */
static Symbol embedding_hom_face_labels(DefinitionState *s){
  Operations o=operations(s);Symbol face=require_map_face_orbit(s),at=require_graph_apply(s),map=require_list_map(s);
  const DefinitionExpr *a=V0,*h=V1,*w=R(Y),*value=A(at,L(h),B);
  return E(EQ(A(map,A(map,w,value),A(face,L(a),B)),A(map,w,A(face,L(a),value))));
}
static Symbol embedding_occurs_mirror_kernel_word_image(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),at=require_graph_apply(s),
    minimal=require_map_minimal_counterexample(s),mirror=require_map_mirror_ring(s),map=require_list_map(s),
    normal=require_to_list(s),range=require_function_image(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*w=R(Y),*k=A(kernel,m,r),*q=A(mirror,m,w);
  const DefinitionExpr *body=A(at,L(h),B),*left=A(map,q,body),*right=A(mirror,a,A(map,w,body));
  const DefinitionExpr *support=AND(SUBSET(U(range,U(normal,w)),k),SUBSET(U(range,U(normal,q)),k));
  return E(IMP(AND(A(occurs,V0,V1),AND(U(minimal,a),support)),EQ(left,right)));
}
static Symbol embedding_occurs_hom_ring_closing_image(DefinitionState *s){
  Operations o=operations(s);Symbol hom=require_map_occurrence_hom_ring(s),at=require_graph_apply(s),
    last=require_list_last_or(s),link=require_map_rlink(s);
  const DefinitionExpr *a=P0(V1),*h=P1(V1),*x=P0(R(Y)),*p=P1(R(Y));
  const DefinitionExpr *close=A(link,a,PAIR(A(at,h,A(last,p,x)),A(at,h,x)));
  return E(IMP(A(hom,R(X),R(Y)),close));
}
static Symbol embedding_occurs_kernel_path_prefix_mates(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    minimal=require_map_minimal_counterexample(s),mirror=require_map_mirror_ring(s),snoc=require_list_snoc(s),
    normal=require_to_list(s),range=require_function_image(s),path=require_list_path(s),link=require_map_rlink(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*p=P0(R(Y)),*z=P1(R(Y)),*w=A(snoc,p,z),*k=A(kernel,m,r);
  const DefinitionExpr *base=AND(SUBSET(U(range,U(normal,w)),k),A(path,w,A(link,L(m),B)));
  const DefinitionExpr *result=AND(SUBSET(U(range,U(normal,p)),k),SUBSET(U(range,U(normal,A(mirror,m,p))),k));
  return E(IMP(AND(A(occurs,V0,V1),AND(U(minimal,a),base)),result));
}
static Symbol embedding_occurs_hom_ring_reverse(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),hom=require_map_occurrence_hom_ring(s),
    minimal=require_map_minimal_counterexample(s),at=require_graph_apply(s),link=require_map_rlink(s),
    cons=require_list_cons(s),last=require_list_last_or(s),mirror=require_map_mirror_ring(s),rotate=require_list_rotate_once(s),
    map=require_list_map(s),len=require_list_length(s),exists=definition_symbol(s,"quant.Exists");
  const DefinitionExpr *m=P0(V0),*a=P0(V1),*h=P1(V1),*x=P0(R(Y)),*p=P1(R(Y)),*w=A(cons,x,p);
  const DefinitionExpr *body=A(at,L(h),B),*old=A(map,w,body),*closing=A(link,m,PAIR(A(last,p,x),x));
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(U(minimal,a),AND(A(hom,R(X),R(Y)),NOT(closing))));
  const DefinitionExpr *u=P0(B),*q=P1(B),*nw=A(cons,u,q),*closed=A(link,L(m),PAIR(A(last,q,u),u));
  const DefinitionExpr *image=A(map,nw,A(at,L(L(h)),B)),*target=U(rotate,A(mirror,a,old));
  const DefinitionExpr *result=AND(A(hom,L(R(X)),B),AND(NOT(closed),AND(EQ(image,L(target)),EQ(U(len,nw),L(U(len,w))))));
  return E(IMP(guard,U(exists,result)));
}
static Symbol embedding_occurs_short_hom_ring_side(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),hom=require_map_occurrence_hom_ring(s),
    minimal=require_map_minimal_counterexample(s),at=require_graph_apply(s),link=require_map_rlink(s),
    cons=require_list_cons(s),last=require_list_last_or(s),map=require_list_map(s),len=require_list_length(s),
    inside=require_map_disk_face_interior(s),face=require_map_face_orbit(s),exists=definition_symbol(s,"quant.Exists");
  Symbol five=four_color_replacement_ordinal(s,5),six=four_color_replacement_ordinal(s,6);
  const DefinitionExpr *m=P0(V0),*a=P0(V1),*h=P1(V1),*x=P0(R(Y)),*p=P1(R(Y)),*w=A(cons,x,p);
  const DefinitionExpr *no=NOT(A(link,m,PAIR(A(last,p,x),x)));
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(U(minimal,a),AND(A(hom,R(X),R(Y)),AND(no,IN(U(len,w),R(six))))));
  const DefinitionExpr *u=P0(B),*q=P1(B),*word=A(cons,u,q),*image=A(map,word,A(at,L(L(h)),B));
  const DefinitionExpr *closed=A(link,L(m),PAIR(A(last,q,u),u)),*area=A(inside,L(a),image);
  const DefinitionExpr *empty=EQ(area,ZERO),*one=EX(EQ(L(area),A(face,L(L(a)),B)));
  const DefinitionExpr *shape=OR(empty,AND(EQ(U(len,word),L(R(five))),one));
  return E(IMP(guard,U(exists,AND(A(hom,L(R(X)),B),AND(NOT(closed),shape)))));
}
static Symbol embedding_occurs_empty_hom_ring_contact(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),hom=require_map_occurrence_hom_ring(s),
    minimal=require_map_minimal_counterexample(s),at=require_graph_apply(s),link=require_map_rlink(s),cons=require_list_cons(s),
    last=require_list_last_or(s),map=require_list_map(s),inside=require_map_disk_face_interior(s),face=require_map_face_orbit(s),
    node=require_map_node(s),norm=require_to_list(s),range=require_function_image(s);
  const DefinitionExpr *m=P0(V0),*a=P0(V1),*h=P1(V1),*x=P0(R(Y)),*p=P1(R(Y)),*w=A(cons,x,p),*y=A(last,p,x);
  const DefinitionExpr *word=A(map,w,A(at,L(h),B)),*area=A(inside,a,word),*no=NOT(A(link,m,PAIR(y,x)));
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(U(minimal,a),AND(A(hom,R(X),R(Y)),AND(no,EQ(area,ZERO)))));
  const DefinitionExpr *corn=A(at,U(node,a),A(at,h,y)),*rim=U(range,U(norm,w)),*hz=A(at,L(h),B);
  const DefinitionExpr *labels=EQ(A(face,L(a),hz),L(A(face,a,corn)));
  const DefinitionExpr *distinct=AND(NOT(EQ(B,L(x))),NOT(EQ(B,L(y))));
  return E(IMP(guard,EA(IN(B,L(rim)),AND(labels,distinct))));
}
/* X=(occurrence,hom root), Y=(departure,destination). */
static Symbol embedding_occurs_hom_ring_reflect_link(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),hom=require_map_occurrence_hom_ring(s),
    minimal=require_map_minimal_counterexample(s),at=require_graph_apply(s),link=require_map_rlink(s),
    cons=require_list_cons(s),last=require_list_last_or(s),norm=require_to_list(s),range=require_function_image(s);
  const DefinitionExpr *c=V0,*root=V1,*source=P0(c),*ambient=P1(c),*m=P0(source),*a=P0(ambient),*h=P1(ambient);
  const DefinitionExpr *x=P0(root),*p=P1(root),*w=A(cons,x,p),*rim=U(range,U(norm,w)),*end=A(last,p,x);
  const DefinitionExpr *u=P0(R(Y)),*v=P1(R(Y)),*ambientLink=A(link,a,PAIR(A(at,h,u),A(at,h,v)));
  const DefinitionExpr *points=AND(IN(u,rim),AND(IN(v,rim),AND(NOT(EQ(u,end)),ambientLink)));
  const DefinitionExpr *guard=AND(A(occurs,source,ambient),AND(U(minimal,a),AND(A(hom,c,root),points)));
  return E(IMP(guard,A(link,m,PAIR(u,v))));
}
static Symbol embedding_occurs_empty_hom_ring_child(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),hom=require_map_occurrence_hom_ring(s),
    minimal=require_map_minimal_counterexample(s),at=require_graph_apply(s),link=require_map_rlink(s),cons=require_list_cons(s),
    last=require_list_last_or(s),map=require_list_map(s),inside=require_map_disk_face_interior(s),len=require_list_length(s),
    exists=definition_symbol(s,"quant.Exists");
  const DefinitionExpr *m=P0(V0),*a=P0(V1),*h=P1(V1),*x=P0(R(Y)),*p=P1(R(Y)),*w=A(cons,x,p),*y=A(last,p,x);
  const DefinitionExpr *image=A(map,w,A(at,L(h),B)),*area=A(inside,a,image),*no=NOT(A(link,m,PAIR(y,x)));
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(U(minimal,a),AND(A(hom,R(X),R(Y)),AND(no,EQ(area,ZERO)))));
  const DefinitionExpr *u=P0(B),*q=P1(B),*child=A(cons,u,q),*closed=A(link,L(m),PAIR(A(last,q,u),u));
  const DefinitionExpr *mapped=A(map,child,A(at,L(L(h)),B)),*empty=EQ(A(inside,L(a),mapped),ZERO);
  const DefinitionExpr *out=AND(A(hom,L(R(X)),B),AND(NOT(closed),AND(empty,IN(U(len,child),L(U(len,w))))));
  return E(IMP(guard,U(exists,out)));
}
static Symbol embedding_occurs_empty_hom_ring_close(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),hom=require_map_occurrence_hom_ring(s),
    minimal=require_map_minimal_counterexample(s),at=require_graph_apply(s),link=require_map_rlink(s),cons=require_list_cons(s),
    last=require_list_last_or(s),map=require_list_map(s),inside=require_map_disk_face_interior(s);
  const DefinitionExpr *m=P0(V0),*a=P0(V1),*h=P1(V1),*x=P0(R(Y)),*p=P1(R(Y)),*w=A(cons,x,p),*y=A(last,p,x);
  const DefinitionExpr *image=A(map,w,A(at,L(h),B)),*empty=EQ(A(inside,a,image),ZERO);
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(U(minimal,a),AND(A(hom,R(X),R(Y)),empty)));
  return E(IMP(guard,A(link,m,PAIR(y,x))));
}
static Symbol embedding_occurs_spoke_link(DefinitionState *s,bool closing){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    minimal=require_map_minimal_counterexample(s),at=require_graph_apply(s),link=require_map_rlink(s),
    face=require_map_face(s),edge=require_map_edge(s),node=require_map_node(s),orbit=require_map_face_orbit(s);
  const DefinitionExpr *m=P0(V0),*a=P0(V1),*h=P1(V1),*k=A(kernel,m,P1(V0)),*x=P0(R(Y)),*y=P1(R(Y));
  const DefinitionExpr *linker=A(link,m,PAIR(x,y)),*back=A(link,m,PAIR(y,x)),*F=U(face,m),*G=U(face,a);
  const DefinitionExpr *hx=A(at,h,x),*hy=A(at,h,y),*E1=U(edge,a);
  const DefinitionExpr *nx=A(at,U(node,m),x),*ny=A(at,U(node,m),y),*same=EQ(A(orbit,m,nx),A(orbit,m,ny));
  const DefinitionExpr *ffex=A(at,F,A(at,F,A(at,U(edge,m),x)));
  const DefinitionExpr *ffehx=A(at,G,A(at,G,A(at,E1,hx))),*ffehy=A(at,G,A(at,G,A(at,E1,hy)));
  const DefinitionExpr *data=closing?AND(same,AND(IN(nx,k),EQ(hx,ffehy))):AND(linker,EQ(hy,ffehx));
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(U(minimal,a),AND(IN(x,k),AND(IN(y,k),data))));
  return E(IMP(guard,closing?back:AND(EQ(y,ffex),same)));
}
static Symbol embedding_occurs_spoke_link_lift(DefinitionState *s){return embedding_occurs_spoke_link(s,false);}
static Symbol embedding_occurs_spoke_link_close(DefinitionState *s){return embedding_occurs_spoke_link(s,true);}
/* Y=(hom root, center dart of its image). */
static Symbol embedding_occurs_pentagon_hom_ring_close(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),hom=require_map_occurrence_hom_ring(s),
    minimal=require_map_minimal_counterexample(s),at=require_graph_apply(s),link=require_map_rlink(s),cons=require_list_cons(s),
    last=require_list_last_or(s),map=require_list_map(s),inside=require_map_disk_face_interior(s),len=require_list_length(s),
    face=require_map_face_orbit(s),darts=require_map_darts(s),five=four_color_replacement_ordinal(s,5);
  const DefinitionExpr *m=P0(V0),*a=P0(V1),*h=P1(V1),*root=P0(R(Y)),*u=P1(R(Y));
  const DefinitionExpr *x=P0(root),*p=P1(root),*w=A(cons,x,p),*image=A(map,w,A(at,L(h),B));
  const DefinitionExpr *site=AND(IN(u,U(darts,a)),EQ(A(inside,a,image),A(face,a,u)));
  const DefinitionExpr *data=AND(A(hom,R(X),root),AND(EQ(U(len,w),R(five)),site));
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(U(minimal,a),data));
  return E(IMP(guard,A(link,m,PAIR(A(last,p,x),x))));
}
static Symbol embedding_occurs_short_hom_ring_close(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),hom=require_map_occurrence_hom_ring(s),
    minimal=require_map_minimal_counterexample(s),link=require_map_rlink(s),cons=require_list_cons(s),
    last=require_list_last_or(s),len=require_list_length(s),six=four_color_replacement_ordinal(s,6);
  const DefinitionExpr *m=P0(V0),*a=P0(V1),*x=P0(R(Y)),*p=P1(R(Y)),*w=A(cons,x,p),*y=A(last,p,x);
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(U(minimal,a),AND(A(hom,R(X),R(Y)),IN(U(len,w),R(six)))));
  return E(IMP(guard,A(link,m,PAIR(y,x))));
}
/* X=(source patch,(ambient,h)). Y is (x,y) or ((x,y),tail). */
static Symbol embedding_occurs_kernel_full_statement(DefinitionState *s,bool withPath){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    minimal=require_map_minimal_counterexample(s),at=require_graph_apply(s),edge=require_map_edge(s),
    typed=require_is_list(s),len=require_list_length(s),norm=require_to_list(s),range=require_function_image(s),
    cons=require_list_cons(s),path=require_list_path(s),link=require_map_rlink(s),last=require_list_last_or(s);
  const DefinitionExpr *m=P0(V0),*a=P0(V1),*h=P1(V1),*k=A(kernel,m,P1(V0)),*pts=withPath?P0(R(Y)):R(Y);
  const DefinitionExpr *x=P0(pts),*y=P1(pts),*ex=A(at,U(edge,m),x),*hx=A(at,h,x),*hy=A(at,h,y);
  const DefinitionExpr *image=EQ(A(at,U(edge,a),hx),hy),*holds=EQ(ex,y);
  const DefinitionExpr *core=image;
  if(withPath){
    Symbol six=four_color_replacement_ordinal(s,6);
    const DefinitionExpr *p=P1(R(Y)),*support=SUBSET(U(range,U(norm,p)),k),*walk=A(path,A(cons,ex,p),A(link,L(m),B));
    const DefinitionExpr *rows=AND(U(typed,p),AND(IN(U(len,p),R(six)),AND(support,AND(walk,EQ(A(last,p,ex),y)))));
    core=AND(image,rows);
    return E(IMP(AND(A(occurs,V0,V1),AND(U(minimal,a),AND(IN(x,k),AND(IN(y,k),core)))),holds));
  }
  return E(IMP(AND(A(occurs,V0,V1),AND(U(minimal,a),AND(IN(x,k),AND(IN(y,k),core)))),holds));
}
static Symbol embedding_occurs_kernel_full_path(DefinitionState *s){return embedding_occurs_kernel_full_statement(s,true);}
static Symbol embedding_occurs_kernel_full(DefinitionState *s){return embedding_occurs_kernel_full_statement(s,false);}
static Symbol embedding_occurs_kernel_injective(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),
    minimal=require_map_minimal_counterexample(s),at=require_graph_apply(s);
  const DefinitionExpr *m=P0(V0),*a=P0(V1),*h=P1(V1),*K=A(kernel,m,P1(V0)),*x=P0(R(Y)),*y=P1(R(Y));
  const DefinitionExpr *points=AND(IN(x,K),AND(IN(y,K),EQ(A(at,h,x),A(at,h,y))));
  return E(IMP(AND(A(occurs,V0,V1),AND(U(minimal,a),points)),EQ(x,y)));
}
enum EmbeddingExtensionLaw {EXTENSION_VALUES,EXTENSION_EDGE,EXTENSION_NODE,EXTENSION_INJECTIVE};
static Symbol embedding_occurs_extension_law(DefinitionState *s,enum EmbeddingExtensionLaw law){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),
    K=require_map_ring_kernel(s),disk=require_map_embedding_disk_carrier(s),extend=require_map_embedding_extension(s),
    edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),at=require_graph_apply(s),darts=require_map_darts(s);
  const DefinitionExpr *m=P0(V0),*a=P0(V1),*h=P1(V1),*r=P1(V0),*D=A(disk,m,r),*k=A(K,m,r);
  const DefinitionExpr *x=law==EXTENSION_INJECTIVE?P0(R(Y)):R(Y),*ex=A(at,U(edge,m),x),*nx=A(at,U(node,m),x);
  const DefinitionExpr *h1=A(extend,R(X),x),*E1=U(edge,a),*N1=U(node,a),*F1=U(face,a);
  const DefinitionExpr *base=AND(A(occurs,V0,V1),U(minimal,a));
  if(law==EXTENSION_VALUES){
    const DefinitionExpr *h0=IMP(IN(x,k),EQ(h1,A(at,h,x))),*he=IMP(IN(ex,k),EQ(h1,A(at,E1,A(at,h,ex))));
    const DefinitionExpr *hn=IMP(AND(NOT(IN(x,k)),NOT(IN(ex,k))),EQ(h1,A(at,F1,A(at,E1,A(at,h,nx)))));
    return E(IMP(AND(base,IN(x,D)),AND(IN(h1,U(darts,a)),AND(h0,AND(he,hn)))));
  }
  if(law==EXTENSION_EDGE)return E(IMP(AND(base,AND(IN(x,D),IN(ex,D))),EQ(A(extend,R(X),ex),A(at,E1,h1))));
  if(law==EXTENSION_NODE)return E(IMP(AND(base,IN(x,D)),EQ(A(extend,R(X),nx),A(at,N1,h1))));
  const DefinitionExpr *y=P1(R(Y)),*h2=A(extend,R(X),y);
  return E(IMP(AND(base,AND(IN(x,D),AND(IN(y,D),EQ(h1,h2)))),EQ(x,y)));
}
static Symbol embedding_occurs_extension_values(DefinitionState *s){return embedding_occurs_extension_law(s,EXTENSION_VALUES);}
static Symbol embedding_occurs_extension_edge(DefinitionState *s){return embedding_occurs_extension_law(s,EXTENSION_EDGE);}
static Symbol embedding_occurs_extension_node(DefinitionState *s){return embedding_occurs_extension_law(s,EXTENSION_NODE);}
static Symbol embedding_occurs_extension_injective(DefinitionState *s){return embedding_occurs_extension_law(s,EXTENSION_INJECTIVE);}
static Symbol embedding_occurs_contract_node_relation(DefinitionState *s){
  Operations o=operations(s);
  Symbol occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),
    disk=require_map_embedding_disk_carrier(s),map=require_map_occurrence_disk_injection(s),
    node=require_map_node_orbit(s),at=require_graph_apply(s);
  const DefinitionExpr *m=P0(V0),*a=P0(V1),*base=AND(A(occurs,V0,V1),U(minimal,a)),*Bsrc=A(disk,m,P1(V0));
  const DefinitionExpr *x=P0(R(Y)),*y=P1(R(Y)),*G=U(map,R(X)),*hx=A(at,G,x),*hy=A(at,G,y);
  const DefinitionExpr *guard=AND(base,AND(IN(x,Bsrc),IN(y,Bsrc)));
  return E(IMP(guard,EQ(IN(hy,A(node,a,hx)),IN(y,A(node,m,x)))));
}
static Symbol embedding_occurs_contract_basic(DefinitionState *s){
  Operations o=operations(s);
  Symbol occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),
    sourceContract=require_map_valid_contract(s),contract=require_map_occurrence_contract(s),ends=require_map_contract_darts(s),
    disk=require_map_embedding_disk_carrier(s),inject=require_map_occurrence_disk_injection(s),map=require_list_map(s),
    at=require_graph_apply(s),len=require_list_length(s),img=require_function_image(s),norm=require_to_list(s),
    darts=require_map_darts(s),off=require_map_contract_off_ring(s),sparse=require_map_contract_sparse(s),size=require_contract_size(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*w=R(Y),*dest=A(contract,R(X),w);
  const DefinitionExpr *guard=AND(AND(A(occurs,V0,V1),U(minimal,a)),A(sourceContract,V0,w));
  const DefinitionExpr *source=A(ends,m,w),*target=A(ends,a,dest),*body=A(at,L(R(inject)),B);
  const DefinitionExpr *typed=AND(SUBSET(U(img,U(norm,ZERO)),U(darts,a)),SUBSET(U(img,U(norm,dest)),U(darts,a)));
  const DefinitionExpr *fields=AND(typed,AND(A(off,PAIR(a,ZERO),dest),AND(A(sparse,a,dest),U(size,dest))));
  const DefinitionExpr *mapping=AND(EQ(U(len,dest),U(len,w)),EQ(target,A(map,source,body)));
  return E(IMP(guard,AND(mapping,AND(SUBSET(U(img,source),A(disk,m,r)),fields))));
}
static Symbol embedding_occurs_contract_face(DefinitionState *s,bool reflect){
  Operations o=operations(s);
  Symbol occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),face=require_map_face_orbit(s),
    injection=require_map_occurrence_disk_injection(s),disk=require_map_embedding_disk_carrier(s),
    kernel=require_map_ring_kernel(s),at=require_graph_apply(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=R(injection),*x=P0(R(Y)),*y=P1(R(Y));
  const DefinitionExpr *u=A(at,h,x),*v=A(at,h,y),*b=A(disk,m,r);
  const DefinitionExpr *old=IN(y,A(face,m,x)),*new=IN(v,A(face,a,u));
  const DefinitionExpr *base=AND(A(occurs,V0,V1),U(minimal,a));
  const DefinitionExpr *source=reflect?A(kernel,m,r):b;
  const DefinitionExpr *guard=AND(base,AND(IN(x,source),reflect?IN(y,b):AND(IN(y,b),old)));
  return E(IMP(guard,reflect?EQ(new,old):new));
}
static Symbol embedding_occurs_contract_face_forward(DefinitionState *s){return embedding_occurs_contract_face(s,false);}
static Symbol embedding_occurs_contract_kernel_face(DefinitionState *s){return embedding_occurs_contract_face(s,true);}
static Symbol embedding_occurs_contract_triad(DefinitionState *s){
  Operations o=operations(s);
  Symbol occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),kernel=require_map_ring_kernel(s),
    inj=require_map_occurrence_disk_injection(s),at=require_graph_apply(s),valid=require_map_valid_contract(s),
    mapped=require_map_occurrence_contract(s),ends=require_map_contract_darts(s),triad=require_map_contract_triad(s),darts=require_map_darts(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*cc=P0(R(Y)),*x=P1(R(Y));
  const DefinitionExpr *h=A(at,R(inj),x),*source=A(ends,m,cc),*target=A(ends,a,A(mapped,R(X),cc));
  const DefinitionExpr *base=AND(A(occurs,V0,V1),U(minimal,a));
  const DefinitionExpr *condition=AND(IN(x,A(kernel,m,r)),A(triad,PAIR(m,source),x));
  const DefinitionExpr *guard=AND(base,AND(A(valid,V0,cc),condition));
  return E(IMP(guard,AND(IN(h,U(darts,a)),A(triad,PAIR(a,target),h))));
}
static Symbol embedding_occurs_ambient_valid_contract(DefinitionState *s){
  Operations o=operations(s);
  Symbol occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),
    valid=require_map_valid_contract(s),mapped=require_map_occurrence_contract(s);
  const DefinitionExpr *a=P0(V1),*cc=R(Y),*base=AND(A(occurs,V0,V1),U(minimal,a));
  return E(IMP(AND(base,A(valid,V0,cc)),A(valid,PAIR(a,ZERO),A(mapped,R(X),cc))));
}
static Symbol occurrence_contract_coloring_slice(DefinitionState *s,unsigned kind){
  Operations o=operations(s);
  Symbol occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),
    valid=require_map_valid_contract(s),mapped=require_map_occurrence_contract(s),color=require_map_contract_coloring(s);
  const DefinitionExpr *a=P0(V1),*c=P0(R(Y)),*k=P1(R(Y)),*in=A(mapped,R(X),c);
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(U(minimal,a),AND(A(valid,V0,c),A(color,PAIR(a,in),k))));
  Symbol pull=require_map_occurrence_contract_source_coloring(s);
  if(kind==3){
    Symbol exterior=require_map_occurrence_decoded_exterior(s),boundary=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),
      trace=require_color_trace(s),space=require_trace_space(s),len=require_list_length(s);
    const DefinitionExpr *r=P1(V0),*t=U(trace,A(boundary,r,A(pull,R(X),k)));
    return E(IMP(guard,AND(IN(t,U(exterior,R(X))),IN(t,U(space,U(len,r))))));
  }
  if(kind){
    Symbol patch=require_map_occurrence_patch(s),rm=four_color_patch_require(s,PATCH_REMAINDER_MAP),
      restrictOp=four_color_patch_require(s,PATCH_RESTRICT_REMAINDER),plainColor=require_map_coloring(s);
    const DefinitionExpr *record=U(patch,R(X)),*outside=A(restrictOp,record,k);
    if(kind==1)return E(IMP(guard,A(plainColor,U(rm,record),outside)));
    Symbol compatible=four_color_patch_require(s,PATCH_TRACE_COMPATIBLE);
    return E(IMP(guard,A(compatible,record,PAIR(A(pull,R(X),k),outside))));
  }
  return E(IMP(guard,A(color,PAIR(P0(V0),c),A(pull,R(X),k))));
}
static Symbol occurrence_contract_remainder_coloring(DefinitionState *s){return occurrence_contract_coloring_slice(s,1);}
static Symbol occurrence_contract_source_coloring(DefinitionState *s){return occurrence_contract_coloring_slice(s,0);}
static Symbol occurrence_contract_patch_trace(DefinitionState *s){return occurrence_contract_coloring_slice(s,2);}
static Symbol occurrence_contract_exterior_trace(DefinitionState *s){return occurrence_contract_coloring_slice(s,3);}
static Symbol embedding_occurs_patch_footprint(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),
    disk=require_map_embedding_disk_map(s),rim=require_map_embedding_disk_rim(s),injection=require_map_occurrence_disk_injection(s),
    at=require_graph_apply(s),map=require_list_map(s),norm=require_to_list(s),image=require_function_image(s),
    typed=require_is_list(s),len=require_list_length(s),inj=require_injective_function(s),dom=require_function_domain(s),
    darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),select=require_select(s),closed=require_closed_under(s);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*d=A(disk,m,r),*q=A(rim,m,r),*g=U(injection,R(X));
  const DefinitionExpr *w=A(map,q,A(at,L(g),B)),*v=U(norm,w),*D=U(darts,d),*Q=U(image,U(norm,q));
  const DefinitionExpr *area=U(image,g),*seam=U(image,v),*core=A(select,area,NOT(IN(B,L(seam))));
  const DefinitionExpr *shape=AND(U(typed,w),AND(EQ(U(len,w),U(len,r)),U(inj,v)));
  const DefinitionExpr *graph=AND(U(inj,g),AND(EQ(U(dom,g),D),SUBSET(area,U(darts,a))));
  const DefinitionExpr *bounds=AND(SUBSET(seam,area),AND(A(closed,area,U(node,a)),A(closed,core,U(edge,a))));
  const DefinitionExpr *x=A(at,L(g),B),*ed=A(at,L(U(edge,d)),B),*nd=A(at,L(U(node,d)),B);
  const DefinitionExpr *e=AI(AND(IN(B,L(D)),NOT(IN(B,L(Q)))),EQ(A(at,L(g),ed),A(at,L(U(edge,a)),x)));
  const DefinitionExpr *n=AI(IN(B,L(D)),EQ(A(at,L(g),nd),A(at,L(U(node,a)),x)));
  const DefinitionExpr *base=AND(A(occurs,V0,V1),U(minimal,a));
  return E(IMP(base,AND(shape,AND(graph,AND(bounds,AND(e,n))))));
}
static Symbol embedding_occurs_actual_patch(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),
    patch=require_map_occurrence_patch(s),valid=four_color_patch_require(s,PATCH_VALID);
  return E(IMP(AND(A(occurs,V0,V1),U(minimal,P0(V1))),U(valid,U(patch,R(X)))));
}
static Symbol embedding_occurs_remainder_geometry(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),
    patch=require_map_occurrence_patch(s),valid=require_is_finite_map(s),planar=require_map_planar(s),plain=require_map_plain(s),
    perimeter=require_map_node_perimeter(s),quasi=require_map_quasicubic(s),len=require_list_length(s),typed=require_is_list(s);
  Symbol map=four_color_patch_require(s,PATCH_REMAINDER_MAP),boundary=four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY);
  const DefinitionExpr *p=U(patch,R(X)),*m=U(map,p),*w=U(boundary,p);
  const DefinitionExpr *shape=AND(U(typed,w),EQ(U(len,w),U(len,P1(V0))));
  const DefinitionExpr *geometry=AND(U(plain,m),AND(A(perimeter,m,w),AND(A(quasi,m,w),shape)));
  return E(IMP(AND(A(occurs,V0,V1),U(minimal,P0(V1))),AND(U(valid,m),AND(U(planar,m),geometry))));
}
static Symbol embedding_occurs_exterior_closed(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),
    cotrace=require_map_occurrence_cotrace(s),exterior=require_map_occurrence_decoded_exterior(s),
    closed=require_kempe_closed(s),len=require_list_length(s);
  const DefinitionExpr *n=U(len,P1(V0));
  const DefinitionExpr *families=AND(A(closed,n,U(cotrace,R(X))),A(closed,n,U(exterior,R(X))));
  return E(IMP(AND(A(occurs,V0,V1),U(minimal,P0(V1))),families));
}
static Symbol embedding_occurs_exterior_orientation(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),
    cotrace=require_map_occurrence_cotrace(s),exterior=require_map_occurrence_decoded_exterior(s),
    image=definition_symbol(s,"set.Image"),rev=four_color_patch_require(s,PATCH_REVERSE_LIST),rotate=require_list_rotate_once(s);
  const DefinitionExpr *set=A(image,U(cotrace,R(X)),U(rotate,U(rev,B)));
  return E(IMP(AND(A(occurs,V0,V1),U(minimal,P0(V1))),EQ(set,U(exterior,R(X)))));
}
static Symbol map_perimeter_exterior_seam(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),perimeter=require_map_node_perimeter(s),
    color=require_map_coloring(s),typed=require_is_list(s),back=require_ring_rotate_back(s),mirror=require_map_mirror_ring(s),
    colors=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),
    trace=require_color_trace(s),rotate=require_list_rotate_once(s);
  const DefinitionExpr *m=V0,*r=V1,*k=R(Y),*source=U(trace,A(colors,r,k));
  const DefinitionExpr *cotrace=U(trace,A(colors,U(back,r),k)),*decoded=U(trace,A(colors,A(mirror,m,r),k));
  const DefinitionExpr *guard=AND(AND(U(valid,m),U(plain,m)),AND(A(perimeter,m,r),AND(A(color,m,k),U(typed,r))));
  return E(IMP(guard,AND(EQ(cotrace,U(back,source)),EQ(decoded,U(rotate,U(reverse,cotrace))))));
}
static Symbol embedding_occurs_seam_glue(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),
    exterior=require_map_occurrence_decoded_exterior(s),color=require_map_coloring(s),colorable=require_map_colorable(s),
    trace=require_color_trace(s),boundary=four_color_patch_require(s,PATCH_BOUNDARY_COLORS);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*c=R(Y),*t=U(trace,A(boundary,r,c));
  const DefinitionExpr *base=AND(A(occurs,V0,V1),U(minimal,a));
  return E(IMP(AND(base,AND(A(color,m,c),IN(t,U(exterior,R(X))))),U(colorable,a)));
}
static Symbol map_diagram_coloring_pullback(DefinitionState *s){
  Operations o=operations(s);Symbol labeling=require_map_diagram_labeling(s),pull=require_map_pullback_diagram_coloring(s),
    mapColoring=require_map_coloring(s),coloring=require_four_coloring(s),valid=require_is_finite_map(s),
    sourceTrace=require_color_trace(s),trace=require_diagram_trace(s),colors=four_color_patch_require(s,PATCH_BOUNDARY_COLORS);
  const DefinitionExpr *m=P0(V0),*r=P1(V0),*d=P0(V1),*labels=P1(V1),*k=R(Y),*h=A(pull,PAIR(m,labels),k);
  const DefinitionExpr *guard=AND(U(valid,m),AND(A(labeling,V0,V1),A(coloring,P0(d),k)));
  const DefinitionExpr *property=AND(A(mapColoring,m,h),EQ(U(sourceTrace,A(colors,r,h)),A(trace,d,k)));
  return E(IMP(guard,property));
}
static Symbol embedding_occurs_diagram_good_contradiction(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),
    labels=require_map_diagram_labeling(s),outer=require_map_occurrence_decoded_exterior(s),good=require_diagram_good_at_trace(s);
  const DefinitionExpr *a=P0(V0),*ambient=P1(V0),*d=P0(V1),*t=R(Y);
  const DefinitionExpr *base=AND(A(occurs,a,ambient),U(minimal,P0(ambient)));
  const DefinitionExpr *conditions=AND(A(labels,a,V1),AND(IN(t,U(outer,V0)),A(good,d,t)));
  return E(IMP(AND(base,conditions),ZERO));
}
static Symbol encoding_diagram_labeling(DefinitionState *s){
  Operations o=operations(s);Symbol premise=require_encoding_occurrence_premises(s),labeling=require_map_diagram_labeling(s),
    mapOp=four_color_structure_require(s,SC_MAP),decode=require_diagram_decode(s),names=require_encoding_map_face_names(s);
  Symbol ring=E(P0(R(X))),left=definition_symbol(s,"bool.P0"),right=definition_symbol(s,"bool.P1");
  for(unsigned i=0;i<SC_RING;++i)ring=definition_unary(s,right,ring);
  ring=definition_unary(s,left,ring);
  const DefinitionExpr *code=P0(P1(P1(P1(R(X)))));
  return E(IMP(U(premise,R(X)),A(labeling,PAIR(U(mapOp,V0),R(ring)),PAIR(U(decode,code),U(names,R(X))))));
}
static Symbol encoding_contract_graph_coloring(DefinitionState *s){
  Operations o=operations(s);
  Symbol premise=require_encoding_occurrence_premises(s),mapOp=four_color_structure_require(s,SC_MAP),
    mapped=require_encoding_contract_graph_coloring(s),names=require_encoding_map_face_names(s),
    mapColor=require_map_contract_coloring(s),graphColor=require_graph_contract_coloring(s),
    graph=require_diagram_code_graph(s),cset=four_color_encoding_require(s,AD_CONTRACT_SET),
    darts=require_map_darts(s),at=require_graph_apply(s),clamp=require_to_four_color(s);
  Symbol selected=E(P0(R(X))),left=definition_symbol(s,"bool.P0"),right=definition_symbol(s,"bool.P1");
  for(unsigned i=0;i<SC_CONTRACT;++i)selected=definition_unary(s,right,selected);
  selected=definition_unary(s,left,selected);
  const DefinitionExpr *m=U(mapOp,V0),*payload=P1(P1(P1(R(X)))),*k=A(mapped,R(X),R(Y));
  const DefinitionExpr *guard=AND(U(premise,R(X)),A(mapColor,PAIR(m,R(selected)),R(Y)));
  const DefinitionExpr *decoded=PAIR(U(graph,P0(payload)),U(cset,P1(payload)));
  const DefinitionExpr *eq=EQ(U(clamp,A(at,L(k),A(at,L(U(names,R(X))),B))),U(clamp,A(at,L(R(Y)),B)));
  return E(IMP(guard,AND(A(graphColor,decoded,k),AI(IN(B,L(U(darts,m))),eq))));
}
static Symbol palette_interval_split(DefinitionState *s){
  Operations o=operations(s);
  return E(EQ(R(require_palette_interval(s)),R(require_palette_interval_step(s))));
}
static Symbol sparse_structure_soundness(DefinitionState *s){
  Operations o=operations(s);
  Symbol sparse=four_color_sparse_structure_require(s,SS_CHECK),dense=four_color_structure_require(s,SC_CHECK);
  return E(IMP(U(sparse,R(X)),U(dense,V0)));
}
static Symbol palette_first_key_facts(DefinitionState *s){
  Operations o=operations(s);
  Symbol four=require_four_colors(s),len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),
    color=require_to_four_color(s),nat=require_natural(s),add=require_integer_add(s),key=require_palette_first_key(s);
  const DefinitionExpr *order=V0,*k=V1,*c=R(Y),*word=U(norm,order),*n=U(len,order),*q=A(key,R(X),c);
  const DefinitionExpr *seen=EQ(U(color,A(at,k,A(at,word,q))),c);
  const DefinitionExpr *comes=EQ(U(color,A(at,L(k),A(at,L(word),B))),L(c));
  const DefinitionExpr *least=AI(IN(B,L(n)),IMP(comes,OR(IN(L(q),B),EQ(L(q),B))));
  return E(IMP(IN(c,R(four)),AND(U(nat,q),
    AND(IMP(IN(q,n),seen),AND(IMP(NOT(IN(q,n)),EQ(q,A(add,n,c))),least)))));
}
static Symbol palette_first_key_injective(DefinitionState *s){
  Operations o=operations(s);Symbol four=require_four_colors(s),key=require_palette_first_key(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y));
  return E(IMP(AND(IN(a,R(four)),IN(b,R(four))),IMP(EQ(A(key,R(X),a),A(key,R(X),b)),EQ(a,b))));
}
static Symbol palette_key_rank_order(DefinitionState *s){
  Operations o=operations(s);Symbol four=require_four_colors(s),key=require_palette_first_key(s),rank=require_palette_key_rank(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y));
  const DefinitionExpr *first=IN(A(rank,R(X),a),A(rank,R(X),b)),*second=IN(A(key,R(X),a),A(key,R(X),b));
  return E(IMP(AND(IN(a,R(four)),IN(b,R(four))),EQ(first,second)));
}
static Symbol palette_first_permutation(DefinitionState *s){
  Operations o=operations(s);Symbol four=require_four_colors(s),rank=require_palette_key_rank(s),perm=require_permutation_on(s),
    palette=require_palette_first_permutation(s),at=require_graph_apply(s);
  const DefinitionExpr *p=U(palette,R(X));
  return E(AND(A(perm,R(four),p),AI(IN(B,L(R(four))),EQ(A(at,L(p),B),A(rank,L(R(X)),B)))));
}
static Symbol palette_order_coloring_normal(DefinitionState *s){
  Operations o=operations(s);
  Symbol four=require_four_colors(s),perm=require_permutation_on(s),palette=require_palette_first_permutation(s),
    at=require_graph_apply(s),color=require_to_four_color(s),rename=require_palette_order_coloring(s),
    normal=require_palette_normal(s),norm=require_to_list(s),range=require_function_image(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *order=V1,*p=U(palette,PAIR(order,R(Y))),*out=A(rename,R(X),R(Y));
  const DefinitionExpr *domain=A(join,V0,U(range,U(norm,order)));
  const DefinitionExpr *value=A(at,L(p),U(color,A(at,L(R(Y)),B)));
  const DefinitionExpr *point=AI(IN(B,L(domain)),EQ(U(color,A(at,L(out),B)),value));
  return E(AND(A(perm,R(four),p),AND(A(normal,order,out),point)));
}
static Symbol encoding_occurrence_coloring_witness(DefinitionState *s){
  Operations o=operations(s);
  Symbol premise=require_encoding_occurrence_premises(s),map=four_color_structure_require(s,SC_MAP),
    occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),
    decode=require_diagram_decode(s),graph=require_diagram_code_graph(s),ring=require_diagram_code_ring(s),
    graphColor=require_graph_contract_coloring(s),cset=four_color_encoding_require(s,AD_CONTRACT_SET),
    trace=require_diagram_trace(s),space=require_trace_space(s),len=require_list_length(s),
    outer=require_map_occurrence_decoded_exterior(s);
  Symbol ds=E(P0(V0)),r=ds,p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
  for(unsigned i=0;i<SC_RING;++i)r=definition_unary(s,p1,r);
  r=definition_unary(s,p0,r);
  const DefinitionExpr *data=V0,*ambient=V1,*source=PAIR(U(map,R(ds)),R(r)),*occ=PAIR(source,ambient);
  const DefinitionExpr *payload=P1(P1(P1(data))),*code=P0(payload),*edges=P1(payload);
  const DefinitionExpr *guard=AND(U(premise,data),AND(A(occurs,source,ambient),U(minimal,P0(ambient))));
  const DefinitionExpr *t=A(trace,L(U(decode,code)),B),*basis=PAIR(U(graph,code),U(cset,edges));
  const DefinitionExpr *fields=AND(A(graphColor,L(basis),B),AND(IN(t,L(U(outer,occ))),IN(t,L(U(space,U(len,U(ring,code)))))));
  return E(IMP(guard,EX(fields)));
}
static Symbol encoding_occurrence_code_valid(DefinitionState *s){
  Operations o=operations(s);
  const DefinitionExpr *code=P0(P1(P1(P1(R(X)))));
  return E(IMP(U(require_encoding_occurrence_premises(s),R(X)),U(require_diagram_code_valid(s),code)));
}
static Symbol encoding_occurrence_normalize_candidate(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=require_diagram_code_valid(s),graph=require_diagram_code_graph(s),decode=require_diagram_decode(s),
    ring=require_diagram_code_ring(s),cset=four_color_encoding_require(s,AD_CONTRACT_SET),
    coloring=require_graph_contract_coloring(s),trace=require_diagram_trace(s),space=require_trace_space(s),
    len=require_list_length(s),good=require_diagram_code_good(s),candidates=require_encoding_color_candidates(s);
  const DefinitionExpr *data=V0,*k=V1,*p=P1(P1(P1(data))),*code=P0(p),*edges=U(cset,P1(p));
  const DefinitionExpr *t=A(trace,U(decode,code),k),*n=U(len,U(ring,code)),*basis=PAIR(U(graph,code),edges);
  const DefinitionExpr *guard=AND(U(valid,code),AND(A(coloring,basis,k),AND(IN(t,U(space,n)),NOT(A(good,code,t)))));
  return E(IMP(guard,A(candidates,data,R(Y))));
}
static Symbol encoding_occurs_good_contradiction(DefinitionState *s){
  Operations o=operations(s);Symbol premise=require_encoding_occurrence_premises(s),mapOp=four_color_structure_require(s,SC_MAP),
    occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s),decode=require_diagram_decode(s),
    outer=require_map_occurrence_decoded_exterior(s),good=require_diagram_good_at_trace(s);
  Symbol structure=E(P0(V0)),ring=structure,left=definition_symbol(s,"bool.P0"),right=definition_symbol(s,"bool.P1");
  for(unsigned i=0;i<SC_RING;++i)ring=definition_unary(s,right,ring);
  ring=definition_unary(s,left,ring);
  const DefinitionExpr *data=V0,*map=V1;
  const DefinitionExpr *source=PAIR(U(mapOp,R(structure)),R(ring)),*ambient=PAIR(map,P0(R(Y))),*t=P1(R(Y));
  const DefinitionExpr *diagram=U(decode,P0(P1(P1(P1(data)))));
  const DefinitionExpr *base=AND(A(occurs,source,ambient),U(minimal,map));
  const DefinitionExpr *conditions=AND(IN(t,U(outer,PAIR(source,ambient))),A(good,diagram,t));
  return E(IMP(AND(U(premise,data),AND(base,conditions)),ZERO));
}
static Symbol configuration_exclusion_witness(DefinitionState *s){
  Operations o=operations(s);
  Symbol excluded=require_configuration_excluded(s);
  Symbol exists=four_color_configuration_occurrence_exists_body(s);
  return E(IMP(NOT(U(excluded,R(X))),R(exists)));
}
static Symbol embedding_occurs_kernel_path_collision(DefinitionState *s){
  Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),kernel=require_map_ring_kernel(s),hom=require_map_occurrence_hom_ring(s),
    minimal=require_map_minimal_counterexample(s),at=require_graph_apply(s),face=require_map_face_orbit(s),typed=require_is_list(s),
    link=require_map_rlink(s),path=require_list_path(s),cons=require_list_cons(s),normal=require_to_list(s),range=require_function_image(s),
    lengths=require_list_length(s),last=require_list_last_or(s),map=require_list_map(s),inj=require_injective_function(s),exists=definition_symbol(s,"quant.Exists");
  const DefinitionExpr *m=P0(V0),*a=P0(V1),*h=P1(V1),*start=P0(R(Y)),*p=P1(R(Y)),*k=A(kernel,m,P1(V0)),*n=U(lengths,p);
  const DefinitionExpr *label=A(face,L(a),A(at,L(h),B)),*images=A(map,p,label),*words=A(cons,start,p),*body=A(link,L(m),B);
  const DefinitionExpr *fields=AND(U(typed,p),AND(SUBSET(U(range,U(normal,p)),k),AND(A(path,words,body),NOT(U(inj,U(normal,images))))));
  const DefinitionExpr *guard=AND(A(occurs,V0,V1),AND(U(minimal,a),fields));
  const DefinitionExpr *newPath=A(path,A(cons,L(start),B),A(link,L(L(m)),B)),*newRange=SUBSET(U(range,U(normal,B)),L(k));
  const DefinitionExpr *lastExact=EQ(A(last,B,L(start)),L(A(last,p,start))),*shorter=IN(U(lengths,B),L(n));
  const DefinitionExpr *kept=AND(U(typed,B),AND(newRange,AND(newPath,AND(lastExact,shorter))));
  const DefinitionExpr *x=P0(B),*q=P1(B),*close=A(link,L(m),PAIR(A(last,q,x),x));
  const DefinitionExpr *bad=AND(A(hom,L(R(X)),B),AND(NOT(close),IN(U(lengths,A(cons,x,q)),L(n))));
  return E(IMP(guard,OR(U(exists,kept),U(exists,bad))));
}
/* X=(node,graph), Y=algebra. The domain condition suffices; no
 * transitivity of the graph's full domain is required. */
static Symbol bulk_readback_block(DefinitionState *s) {
 Operations o=operations(s);Symbol range=four_color_bulk_require(s,BT_RANGE),list=four_color_bulk_require(s,BT_LIST),
  read=four_color_bulk_require(s,BT_READ),values=four_color_bulk_require(s,BT_VALUES),len=require_list_length(s),cat=require_list_concat(s);
 const DefinitionExpr *r=U(range,R(X)),*pre=P0(R(Y)),*suf=P1(R(Y));
 return E(IMP(AND(U(definition_symbol(s,"ite.RoundBool"),P0(r)),EQ(U(len,pre),P0(P1(r)))),
  EQ(A(read,R(X),A(cat,pre,A(cat,U(list,R(X)),suf))),U(values,R(X)))));
}
static Symbol bulk_readback(DefinitionState *s) {
 Operations o=operations(s);Symbol list=four_color_bulk_require(s,BT_LIST),read=four_color_bulk_require(s,BT_READ),
  values=four_color_bulk_require(s,BT_VALUES),valid=four_color_bulk_require(s,BT_VALID);
 const DefinitionExpr *lhs=A(read,R(X),U(list,R(X)));
 return E(EQ(lhs,ITE(U(valid,R(X)),U(values,R(X)),lhs)));
}
static Symbol bulk_range_length(DefinitionState *s) {
 Operations o=operations(s);Symbol range=four_color_bulk_require(s,BT_RANGE),list=four_color_bulk_require(s,BT_LIST),
  len=require_list_length(s),add=require_integer_add(s);
 const DefinitionExpr *r=U(range,R(X));
 return E(IMP(U(definition_symbol(s,"ite.RoundBool"),P0(r)),EQ(P1(P1(r)),A(add,P0(P1(r)),U(len,U(list,R(X)))))));
}
static Symbol bulk_list_valid(DefinitionState *s) {
 Symbol list=four_color_bulk_require(s,BT_LIST),valid=require_is_list(s);
 return E(U(valid,U(list,R(X))));
}
static Symbol bulk_fold_default(DefinitionState *s) {
 Operations o=operations(s);Symbol fold=four_color_bulk_fold_require(s),leaf=four_color_bulk_require(s,BT_LEAF),
  fork=four_color_bulk_require(s,BT_FORK),up=require_kuratowski_unpair(s),let=definition_symbol(s,"context.Let");
 const DefinitionExpr *payload=P1(U(up,R(X))),*children=U(up,payload);
 return E(IMP(AND(NOT(EQ(R(X),U(leaf,payload))),NOT(EQ(R(X),A(fork,P0(children),P1(children))))),
  EQ(A(fold,R(X),R(Y)),A(let,R(X),P0(R(Y))))));
}
static Symbol bulk_rule_fork(DefinitionState *s) {
 Operations o=operations(s);Symbol rule=four_color_bulk_rule_require(s),fork=four_color_bulk_require(s,BT_FORK),
  let=definition_symbol(s,"context.Let"),at=require_graph_apply(s);
 const DefinitionExpr *l=P0(V0),*r=P1(V0),*g=V1;
 return E(EQ(A(rule,PAIR(A(fork,l,r),g),R(Y)),A(let,PAIR(A(at,g,l),A(at,g,r)),P1(P1(R(Y))))));
}
static Symbol bulk_fold_fork(DefinitionState *s) {
 Operations o=operations(s);Symbol fold=four_color_bulk_fold_require(s),fork=four_color_bulk_require(s,BT_FORK),let=definition_symbol(s,"context.Let");
 return E(EQ(A(fold,A(fork,V0,V1),R(Y)),A(let,PAIR(A(fold,V0,R(Y)),A(fold,V1,R(Y))),P1(P1(R(Y))))));
}
static Symbol bulk_rule_leaf(DefinitionState *s) {
 Operations o=operations(s);Symbol rule=four_color_bulk_rule_require(s),leaf=four_color_bulk_require(s,BT_LEAF),let=definition_symbol(s,"context.Let");
 return E(EQ(A(rule,PAIR(U(leaf,V0),V1),R(Y)),A(let,V0,P0(P1(R(Y))))));
}
static Symbol bulk_fold_leaf(DefinitionState *s) {
 Operations o=operations(s);Symbol fold=four_color_bulk_fold_require(s),leaf=four_color_bulk_require(s,BT_LEAF),let=definition_symbol(s,"context.Let");
 return E(EQ(A(fold,U(leaf,R(X)),R(Y)),A(let,R(X),P0(P1(R(Y))))));
}
static Symbol bulk_fold_agreement(DefinitionState *s) {
 Operations o=operations(s);Symbol predicate=four_color_bulk_predicate(s),fold=four_color_bulk_fold_require(s),
  tc=require_transitive_closure(s),single=definition_symbol(s,"set.Singleton"),at=require_graph_apply(s);
 return E(IMP(IN(V1,U(tc,U(single,V0))),
  EQ(A(at,CHOOSE(A(predicate,V0,R(Y))),V1),A(fold,V1,R(Y)))));
}
static Symbol bulk_fold_solution(DefinitionState *s) {
 Operations o=operations(s);Symbol predicate=four_color_bulk_predicate(s),rule=four_color_bulk_rule_require(s),
  solution=require_descendant_recursion_solution(s),keep=require_ctx_keep(s),
  comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
 Symbol body=E(A(rule,PAIR(P0(B),P1(B)),A(comp,R(Y),U(keep,R(tail)))));
 return E(A(solution,CHOOSE(R(predicate)),R(body)));
}
static Symbol bulk_fold_valuation(DefinitionState *s) {
 Symbol predicate=four_color_bulk_predicate(s),choose=definition_symbol(s,"quant.Choice"),let=definition_symbol(s,"context.Let");
 return E(A(let,U(choose,R(predicate)),R(predicate)));
}
static Symbol bulk_rule_locality(DefinitionState *s) {
 Operations o=operations(s);Symbol rule=four_color_bulk_rule_require(s),tc=require_transitive_closure(s),
   fun=require_function(s),dom=require_function_domain(s),restriction=require_graph_restrict(s);
 const DefinitionExpr *x=P0(R(X)),*g=P1(R(X)),*d=U(tc,x);
 return E(IMP(AND(U(fun,g),SUBSET(d,U(dom,g))),
   EQ(A(rule,R(X),R(Y)),A(rule,PAIR(x,A(restriction,g,d)),R(Y)))));
}
static Symbol trace_selector(DefinitionState*s,Symbol trace,unsigned e) {
 Operations o=operations(s);Symbol digit=o.one;while(--e)digit=definition_unary(s,require_successor(s),digit);
 return E(AND(NOT(EQ(U(require_list_length(s),R(trace)),ZERO)),EQ(A(require_graph_apply(s),U(require_to_list(s),R(trace)),ZERO),R(digit))));
}
static Symbol trace_selectors(DefinitionState*s) {
 Operations o=operations(s);Symbol result=o.one;
 for(unsigned i=1;i<4;++i)for(unsigned j=i+1;j<4;++j){Symbol a=trace_selector(s,X,i),b=trace_selector(s,X,j);result=E(AND(R(result),EQ(AND(R(a),R(b)),ZERO)));}
 return result;
}
static Symbol observation_conses(DefinitionState*s) {
 Operations o=operations(s);Symbol result=o.one,tail=require_list_tail(s),cons=require_list_cons(s),trace=E(P1(P1(R(Y)))),data=E(P0(R(Y))),guard=E(P0(P1(R(Y))));
 for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)if(b!=a)for(unsigned c=0;c<4;++c)if(c!=a&&c!=b){unsigned d=6-a-b-c,p=a|(b<<2)|(c<<4)|(d<<6);
 for(unsigned k=0;k<4;++k){Symbol branches[3];for(unsigned e=1;e<4;++e)branches[e-1]=E(AND(R(trace_selector(s,trace,e)),A(require_diagram_observation(s,p,k^e),V1,PAIR(R(data),PAIR(R(guard),U(tail,R(trace)))))));
 result=E(AND(R(result),EQ(A(require_diagram_observation(s,p,k),A(cons,V0,V1),R(Y)),AND(AND(R(guard),A(require_diagram_color_test(s,(p>>(2*k))&3),P0(V0),R(data))),OR(R(branches[0]),OR(R(branches[1]),R(branches[2])))))));}}
 return result;
}
static Symbol compatibility_conses(DefinitionState*s) {
 Operations o=operations(s);Symbol result=o.one,tail=require_list_tail(s),cons=require_list_cons(s),trace=E(P1(R(Y))),data=E(P0(R(Y)));
 for(unsigned c=0;c<4;++c){Symbol branches[3];for(unsigned e=1;e<4;++e)branches[e-1]=E(AND(R(trace_selector(s,trace,e)),A(require_diagram_seed_compatibility(s,c^e),V1,PAIR(R(data),U(tail,R(trace))))));
 result=E(AND(R(result),EQ(A(require_diagram_seed_compatibility(s,c),A(cons,V0,V1),R(Y)),AND(NOT(A(require_diagram_neighbor_color(s,c),P1(V0),R(data))),OR(R(branches[0]),OR(R(branches[1]),R(branches[2])))))));}
 return result;
}
static Symbol weighted_recurrences(DefinitionState*s) {
 Operations o=operations(s);Symbol result=o.one,scan=require_diagram_weighted_scan(s),tail=require_list_tail(s),cons=require_list_cons(s);
 for(unsigned c=0;c<4;++c){Symbol basis=E(PAIR(PAIR(c==0?ONE:ZERO,c==1?ONE:ZERO),PAIR(c==2?ONE:ZERO,c==3?ONE:ZERO))),branches[3],weight=E(c&1?P1(c<2?P0(V0):P1(V0)):P0(c<2?P0(V0):P1(V0)));
  for(unsigned e=1;e<4;++e){unsigned d=c^e;Symbol next=E(PAIR(PAIR(d==0?ONE:ZERO,d==1?ONE:ZERO),PAIR(d==2?ONE:ZERO,d==3?ONE:ZERO)));
   branches[e-1]=E(AND(R(trace_selector(s,Y,e)),A(scan,V1,PAIR(U(tail,R(Y)),R(next)))));}
  result=E(AND(R(result),EQ(A(scan,A(cons,V0,V1),PAIR(R(Y),R(basis))),AND(R(weight),OR(R(branches[0]),OR(R(branches[1]),R(branches[2])))))));
 }
 return result;
}
static Symbol weighted_bases(DefinitionState*s) {
 Operations o=operations(s);Symbol result=o.one,step=require_diagram_weighted_step(s),tail=require_list_tail(s);
 for(unsigned c=0;c<4;++c){Symbol basis=E(PAIR(PAIR(c==0?ONE:ZERO,c==1?ONE:ZERO),PAIR(c==2?ONE:ZERO,c==3?ONE:ZERO))),v[4],weight=E(c&1?P1(c<2?P0(R(X)):P1(R(X))):P0(c<2?P0(R(X)):P1(R(X))));
  for(unsigned d=0;d<4;++d)v[d]=d==c?o.zero:E(AND(R(trace_selector(s,Y,d^c)),R(weight)));
  result=E(AND(R(result),EQ(A(step,R(X),PAIR(R(Y),R(basis))),PAIR(U(tail,R(Y)),PAIR(PAIR(R(v[0]),R(v[1])),PAIR(R(v[2]),R(v[3])))))));
 }
 return result;
}
static Symbol scan_scale(DefinitionState*s) {
 Operations o=operations(s);Symbol scan=require_diagram_weighted_scan(s),scale=require_diagram_state_scale(s);
 return E(EQ(A(scan,R(X),A(scale,P0(R(Y)),P1(R(Y)))),AND(P0(R(Y)),A(scan,R(X),P1(R(Y))))));
}
static Symbol scan_cons(DefinitionState*s) {
 Operations o=operations(s);Symbol scan=require_diagram_weighted_scan(s),step=require_diagram_weighted_step(s),cons=require_list_cons(s);
 return E(EQ(A(scan,A(cons,V0,V1),R(Y)),A(scan,V1,A(step,V0,R(Y)))));
}
static Symbol weighted_scale(DefinitionState*s) {
 Operations o=operations(s);Symbol run=require_diagram_weighted_run(s),scale=require_diagram_state_scale(s),view=require_diagram_state_view(s);
 return E(EQ(U(view,A(run,R(X),A(scale,P0(R(Y)),P1(R(Y))))),A(scale,P0(R(Y)),A(run,R(X),P1(R(Y))))));
}
static Symbol weighted_step_scale(DefinitionState*s) {
 Operations o=operations(s);Symbol step=require_diagram_weighted_step(s),scale=require_diagram_state_scale(s);
 return E(EQ(A(step,R(X),A(scale,P0(R(Y)),P1(R(Y)))),A(scale,P0(R(Y)),A(step,R(X),P1(R(Y))))));
}
static Symbol weighted_trace(DefinitionState*s) {
 Operations o=operations(s);Symbol run=require_diagram_weighted_run(s);
 return E(EQ(P0(A(run,R(X),PAIR(P0(R(Y)),P0(P1(R(Y)))))),P0(A(run,R(X),PAIR(P0(R(Y)),P1(P1(R(Y))))))));
}
static Symbol weighted_cons(DefinitionState*s) {
 Operations o=operations(s);Symbol run=require_diagram_weighted_run(s),step=require_diagram_weighted_step(s),cons=require_list_cons(s);
 return E(EQ(A(run,A(cons,V0,V1),R(Y)),A(run,V1,A(step,V0,R(Y)))));
}
static Symbol path_cons(DefinitionState*s) {
 Operations o=operations(s);Symbol at=require_diagram_bit_at(s),cons=require_list_cons(s);
 return E(EQ(A(at,A(cons,V0,V1),R(Y)),A(at,V1,ITE(EQ(V0,ONE),P1(R(Y)),P0(R(Y))))));
}
static Symbol degree_range_empty_fits(DefinitionState *s) {
  Operations o=operations(s);
  Symbol empty=four_color_parts_require(s,PT_EMPTY),has=four_color_parts_require(s,PT_CONTAINS);
  return E(IMP(U(empty,R(X)),NOT(A(has,R(X),R(Y)))));
}
static Symbol degree_range_subset_fits(DefinitionState *s) {
  Operations o=operations(s);
  Symbol sub=four_color_parts_require(s,PT_SUBSET),has=four_color_parts_require(s,PT_CONTAINS);
  return E(IMP(AND(A(sub,V0,V1),A(has,V0,R(Y))),A(has,V1,R(Y))));
}
static Symbol degree_range_disjoint_fits(DefinitionState *s) {
  Operations o=operations(s);
  Symbol apart=four_color_parts_require(s,PT_DISJOINT),has=four_color_parts_require(s,PT_CONTAINS);
  return E(IMP(A(apart,V0,V1),NOT(AND(A(has,V0,R(Y)),A(has,V1,R(Y))))));
}
static Symbol degree_range_meet_fits(DefinitionState *s) {
  Operations o=operations(s);
  Symbol meet=four_color_parts_require(s,PT_MEET),has=four_color_parts_require(s,PT_CONTAINS);
  return E(EQ(A(has,A(meet,V0,V1),R(Y)),AND(A(has,V0,R(Y)),A(has,V1,R(Y)))));
}
static Symbol degree_range_cut_cover(DefinitionState *s) {
  Operations o=operations(s);
  Symbol meet=four_color_parts_require(s,PT_MEET),has=four_color_parts_require(s,PT_CONTAINS);
  const DefinitionExpr *end=U(require_natural_successor(s),V1);
  return E(IMP(A(has,V0,R(Y)),OR(A(has,A(meet,V0,PAIR(ZERO,end)),R(Y)),A(has,A(meet,V0,PAIR(end,ZERO)),R(Y)))));
}
static Symbol degree_range_cut_bounds(DefinitionState *s) {
  Operations o=operations(s);
  Symbol has=four_color_parts_require(s,PT_CONTAINS),norm=require_to_nat(s),lt=four_color_structure_require(s,SC_LT);
  const DefinitionExpr *end=U(require_natural_successor(s),R(X)),*low=A(lt,U(norm,R(Y)),end);
  return E(AND(EQ(A(has,PAIR(ZERO,end),R(Y)),low),EQ(A(has,PAIR(end,ZERO),R(Y)),NOT(low))));
}
static Symbol degree_range_cut_with_floor(DefinitionState *s) {
  Operations o=operations(s);
  Symbol has=four_color_parts_require(s,PT_CONTAINS),norm=require_to_nat(s),lt=four_color_structure_require(s,SC_LT);
  const DefinitionExpr *end=U(require_natural_successor(s),V1),*degree=U(norm,R(Y));
  return E(EQ(A(has,PAIR(V0,end),R(Y)),AND(NOT(A(lt,degree,U(norm,V0))),A(lt,degree,end))));
}
static Symbol degree_range_cut_order(DefinitionState *s) {
  Operations o=operations(s);
  Symbol norm=require_to_nat(s),lt=four_color_structure_require(s,SC_LT),next=require_natural_successor(s);
  return E(EQ(A(lt,U(norm,R(X)),U(next,R(Y))),NOT(A(lt,U(norm,R(Y)),U(norm,R(X))))));
}
/* X=(range,floor), Y=cut. The lower endpoint already lies above the
 * floor. A finite upper endpoint leaves room on each side of the cut. */
static Symbol degree_range_strict_split(DefinitionState *s) {
  Operations o=operations(s);
  Symbol meet=four_color_parts_require(s,PT_MEET),norm=require_to_nat(s),
    lt=four_color_structure_require(s,SC_LT),next=require_natural_successor(s);
  const DefinitionExpr *range=V0,*floor=V1,*lo=U(norm,P0(range)),*hi=U(norm,P1(range));
  const DefinitionExpr *end=U(next,R(Y)),*cut=U(norm,R(Y));
  const DefinitionExpr *guard=AND(NOT(A(lt,lo,U(norm,floor))),AND(NOT(A(lt,cut,lo)),
    OR(EQ(hi,ZERO),A(lt,end,hi))));
  return E(IMP(guard,AND(EQ(A(meet,range,PAIR(floor,end)),PAIR(lo,end)),
    EQ(A(meet,range,PAIR(end,ZERO)),PAIR(end,hi)))));
}
static Symbol degree_range_meet_universal(DefinitionState *s) {
  Operations o=operations(s);
  Symbol meet=four_color_parts_require(s,PT_MEET),norm=require_to_nat(s);
  const DefinitionExpr *range=R(X),*normalized=PAIR(U(norm,P0(range)),U(norm,P1(range)));
  return E(EQ(A(meet,range,PAIR(ZERO,ZERO)),normalized));
}
static Symbol local_fit_count_cardinality(DefinitionState *s) {
  Operations o=operations(s);
  Symbol count=four_color_local_bound_require(s,LB_FIT_COUNT),row=four_color_local_bound_require(s,LB_FIT_ROW);
  Symbol natural=require_natural(s),card=require_cardinality(s),select=require_select(s);
  return E(IMP(U(natural,R(X)),EQ(A(count,R(X),R(Y)),U(card,A(select,R(X),A(row,B,L(R(Y))))))));
}
static Symbol local_fit_count_zero(DefinitionState *s) {
  Operations o=operations(s);
  Symbol count=four_color_local_bound_require(s,LB_FIT_COUNT),row=four_color_local_bound_require(s,LB_FIT_ROW);
  Symbol len=require_list_length(s);
  const DefinitionExpr *length=U(len,R(X)),*data=PAIR(R(X),R(Y));
  return E(EQ(EQ(A(count,length,data),ZERO),
    AI(IN(B,L(length)),NOT(A(row,B,L(data))))));
}
static Symbol local_fit_count_singleton(DefinitionState *s) {
  Operations o=operations(s);
  Symbol count=four_color_local_bound_require(s,LB_FIT_COUNT),fit=four_color_parts_require(s,PT_FIT);
  Symbol len=require_list_length(s),cons=require_list_cons(s),next=require_natural_successor(s);
  const DefinitionExpr *word=A(cons,R(X),ZERO);
  return E(EQ(A(count,U(len,word),PAIR(word,R(Y))),ITE(A(fit,R(X),R(Y)),U(next,ZERO),ZERO)));
}
static Symbol semantic_upper_default(DefinitionState *s) {
  Operations o=operations(s);
  Symbol upper=require_local_count_upper(s),len=require_list_length(s);
  return E(A(upper,R(X),PAIR(R(Y),U(len,R(Y)))));
}
static Symbol semantic_lower_zero(DefinitionState *s) {
  Operations o=operations(s);
  return E(A(require_local_count_lower(s),R(X),PAIR(R(Y),ZERO)));
}
static Symbol part_fit_universal_range(DefinitionState *s) {
  Operations o=operations(s);
  Symbol fits=four_color_parts_require(s,PT_CONTAINS);
  return E(A(fits,PAIR(ZERO,ZERO),R(Y)));
}
static Symbol part_fit_same_range(DefinitionState *s) {
  Operations o=operations(s);
  Symbol fits=four_color_parts_require(s,PT_CONTAINS),same=four_color_parts_require(s,PT_SAME);
  return E(IMP(A(same,V0,V1),EQ(A(fits,V0,R(Y)),A(fits,V1,R(Y)))));
}
static Symbol part_fit_at(DefinitionState *s) {
  Operations o=operations(s);
  Symbol fit=four_color_parts_require(s,PT_FIT),read=four_color_parts_require(s,PT_AT);
  Symbol has=four_color_parts_require(s,PT_CONTAINS),at=four_color_structure_require(s,SC_AT);
  return E(IMP(A(fit,R(X),P0(R(Y))),
    A(has,A(read,R(X),P1(R(Y))),A(at,P0(R(Y)),P1(R(Y))))));
}
static Symbol part_fit_rows(DefinitionState *s) {
  Operations o=operations(s);
  Symbol fit=four_color_parts_require(s,PT_FIT),row=four_color_parts_require(s,PT_FIT_ROW);
  Symbol len=require_list_length(s);
  return E(EQ(A(fit,R(X),R(Y)),
    AI(IN(B,L(U(len,R(X)))),A(row,B,L(PAIR(R(X),R(Y)))))));
}
static Symbol part_fit_cons(DefinitionState *s) {
  Operations o=operations(s);
  Symbol cons=require_list_cons(s),fit=four_color_parts_require(s,PT_FIT),contains=four_color_parts_require(s,PT_CONTAINS);
  return E(EQ(A(fit,A(cons,V0,V1),A(cons,P0(R(Y)),P1(R(Y)))),
    AND(A(contains,V0,P0(R(Y))),A(fit,V1,P1(R(Y))))));
}
static Symbol part_box_prefix(DefinitionState *s,Symbol fold,Symbol row) {
  Operations o=operations(s);
  Symbol len=require_list_length(s),list=require_is_list(s),nat=require_natural(s);
  Symbol at=four_color_structure_require(s,SC_AT),reverse=require_color_reverse_index(s);
  const DefinitionExpr *word=A(fold,R(X),R(Y)),*inside=A(reverse,L(R(X)),B);
  const DefinitionExpr *rows=AI(IN(B,L(R(X))),EQ(A(at,L(word),inside),A(row,B,L(R(Y)))));
  return E(IMP(U(nat,R(X)),AND(U(list,word),AND(EQ(U(len,word),R(X)),rows))));
}
static Symbol part_fit_meet_prefix(DefinitionState *s){
 return part_box_prefix(s,four_color_local_bound_require(s,LB_MEET_ALL),four_color_local_bound_require(s,LB_MEET_ROW));
}
static Symbol part_fit_match_prefix(DefinitionState *s){
 return part_box_prefix(s,four_color_semantic_bound_require(s,NB_MATCH_BOX_ALL),four_color_semantic_bound_require(s,NB_MATCH_BOX_ROW));
}
static Symbol part_fit_typed_split_prefix(DefinitionState *s){
 return part_box_prefix(s,four_color_part_split_require(s,TS_ALL),four_color_part_split_require(s,TS_ROW));
}
/* X=(part,spec), Y=forward sector index. The fold changes only the
 * selected row and reads all sectors in their original order. */
static Symbol part_fit_typed_split_read(DefinitionState *s){
 Operations o=operations(s);
 Symbol all=four_color_part_split_require(s,TS_ALL),split=four_color_part_split_require(s,TS_SECTOR_SPLIT),
  len=require_list_length(s),at=four_color_structure_require(s,SC_AT),norm=require_to_nat(s);
 const DefinitionExpr *part=V0,*spec=V1,*size=U(len,part),*row=A(at,part,R(Y));
 const DefinitionExpr *updated=ITE(EQ(R(Y),U(norm,P0(spec))),A(split,row,P1(spec)),row);
 return E(IMP(IN(R(Y),size),EQ(A(at,A(all,size,R(X)),R(Y)),updated)));
}
/* X=part, Y=spec. Use the same rounded check as the conditional
 * that selects the updated part. */
static Symbol part_fit_typed_split_update(DefinitionState *s){
 Operations o=operations(s);
 Symbol good=four_color_part_split_require(s,TS_GOOD),split=four_color_part_split_require(s,TS_SPLIT),
  sector=four_color_part_split_require(s,TS_SECTOR_SPLIT),list=require_is_list(s),
  len=require_list_length(s),at=four_color_structure_require(s,SC_AT),norm=require_to_nat(s),
  round=definition_symbol(s,"ite.RoundBool");
 const DefinitionExpr *word=A(split,R(X),R(Y)),*size=U(len,R(X)),*old=A(at,L(R(X)),B);
 const DefinitionExpr *branch=EQ(B,L(U(norm,P0(R(Y)))));
 const DefinitionExpr *updated=ITE(branch,A(sector,old,L(P1(R(Y)))),old);
 const DefinitionExpr *rows=AI(IN(B,L(size)),EQ(A(at,L(word),B),updated));
 return E(IMP(U(round,A(good,R(X),R(Y))),AND(U(list,word),AND(EQ(U(len,word),size),rows))));
}
/* X=raw sector, Y=(location,cut,high). The raw field list always has
 * five entries, including fields hidden by its current constructor. */
static Symbol discharge_typed_split_fields(DefinitionState *s){
 Operations o=operations(s);
 Symbol split=four_color_part_split_require(s,TS_SECTOR_SPLIT),tag=four_color_part_split_require(s,TS_TAG),
   meet=four_color_parts_require(s,PT_MEET),at=four_color_structure_require(s,SC_AT),
   add=four_color_structure_require(s,SC_ADD),len=require_list_length(s),nat=require_to_nat(s),
   next=require_natural_successor(s);
 const DefinitionExpr *loc=P0(R(Y)),*cut=P0(P1(R(Y))),*high=P0(P1(P1(R(Y))));
 const DefinitionExpr *newSector=A(split,R(X),R(Y));
 Symbol index[6]={definition_symbol(s,"bool.False")};
 for(unsigned i=1;i<6;++i)index[i]=definition_unary(s,next,index[i-1]);
 const DefinitionExpr *end=A(add,U(nat,cut),R(index[1]));
 const DefinitionExpr *range=ITE(EQ(U(nat,high),ZERO),PAIR(R(index[5]),end),PAIR(end,ZERO));
 Symbol rows=0;
 for(unsigned i=5;i-->0;){
   const DefinitionExpr *before=A(at,P1(R(X)),R(index[i]));
   const DefinitionExpr *read=EQ(A(at,P1(newSector),R(index[i])),
     ITE(EQ(U(nat,loc),R(index[i])),A(meet,before,range),before));
   rows=rows?E(AND(read,R(rows))):E(read);
 }
 return E(AND(EQ(P0(newSector),A(tag,R(X),loc)),AND(EQ(U(len,P1(newSector)),R(index[5])),R(rows))));
}
/* X=cut, Y=degree. The masks use the native normalized cut plus one.
 * An actual face degree already satisfies the low mask's floor. */
static Symbol discharge_typed_split_intervals(DefinitionState *s){
 Operations o=operations(s);
 Symbol add=four_color_structure_require(s,SC_ADD),lt=four_color_structure_require(s,SC_LT),
  has=four_color_parts_require(s,PT_CONTAINS),next=require_natural_successor(s),nat=require_to_nat(s);
 Symbol five=definition_symbol(s,"bool.False");
 for(unsigned i=0;i<5;++i)five=definition_unary(s,next,five);
 const DefinitionExpr *degree=U(nat,R(Y)),*end=A(add,U(nat,R(X)),U(next,ZERO));
 const DefinitionExpr *below=A(lt,degree,U(next,R(X)));
 return E(IMP(NOT(A(lt,degree,R(five))),
  AND(EQ(A(has,PAIR(R(five),end),R(Y)),below),EQ(A(has,PAIR(end,ZERO),R(Y)),NOT(below)))));
}
/* A checked strict typed cut leaves a valid range on each side. */
static Symbol discharge_typed_split_valid_intervals(DefinitionState *s){
 Operations o=operations(s);
 Symbol valid=four_color_discharge_require(s,DR_RANGE_VALID),meet=four_color_parts_require(s,PT_MEET),
  add=four_color_structure_require(s,SC_ADD),lt=four_color_structure_require(s,SC_LT),
  next=require_natural_successor(s),nat=require_to_nat(s);
 Symbol index[10]={definition_symbol(s,"bool.False")};
 for(unsigned i=1;i<10;++i)index[i]=definition_unary(s,next,index[i-1]);
 const DefinitionExpr *k=U(nat,R(Y)),*end=A(add,k,R(index[1])),*five=R(index[5]),*nine=R(index[9]);
 const DefinitionExpr *lo=U(nat,P0(R(X))),*hi=U(nat,P1(R(X)));
 const DefinitionExpr *cut=AND(NOT(A(lt,k,five)),AND(A(lt,k,nine),AND(NOT(A(lt,k,lo)),
  OR(EQ(hi,ZERO),A(lt,end,hi)))));
 const DefinitionExpr *low=A(meet,R(X),PAIR(five,end)),*high=A(meet,R(X),PAIR(end,ZERO));
 return E(IMP(AND(U(valid,R(X)),cut),AND(U(valid,low),U(valid,high))));
}
/* X=sector, Y=(location,cut). The second premise selects the retaining
 * branch of the native constructor tag. */
static Symbol discharge_typed_split_retained_location(DefinitionState *s){
 Operations o=operations(s);
 Symbol good=four_color_part_split_require(s,TS_GOOD_SECTOR),tag=four_color_part_split_require(s,TS_TAG),
  lt=four_color_structure_require(s,SC_LT),add=four_color_structure_require(s,SC_ADD),
  nat=require_to_nat(s),next=require_natural_successor(s),round=definition_symbol(s,"ite.RoundBool");
 const DefinitionExpr *loc=U(nat,P0(R(Y))),*old=U(nat,P0(R(X))),*two=U(next,U(next,ZERO));
 const DefinitionExpr *keep=NOT(AND(EQ(old,ZERO),NOT(A(lt,loc,two))));
 const DefinitionExpr *spoke=IMP(EQ(loc,ZERO),EQ(old,ZERO));
 return E(IMP(AND(U(round,A(good,R(X),R(Y))),keep),
   AND(EQ(A(tag,R(X),P0(R(Y))),old),AND(A(lt,loc,A(add,old,two)),spoke))));
}
/* X=sector, Y=(location,cut,high). */
static Symbol discharge_typed_split_sector_body(DefinitionState *s,bool promote){
 Operations o=operations(s);
 Symbol good=four_color_part_split_require(s,TS_GOOD_SECTOR),split=four_color_part_split_require(s,TS_SECTOR_SPLIT),
  valid=four_color_discharge_require(s,DR_SECTOR_VALID),lt=four_color_structure_require(s,SC_LT),
  nat=require_to_nat(s),next=require_natural_successor(s),round=definition_symbol(s,"ite.RoundBool");
 const DefinitionExpr *location=P0(R(Y)),*cut=P0(P1(R(Y))),*old=U(nat,P0(R(X))),*loc=U(nat,location);
 const DefinitionExpr *new_tag=AND(EQ(old,ZERO),NOT(A(lt,loc,U(next,U(next,ZERO)))));
 const DefinitionExpr *mode=promote?new_tag:NOT(new_tag);
 return E(IMP(AND(U(round,A(good,R(X),PAIR(location,cut))),mode),U(valid,A(split,R(X),R(Y)))));
}
static Symbol discharge_typed_split_retained_sector(DefinitionState *s){return discharge_typed_split_sector_body(s,false);}
static Symbol discharge_typed_promotion_sector(DefinitionState *s){return discharge_typed_split_sector_body(s,true);}
static Symbol discharge_typed_split_sector_valid(DefinitionState *s){
 Operations o=operations(s);
 Symbol good=four_color_part_split_require(s,TS_GOOD_SECTOR),split=four_color_part_split_require(s,TS_SECTOR_SPLIT),
  valid=four_color_discharge_require(s,DR_SECTOR_VALID),round=definition_symbol(s,"ite.RoundBool");
 const DefinitionExpr *spec=PAIR(P0(R(Y)),P0(P1(R(Y))));
 return E(IMP(U(round,A(good,R(X),spec)),U(valid,A(split,R(X),R(Y)))));
}
static Symbol discharge_typed_split_retained_part(DefinitionState *s){
 Operations o=operations(s);
 Symbol good=four_color_part_split_require(s,TS_GOOD),split=four_color_part_split_require(s,TS_SPLIT),
  valid=four_color_discharge_require(s,DR_VALID),at=four_color_structure_require(s,SC_AT),
  lt=four_color_structure_require(s,SC_LT),nat=require_to_nat(s),next=require_natural_successor(s),
  round=definition_symbol(s,"ite.RoundBool"),normal=require_to_discharge_part(s);
 const DefinitionExpr *selected=A(at,R(X),U(nat,P0(R(Y)))),*out=A(split,R(X),R(Y));
 const DefinitionExpr *tag=U(nat,P0(selected)),*loc=U(nat,P0(P1(R(Y))));
 const DefinitionExpr *keep=NOT(AND(EQ(tag,ZERO),NOT(A(lt,loc,U(next,U(next,ZERO))))));
 return E(IMP(AND(U(round,A(good,R(X),R(Y))),keep),AND(U(valid,out),EQ(U(normal,out),out))));
}
static Symbol discharge_typed_split_part_shape(DefinitionState *s){
 Operations o=operations(s);
 Symbol good=four_color_part_split_require(s,TS_GOOD),split=four_color_part_split_require(s,TS_SPLIT),
  valid=four_color_discharge_require(s,DR_VALID),normal=require_to_discharge_part(s),round=definition_symbol(s,"ite.RoundBool");
 const DefinitionExpr *out=A(split,R(X),R(Y));
 return E(IMP(U(round,A(good,R(X),R(Y))),AND(EQ(U(normal,R(X)),R(X)),AND(U(valid,out),EQ(U(normal,out),out)))));
}
static Symbol discharge_typed_check_round(DefinitionState *s,bool sector){
 Operations o=operations(s);
 Symbol good=four_color_part_split_require(s,sector?TS_GOOD_SECTOR:TS_GOOD),round=definition_symbol(s,"ite.RoundBool");
 const DefinitionExpr *check=A(good,R(X),R(Y));
 return E(EQ(check,U(round,check)));
}
static Symbol discharge_typed_split_good_round(DefinitionState *s){return discharge_typed_check_round(s,false);}
static Symbol discharge_typed_split_good_sector_round(DefinitionState *s){return discharge_typed_check_round(s,true);}
static Symbol discharge_typed_split_opposite(DefinitionState *s){
 Operations o=operations(s);
 Symbol other=require_typed_split_opposite(s),good=four_color_part_split_require(s,TS_GOOD),nat=require_to_nat(s);
 const DefinitionExpr *before=R(Y),*after=U(other,R(Y));
 const DefinitionExpr *low=EQ(U(nat,P0(P1(P1(P1(before))))),ZERO),*alt=EQ(U(nat,P0(P1(P1(P1(after))))),ZERO);
 return E(AND(IMP(A(good,R(X),before),A(good,R(X),after)),EQ(alt,NOT(low))));
}
static Symbol discharge_sector_valid_fields(DefinitionState *s){
 Operations o=operations(s);
 Symbol valid=four_color_discharge_require(s,DR_SECTOR_VALID),row=four_color_discharge_require(s,DR_FIELDS_ROW),
  same=four_color_parts_require(s,PT_SAME),at=four_color_structure_require(s,SC_AT),
  add=four_color_structure_require(s,SC_ADD),lt=four_color_structure_require(s,SC_LT),
  len=require_list_length(s),nat=require_to_nat(s),next=require_natural_successor(s);
 Symbol index[7]={definition_symbol(s,"bool.False")};
 for(unsigned i=1;i<7;++i)index[i]=definition_unary(s,next,index[i-1]);
 const DefinitionExpr *tag=U(nat,P0(R(X))),*fields=P1(R(X)),*five=R(index[5]);
 const DefinitionExpr *spoke=PAIR(A(add,five,tag),A(add,R(index[6]),tag));
 const DefinitionExpr *checks=AI(IN(B,L(five)),A(row,B,L(R(X))));
 return E(EQ(U(valid,R(X)),AND(A(lt,tag,R(index[4])),AND(EQ(U(len,fields),five),
  AND(checks,OR(EQ(tag,ZERO),A(same,A(at,fields,ZERO),spoke)))))));
}
static Symbol discharge_part_valid_rows(DefinitionState *s){
 Operations o=operations(s);
 Symbol valid=four_color_discharge_require(s,DR_VALID),sector=four_color_discharge_require(s,DR_SECTOR_VALID),
  len=require_list_length(s),at=four_color_structure_require(s,SC_AT);
 return E(EQ(U(valid,R(X)),AI(IN(B,L(U(len,R(X)))),U(sector,A(at,L(R(X)),B)))));
}
/* It suffices to validate the selected constructor. The checked update
 * supplies every other sector unchanged. */
static Symbol discharge_typed_split_valid_part(DefinitionState *s){
 Operations o=operations(s);
 Symbol good=four_color_part_split_require(s,TS_GOOD),split=four_color_part_split_require(s,TS_SPLIT),
  build=four_color_part_split_require(s,TS_SECTOR_SPLIT),valid=four_color_discharge_require(s,DR_VALID),
  sector=four_color_discharge_require(s,DR_SECTOR_VALID),at=four_color_structure_require(s,SC_AT),
  nat=require_to_nat(s),round=definition_symbol(s,"ite.RoundBool");
 const DefinitionExpr *updated=A(build,A(at,R(X),U(nat,P0(R(Y)))),P1(R(Y)));
 return E(IMP(AND(U(round,A(good,R(X),R(Y))),U(sector,updated)),U(valid,A(split,R(X),R(Y)))));
}
static Symbol map_discharge_sector_minimum(DefinitionState *s){
 Operations o=operations(s);
 Symbol obs=require_map_degree_sector(s),at=four_color_structure_require(s,SC_AT),
  has=four_color_parts_require(s,PT_CONTAINS),next=require_natural_successor(s),
  valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s);
 Symbol index[6]={definition_symbol(s,"bool.False")};
 for(unsigned i=1;i<6;++i)index[i]=definition_unary(s,next,index[i-1]);
 const DefinitionExpr *word=A(obs,R(X),R(Y)),*free=PAIR(R(index[5]),ZERO);
 Symbol rows=0;
 for(unsigned i=5;i-->0;){
  const DefinitionExpr *fits=A(has,free,A(at,word,R(index[i])));
  rows=rows?E(AND(fits,R(rows))):E(fits);
 }
 return E(IMP(AND(U(valid,R(X)),AND(U(minimal,R(X)),IN(R(Y),U(darts,R(X))))),R(rows)));
}
/* X=(map,anchor), Y=(location,(old range,cut)). */
static Symbol map_discharge_sector_cut(DefinitionState *s){
 Operations o=operations(s);
 Symbol obs=require_map_degree_sector(s),at=four_color_structure_require(s,SC_AT),
  lt=four_color_structure_require(s,SC_LT),add=four_color_structure_require(s,SC_ADD),
  has=four_color_parts_require(s,PT_CONTAINS),meet=four_color_parts_require(s,PT_MEET),
  nat=require_to_nat(s),next=require_natural_successor(s),
  valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s);
 Symbol five=definition_symbol(s,"bool.False");
 for(unsigned i=0;i<5;++i)five=definition_unary(s,next,five);
 const DefinitionExpr *i=P0(R(Y)),*map=P0(R(X)),*anchor=P1(R(X)),
  *range=P0(P1(R(Y))),*cut=P1(P1(R(Y))),*degree=A(at,A(obs,map,anchor),i);
 const DefinitionExpr *end=A(add,U(nat,cut),U(next,ZERO)),
  *lower=PAIR(R(five),end),*upper=PAIR(end,ZERO),*old=A(has,range,degree),
  *low=A(lt,U(nat,degree),U(next,cut));
 const DefinitionExpr *actual=AND(U(valid,map),AND(U(minimal,map),IN(anchor,U(darts,map))));
 return E(IMP(AND(actual,IN(i,R(five))),AND(
  EQ(A(has,A(meet,range,lower),degree),AND(old,low)),
  EQ(A(has,A(meet,range,upper),degree),AND(old,NOT(low))))));
}
/* X=((map,anchor),raw sector), Y=field index. */
static Symbol map_discharge_sector_raw_cell(DefinitionState *s){
 Operations o=operations(s);
 Symbol obs=require_map_degree_sector(s),at=four_color_structure_require(s,SC_AT),
  has=four_color_parts_require(s,PT_CONTAINS),next=require_natural_successor(s),
  valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
  sector=four_color_discharge_require(s,DR_SECTOR_VALID),decode=require_discharge_box_sector(s);
 Symbol five=definition_symbol(s,"bool.False");
 for(unsigned i=0;i<5;++i)five=definition_unary(s,next,five);
 const DefinitionExpr *map=P0(V0),*anchor=P1(V0),*degree=A(at,A(obs,map,anchor),R(Y));
 const DefinitionExpr *actual=AND(U(valid,map),AND(U(minimal,map),IN(anchor,U(darts,map))));
 const DefinitionExpr *check=AND(U(sector,V1),IN(R(Y),R(five)));
 return E(IMP(AND(actual,check),EQ(A(has,A(at,U(decode,V1),R(Y)),degree),
  A(has,A(at,P1(V1),R(Y)),degree))));
}
/* X=((map,anchor),(raw sector,spec)), Y=field index. */
static Symbol map_discharge_typed_split_cell(DefinitionState *s){
 Operations o=operations(s);
 Symbol obs=require_map_degree_sector(s),at=four_color_structure_require(s,SC_AT),
  has=four_color_parts_require(s,PT_CONTAINS),next=require_natural_successor(s),
  valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
  sector=four_color_discharge_require(s,DR_SECTOR_VALID),decode=require_discharge_box_sector(s),
  split=four_color_part_split_require(s,TS_SECTOR_SPLIT),nat=require_to_nat(s),lt=four_color_structure_require(s,SC_LT);
 Symbol five=definition_symbol(s,"bool.False");
 for(unsigned i=0;i<5;++i)five=definition_unary(s,next,five);
 const DefinitionExpr *map=P0(V0),*anchor=P1(V0),*raw=P0(V1),*spec=P1(V1),
  *new_sector=A(split,raw,spec),*degree=A(at,A(obs,map,anchor),R(Y));
 const DefinitionExpr *actual=AND(U(valid,map),AND(U(minimal,map),IN(anchor,U(darts,map))));
 const DefinitionExpr *check=AND(IN(R(Y),R(five)),AND(U(sector,raw),U(sector,new_sector)));
 const DefinitionExpr *before=A(has,A(at,U(decode,raw),R(Y)),degree),*after=A(has,A(at,U(decode,new_sector),R(Y)),degree);
 const DefinitionExpr *loc=U(nat,P0(spec)),*cut=P0(P1(spec)),*high=U(nat,P0(P1(P1(spec))));
 const DefinitionExpr *low=A(lt,U(nat,degree),U(next,cut));
 const DefinitionExpr *branch=ITE(EQ(high,ZERO),low,NOT(low));
 return E(IMP(AND(actual,check),EQ(after,ITE(EQ(loc,R(Y)),AND(before,branch),before))));
}
/* X=((map,anchor),sector), Y=(location,cut,high). */
static Symbol map_discharge_typed_fit_body(DefinitionState *s,bool retained){
 Operations o=operations(s);
 Symbol obs=require_map_degree_sector(s),at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  good=four_color_part_split_require(s,TS_GOOD_SECTOR),split=four_color_part_split_require(s,TS_SECTOR_SPLIT),
  valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
  decode=require_discharge_box_sector(s),nat=require_to_nat(s),next=require_natural_successor(s),
  round=definition_symbol(s,"ite.RoundBool"),fit=four_color_parts_require(s,PT_FIT),
  sector_valid=four_color_discharge_require(s,DR_SECTOR_VALID);
 Symbol five=definition_symbol(s,"bool.False");
 for(unsigned i=0;i<5;++i)five=definition_unary(s,next,five);
 const DefinitionExpr *map=P0(V0),*anchor=P1(V0),*sector=V1,*new_sector=A(split,V1,R(Y)),
  *word=A(obs,map,anchor),*raw_loc=P0(R(Y)),*loc=U(nat,raw_loc),*cut=P0(P1(R(Y))),
  *old=U(nat,P0(sector)),*high=U(nat,P0(P1(P1(R(Y)))));
 const DefinitionExpr *eligible=AND(U(valid,map),AND(U(minimal,map),IN(anchor,U(darts,map))));
 const DefinitionExpr *keep=NOT(AND(EQ(old,ZERO),NOT(A(lt,loc,U(next,U(next,ZERO))))));
 const DefinitionExpr *checked=retained?AND(U(round,A(good,sector,PAIR(raw_loc,cut))),keep):
  AND(IN(loc,R(five)),AND(U(sector_valid,sector),U(sector_valid,new_sector)));
 const DefinitionExpr *low=A(lt,U(nat,A(at,word,loc)),U(next,cut));
 const DefinitionExpr *branch=ITE(EQ(high,ZERO),low,NOT(low));
 return E(IMP(AND(eligible,checked),EQ(A(fit,U(decode,new_sector),word),AND(A(fit,U(decode,sector),word),branch))));
}
static Symbol map_discharge_typed_sector_fit(DefinitionState *s){return map_discharge_typed_fit_body(s,false);}
static Symbol map_discharge_typed_retained_fit(DefinitionState *s){return map_discharge_typed_fit_body(s,true);}
/* X=((map,anchor),part), Y=(sector,location,cut,high). */
static Symbol map_discharge_typed_split_fit(DefinitionState *s){
 Operations o=operations(s);
 Symbol prefix=require_map_degree_prefix(s),obs=require_map_degree_sector(s),
  at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  good=four_color_part_split_require(s,TS_GOOD),split=four_color_part_split_require(s,TS_SPLIT),
  valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
  nat=require_to_nat(s),next=require_natural_successor(s),round=definition_symbol(s,"ite.RoundBool"),
  fit=require_discharge_map_exact_fit(s),len=require_list_length(s),card=require_nat_cardinality(s),orbit=require_map_face_orbit(s);
 const DefinitionExpr *point=V0,*map=P0(point),*anchor=P1(point),*part=V1,*new_part=A(split,part,R(Y));
 const DefinitionExpr *eligible=AND(U(valid,map),AND(U(minimal,map),IN(anchor,U(darts,map))));
 const DefinitionExpr *checked=AND(EQ(U(len,part),U(card,A(orbit,map,anchor))),U(round,A(good,part,R(Y))));
 const DefinitionExpr *j=U(nat,P0(R(Y))),*data=P1(R(Y)),*loc=U(nat,P0(data)),*cut=P0(P1(data)),
  *high=U(nat,P0(P1(P1(data))));
 const DefinitionExpr *here=P0(A(prefix,j,point)),*degree=A(at,A(obs,map,here),loc);
 const DefinitionExpr *low=A(lt,U(nat,degree),U(next,cut));
 const DefinitionExpr *branch=ITE(EQ(high,ZERO),low,NOT(low));
 return E(IMP(AND(eligible,checked),EQ(A(fit,new_part,point),AND(A(fit,part,point),branch))));
}
/* X=(hub,part), Y=(map,anchor). */
static Symbol discharge_part_normal(DefinitionState *s){
 Operations o=operations(s);
 Symbol list=require_is_list(s),valid=four_color_discharge_require(s,DR_VALID),normal=require_to_discharge_part(s);
 return E(IMP(AND(U(list,R(X)),U(valid,R(X))),EQ(U(normal,R(X)),R(X))));
}
static Symbol presentation_typed_part_fit(DefinitionState *s){
 Operations o=operations(s);
 Symbol fit=four_color_presentation_scope_require(s,PS_FIT),hub=four_color_presentation_scope_require(s,PS_VALID),
  exact=require_discharge_map_exact_fit(s),decode=four_color_discharge_require(s,DR_BOX),
  norm=require_to_discharge_part(s),len=require_list_length(s),nat=require_to_nat(s);
 const DefinitionExpr *guard=AND(A(hub,V0,R(Y)),AND(EQ(U(norm,V1),V1),EQ(U(len,V1),U(nat,V0))));
 return E(IMP(guard,EQ(A(exact,V1,R(Y)),A(fit,U(decode,V1),PAIR(V0,R(Y))))));
}
/* X=(hub,(part,spec)), Y=(map,anchor). */
static Symbol presentation_typed_split_fit(DefinitionState *s){
 Operations o=operations(s);
 Symbol fit=four_color_presentation_scope_require(s,PS_FIT),valid=four_color_presentation_scope_require(s,PS_VALID),
  decode=four_color_discharge_require(s,DR_BOX),good=four_color_part_split_require(s,TS_GOOD),
  split=four_color_part_split_require(s,TS_SPLIT),prefix=require_map_degree_prefix(s),sector=require_map_degree_sector(s),
  at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  len=require_list_length(s),nat=require_to_nat(s),next=require_natural_successor(s);
 const DefinitionExpr *hub=V0,*part=P0(V1),*spec=P1(V1),*map=P0(R(Y)),*data=P1(spec),*info=PAIR(hub,R(Y));
 const DefinitionExpr *guard=AND(A(valid,hub,R(Y)),AND(EQ(U(len,part),U(nat,hub)),A(good,part,spec)));
 const DefinitionExpr *j=U(nat,P0(spec)),*loc=U(nat,P0(data)),*cut=P0(P1(data)),*high=U(nat,P0(P1(P1(data))));
 const DefinitionExpr *here=P0(A(prefix,j,R(Y))),*degree=A(at,A(sector,map,here),loc);
 const DefinitionExpr *low=A(lt,U(nat,degree),U(next,cut)),*branch=ITE(EQ(high,ZERO),low,NOT(low));
 return E(IMP(guard,EQ(A(fit,U(decode,A(split,part,spec)),info),AND(A(fit,U(decode,part),info),branch))));
}
/* X=(hub,(part,spec)). The second direction uses exactly the opposite
 * native flag, with the same sector, location and cut. */
static Symbol presentation_typed_split_cover(DefinitionState *s){
 Operations o=operations(s);
 Symbol cover=require_presentation_cover(s),decode=four_color_discharge_require(s,DR_BOX),
  good=four_color_part_split_require(s,TS_GOOD),split=four_color_part_split_require(s,TS_SPLIT),
  other=require_typed_split_opposite(s),len=require_list_length(s),nat=require_to_nat(s);
 const DefinitionExpr *hub=V0,*part=P0(V1),*spec=P1(V1);
 const DefinitionExpr *width=EQ(U(len,part),U(nat,hub));
 const DefinitionExpr *left=U(decode,A(split,part,spec)),*right=U(decode,A(split,part,U(other,spec)));
 return E(IMP(AND(width,A(good,part,spec)),A(cover,U(decode,part),PAIR(left,PAIR(right,hub)))));
}
/* X=(hub,(part,base)), Y=spec. If the base cut cannot be made, the
 * first child's concrete box is its base. */
static Symbol presentation_typed_split_force(DefinitionState *s){
 Operations o=operations(s);
 Symbol forced=four_color_presentation_scope_require(s,PS_FORCED),decode=four_color_discharge_require(s,DR_BOX),
  good=four_color_part_split_require(s,TS_GOOD),split=four_color_part_split_require(s,TS_SPLIT),
  len=require_list_length(s),nat=require_to_nat(s);
 const DefinitionExpr *hub=V0,*part=P0(V1),*base=P1(V1),*size=U(nat,hub);
 const DefinitionExpr *left=A(split,part,R(Y)),*base_ok=A(good,base,R(Y));
 const DefinitionExpr *left_base=ITE(base_ok,A(split,base,R(Y)),left);
 const DefinitionExpr *guard=AND(EQ(U(len,part),size),AND(EQ(U(len,base),size),A(good,part,R(Y))));
 return E(IMP(guard,IMP(A(forced,PAIR(U(decode,base),U(decode,part)),hub),
   A(forced,PAIR(U(decode,left_base),U(decode,left)),hub))));
}
/* X is the original spoke interval. The exact degrees six through eight
 * correspond to the three fan constructors. */
static Symbol discharge_typed_promotion_range(DefinitionState *s){
 Operations o=operations(s);
 Symbol next=require_natural_successor(s),norm=require_to_nat(s),nat=require_natural(s),
  add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),
  lt=four_color_structure_require(s,SC_LT);
 Symbol number[9]={definition_symbol(s,"bool.False")};
 for(unsigned i=1;i<9;++i)number[i]=definition_unary(s,next,number[i-1]);
 const DefinitionExpr *lo=U(norm,P0(R(X))),*hi=U(norm,P1(R(X))),*rank=A(sub,lo,R(number[5]));
 const DefinitionExpr *exact=AND(NOT(A(lt,lo,R(number[6]))),AND(NOT(A(lt,R(number[8]),lo)),
  EQ(hi,A(add,lo,R(number[1])))));
 const DefinitionExpr *endpoints=AND(EQ(lo,A(add,R(number[5]),rank)),EQ(hi,A(add,R(number[6]),rank)));
 return E(IMP(exact,AND(U(nat,rank),AND(IN(ZERO,rank),AND(IN(rank,R(number[4])),endpoints)))));
}
/* X=sector, Y=(location,cut). The selected fan is available in the
 * promoted constructor and its original spoke is already exact. */
static Symbol discharge_typed_promotion_location(DefinitionState *s){
 Operations o=operations(s);
 Symbol good=four_color_part_split_require(s,TS_GOOD_SECTOR),tag=four_color_part_split_require(s,TS_TAG),
  nat=require_natural(s),norm=require_to_nat(s),next=require_natural_successor(s),round=definition_symbol(s,"ite.RoundBool"),
  lt=four_color_structure_require(s,SC_LT),add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),
  at=four_color_structure_require(s,SC_AT),same=four_color_parts_require(s,PT_SAME);
 Symbol number[7]={definition_symbol(s,"bool.False")};
 for(unsigned i=1;i<7;++i)number[i]=definition_unary(s,next,number[i-1]);
 const DefinitionExpr *loc=U(norm,P0(R(Y))),*t=U(norm,P0(R(X))),*spoke=A(at,P1(R(X)),ZERO);
 const DefinitionExpr *rank=A(sub,U(norm,P0(spoke)),R(number[5]));
 const DefinitionExpr *promote=AND(EQ(t,ZERO),NOT(A(lt,loc,R(number[2]))));
 const DefinitionExpr *rank_type=AND(U(nat,rank),AND(IN(ZERO,rank),IN(rank,R(number[4]))));
 const DefinitionExpr *present=A(lt,loc,A(add,rank,R(number[2])));
 const DefinitionExpr *exact=A(same,spoke,PAIR(A(add,R(number[5]),rank),A(add,R(number[6]),rank)));
 return E(IMP(AND(U(round,A(good,R(X),R(Y))),promote),AND(EQ(A(tag,R(X),P0(R(Y))),rank),
  AND(rank_type,AND(present,AND(exact,NOT(EQ(loc,ZERO))))))));
}
static Symbol local_table_prefix(DefinitionState *s){
 return part_box_prefix(s,four_color_local_bound_require(s,LB_TABLE_ALL),four_color_local_bound_require(s,LB_TABLE_ROW));
}
static Symbol local_align_prefix(DefinitionState *s){
 return part_box_prefix(s,four_color_local_bound_require(s,LB_ALIGN_ALL),four_color_local_bound_require(s,LB_ALIGN_ROW));
}
static Symbol local_table_map(DefinitionState *s){
 Operations o=operations(s);Symbol table=four_color_local_bound_require(s,LB_TABLE),decode=four_color_discharge_require(s,DR_BOX),
  align=four_color_local_bound_require(s,LB_ALIGN),map=require_list_map(s);
 return E(EQ(A(table,R(X),R(Y)),A(map,R(X),A(align,U(decode,B),L(R(Y))))));
}
static Symbol local_aligned_box(DefinitionState *s,unsigned kind){
 Operations o=operations(s);
 Symbol align=four_color_local_bound_require(s,LB_ALIGN),range=four_color_parts_require(s,PT_AT),
  rotate=four_color_parts_require(s,PT_ROT_INDEX),nat=require_to_nat(s),len=require_list_length(s),
  ls=four_color_structure_require(s,SC_LT),at=four_color_structure_require(s,SC_AT),
  add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),su=require_natural_successor(s);
 Symbol one=definition_unary(s,su,o.zero),two=definition_unary(s,su,one);
 const DefinitionExpr *env=kind?P0(R(Y)):R(Y),*n=U(nat,P0(env)),*site=U(nat,P1(env));
 const DefinitionExpr *t=A(add,n,n),*w=A(add,n,A(add,t,t)),*box=A(align,R(X),env);
 if(!kind)return E(EQ(U(len,box),w));
 const DefinitionExpr *shift=A(sub,ITE(A(ls,site,R(two)),A(add,n,site),site),R(two));
 const DefinitionExpr *half=A(add,shift,shift),*offset=A(add,shift,A(add,half,half)),*index=U(nat,P1(R(Y)));
 const DefinitionExpr *j=A(rotate,index,PAIR(w,A(sub,w,offset))),*otherwise=kind==2?PAIR(ZERO,ZERO):ZERO;
 return E(EQ(A(kind==2?range:at,box,P1(R(Y))),ITE(A(ls,index,w),A(range,R(X),j),otherwise)));
}
static Symbol local_aligned_length(DefinitionState *s){return local_aligned_box(s,0);}
static Symbol local_aligned_at(DefinitionState *s){return local_aligned_box(s,1);}
static Symbol local_aligned_range(DefinitionState *s){return local_aligned_box(s,2);}
static Symbol part_fit_match_boxes_read(DefinitionState *s){
 Operations o=operations(s);Symbol fold=four_color_semantic_bound_require(s,NB_MATCH_BOX_ALL),len=require_list_length(s),at=four_color_structure_require(s,SC_AT);
 const DefinitionExpr *n=U(len,R(X)),*boxes=A(fold,n,R(X)),*box=P0(P1(P1(A(at,R(X),R(Y)))));
 return E(IMP(IN(R(Y),n),AND(EQ(U(len,boxes),n),EQ(A(at,boxes,R(Y)),box))));
}
static Symbol part_fit_meet_shape(DefinitionState *s) {
  Operations o=operations(s);
  Symbol meet=four_color_local_bound_require(s,LB_MEET),len=require_list_length(s),list=require_is_list(s);
  const DefinitionExpr *result=A(meet,R(X),R(Y));
  return E(AND(U(list,result),EQ(U(len,result),U(len,R(X)))));
}
static Symbol part_fit_meet_at(DefinitionState *s) {
  Operations o=operations(s);
  Symbol meet=four_color_local_bound_require(s,LB_MEET),len=require_list_length(s),at=four_color_structure_require(s,SC_AT);
  Symbol read=four_color_parts_require(s,PT_AT),range=four_color_parts_require(s,PT_MEET);
  const DefinitionExpr *box=A(meet,V0,V1),*value=A(range,A(read,V0,R(Y)),A(read,V1,R(Y)));
  return E(IMP(IN(R(Y),U(len,V0)),EQ(A(at,box,R(Y)),value)));
}
static Symbol part_fit_intersection(DefinitionState *s,unsigned side) {
  Operations o=operations(s);
  Symbol fit=four_color_parts_require(s,PT_FIT),meet=four_color_local_bound_require(s,LB_MEET);
  Symbol len=require_list_length(s),lt=four_color_structure_require(s,SC_LT);
  const DefinitionExpr *first=A(fit,V0,R(Y)),*second=A(fit,V1,R(Y)),*both_fit=A(fit,A(meet,V0,V1),R(Y));
  const DefinitionExpr *within=NOT(A(lt,U(len,V0),U(len,V1)));
  const DefinitionExpr *premise=side==0?both_fit:side==1?AND(within,both_fit):AND(first,second);
  return E(IMP(premise,side==0?first:side==1?second:both_fit));
}
static Symbol part_fit_meet_left(DefinitionState *s) { return part_fit_intersection(s,0); }
static Symbol part_fit_meet_right(DefinitionState *s) { return part_fit_intersection(s,1); }
static Symbol part_fit_meet_both(DefinitionState *s) { return part_fit_intersection(s,2); }
static Symbol part_fit_concat(DefinitionState *s){
  Operations o=operations(s);Symbol fit=four_color_parts_require(s,PT_FIT),len=require_list_length(s),cat=require_list_concat(s);
  const DefinitionExpr *a=V0,*b=V1,*u=P0(R(Y)),*v=P1(R(Y));
  const DefinitionExpr *left=AND(EQ(U(len,a),U(len,u)),A(fit,a,u));
  const DefinitionExpr *right=AND(EQ(U(len,b),U(len,v)),A(fit,b,v));
  return E(IMP(AND(left,right),A(fit,A(cat,a,b),A(cat,u,v))));
}
static Symbol part_fit_concat_split(DefinitionState *s){
  Operations o=operations(s);Symbol fit=four_color_parts_require(s,PT_FIT),len=require_list_length(s),cat=require_list_concat(s);
  const DefinitionExpr *a=V0,*b=V1,*u=P0(R(Y)),*v=P1(R(Y));
  const DefinitionExpr *lengths=AND(EQ(U(len,a),U(len,u)),EQ(U(len,b),U(len,v)));
  return E(IMP(lengths,EQ(A(fit,A(cat,a,b),A(cat,u,v)),AND(A(fit,a,u),A(fit,b,v)))));
}
static Symbol part_meet_total_read(DefinitionState *s,bool padded) {
  Operations o=operations(s);
  Symbol meet=four_color_local_bound_require(s,LB_MEET),range=four_color_parts_require(s,PT_MEET);
  Symbol read=four_color_parts_require(s,PT_AT),at=four_color_structure_require(s,SC_AT);
  Symbol lt=four_color_structure_require(s,SC_LT),norm=require_to_nat(s),len=require_list_length(s);
  const DefinitionExpr *left=V0,*right=V1;
  const DefinitionExpr *test=A(lt,U(norm,R(Y)),U(len,left));
  const DefinitionExpr *value=A(range,A(read,left,R(Y)),A(read,right,R(Y)));
  return E(EQ(A(padded?read:at,A(meet,left,right),R(Y)),ITE(test,value,padded?PAIR(ZERO,ZERO):ZERO)));
}
static Symbol box_meet_at(DefinitionState *s) { return part_meet_total_read(s,false); }
static Symbol box_meet_range(DefinitionState *s) { return part_meet_total_read(s,true); }
static Symbol box_meet_range_unrestricted(DefinitionState *s) {
  Operations o=operations(s);
  Symbol meet=four_color_local_bound_require(s,LB_MEET),read=four_color_parts_require(s,PT_AT),norm=require_to_nat(s);
  const DefinitionExpr *a=A(read,V0,R(Y)),*b=A(read,V1,R(Y)),*value=A(read,A(meet,V0,V1),R(Y));
  return E(IMP(EQ(b,PAIR(ZERO,ZERO)),EQ(value,PAIR(U(norm,P0(a)),U(norm,P1(a))))));
}
static Symbol part_fit_mask_profile(DefinitionState *s) {
  Operations o=operations(s);
  Symbol mask=require_local_range_box(s),nat=require_natural(s),len=require_list_length(s),list=require_is_list(s);
  Symbol at=four_color_structure_require(s,SC_AT),next=require_natural_successor(s);
  const DefinitionExpr *box=A(mask,R(X),R(Y)),*last=EQ(A(at,box,R(X)),R(Y));
  const DefinitionExpr *before=AI(IN(B,L(R(X))),EQ(A(at,L(box),B),PAIR(ZERO,ZERO)));
  return E(IMP(U(nat,R(X)),AND(U(list,box),AND(EQ(U(len,box),U(next,R(X))),AND(last,before)))));
}
static Symbol part_fit_mask_from_range(DefinitionState *s) {
  Operations o=operations(s);
  Symbol fit=four_color_parts_require(s,PT_FIT),has=four_color_parts_require(s,PT_CONTAINS);
  Symbol nat=require_natural(s),mask=require_local_range_box(s),at=four_color_structure_require(s,SC_AT);
  const DefinitionExpr *guard=AND(U(nat,V0),A(has,V1,A(at,R(Y),V0)));
  return E(IMP(guard,A(fit,A(mask,V0,V1),R(Y))));
}
static Symbol semantic_cover_masks(DefinitionState *s) {
  Operations o=operations(s);
  Symbol len=require_list_length(s),lt=four_color_structure_require(s,SC_LT),next=require_natural_successor(s);
  Symbol mask=require_local_range_box(s),meet=four_color_local_bound_require(s,LB_MEET),cover=require_local_box_cover(s);
  const DefinitionExpr *index=P0(R(Y)),*cut=U(next,P1(R(Y)));
  const DefinitionExpr *left=A(meet,R(X),A(mask,index,PAIR(ZERO,cut)));
  const DefinitionExpr *right=A(meet,R(X),A(mask,index,PAIR(cut,ZERO)));
  return E(IMP(A(lt,index,U(len,R(X))),A(cover,R(X),PAIR(left,right))));
}
static Symbol box_mask_shape(DefinitionState *s,bool width) {
  Operations o=operations(s);
  Symbol mask=require_local_range_box(s),norm=require_to_nat(s),next=require_natural_successor(s);
  Symbol list=require_to_list(s),len=require_list_length(s);
  const DefinitionExpr *word=A(mask,R(X),R(Y)),*guard=EQ(U(norm,R(X)),R(X));
  const DefinitionExpr *shape=width?EQ(U(len,word),U(next,R(X))):EQ(U(list,word),word);
  return E(IMP(guard,shape));
}
static Symbol box_mask_length(DefinitionState *s) { return box_mask_shape(s,true); }
static Symbol box_mask_list(DefinitionState *s) { return box_mask_shape(s,false); }
static Symbol box_mask_lookup(DefinitionState *s,bool padded) {
  Operations o=operations(s);
  Symbol mask=require_local_range_box(s),norm=require_to_nat(s),lt=four_color_structure_require(s,SC_LT);
  Symbol at=four_color_structure_require(s,SC_AT),read=four_color_parts_require(s,PT_AT);
  const DefinitionExpr *word=A(mask,V0,V1),*k=U(norm,R(Y)),*n=U(norm,V0),*all=PAIR(ZERO,ZERO);
  const DefinitionExpr *rest=padded?all:ITE(A(lt,k,n),all,ZERO);
  const DefinitionExpr *value=ITE(EQ(k,n),V1,rest);
  return E(IMP(EQ(n,V0),EQ(A(padded?read:at,word,R(Y)),value)));
}
static Symbol box_mask_at(DefinitionState *s) { return box_mask_lookup(s,false); }
static Symbol box_mask_range(DefinitionState *s) { return box_mask_lookup(s,true); }
static Symbol part_fit_present(DefinitionState *s) {
  Operations o=operations(s);
  Symbol fit=four_color_parts_require(s,PT_FIT),has=four_color_parts_require(s,PT_CONTAINS);
  Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
    len=require_list_length(s);
  const DefinitionExpr *obs=P0(R(Y)),*i=P1(R(Y));
  return E(IMP(AND(A(fit,R(X),obs),A(lt,i,U(len,R(X)))),
    A(has,A(at,R(X),i),A(at,obs,i))));
}
static Symbol part_fit_subset(DefinitionState *s) {
  Operations o=operations(s);
  Symbol fit=four_color_parts_require(s,PT_FIT),subset=four_color_local_bound_require(s,LB_SUB);
  return E(IMP(AND(A(subset,V0,V1),A(fit,V0,R(Y))),A(fit,V1,R(Y))));
}
static Symbol part_fit_same_box(DefinitionState *s) {
  Operations o=operations(s);
  Symbol fit=four_color_parts_require(s,PT_FIT),same=four_color_local_bound_require(s,LB_BOX_EQ);
  return E(IMP(A(same,V0,V1),EQ(A(fit,V0,R(Y)),A(fit,V1,R(Y)))));
}
/* X=(parent,(low,(high,(index,cut)))). Keep the native kind-3
 * certificate and the bounded row obligation at their usual endpoints. */
static Symbol part_fit_split_check(DefinitionState *s) {
  Operations o=operations(s);
  Symbol check=four_color_parts_require(s,PT_CHECK),rows=four_color_parts_require(s,PT_SPLIT_ALL),
    len=require_list_length(s),nat=require_to_nat(s),lt=four_color_structure_require(s,SC_LT),
    next=require_natural_successor(s),three=o.zero;
  for(unsigned i=0;i<3;++i)three=definition_unary(s,next,three);
  const DefinitionExpr *parent=V0,*lo=P0(V1),*hi=P0(P1(V1)),*args=P1(P1(V1)),
    *index=P0(args),*cut=P1(args),*size=U(len,parent);
  const DefinitionExpr *cert=PAIR(R(three),PAIR(parent,PAIR(lo,PAIR(hi,PAIR(index,PAIR(cut,ZERO))))));
  return E(EQ(U(check,cert),AND(A(lt,U(nat,index),size),
    AND(EQ(size,U(len,lo)),AND(EQ(size,U(len,hi)),A(rows,size,cert))))));
}
/* X=(parent,(low,(high,(index,cut)))), Y=observations. */
static Symbol part_fit_split(DefinitionState *s) {
  Operations o=operations(s);
  Symbol check=four_color_parts_require(s,PT_CHECK),fit=four_color_parts_require(s,PT_FIT),
    at=four_color_structure_require(s,SC_AT),nat=require_to_nat(s),lt=four_color_structure_require(s,SC_LT),
    next=require_natural_successor(s),three=o.zero;
  for(unsigned i=0;i<3;++i)three=definition_unary(s,next,three);
  const DefinitionExpr *parent=V0,*lo=P0(V1),*hi=P0(P1(V1)),*args=P1(P1(V1)),
    *index=P0(args),*cut=P1(args),*obs=R(Y);
  const DefinitionExpr *cert=PAIR(R(three),PAIR(parent,PAIR(lo,PAIR(hi,PAIR(index,PAIR(cut,ZERO))))));
  const DefinitionExpr *low=A(lt,U(nat,A(at,obs,U(nat,index))),U(next,cut)),*fits=A(fit,parent,obs);
  return E(IMP(U(check,cert),AND(EQ(A(fit,lo,obs),AND(fits,low)),EQ(A(fit,hi,obs),AND(fits,NOT(low))))));
}
/* X=(original,(rotated,cut)), Y=(front observations,back observations). */
static Symbol part_fit_rotation_check(DefinitionState *s){
  Operations o=operations(s);
  Symbol check=four_color_parts_require(s,PT_CHECK),rows=four_color_parts_require(s,PT_ROT_ALL),
    len=require_list_length(s),lt=four_color_structure_require(s,SC_LT),nat=require_to_nat(s);
  const DefinitionExpr *box=V0,*rotated=P0(V1),*cut=P1(V1),*n=U(len,box);
  Symbol cert=four_color_part_rotation_certificate(s,E(box),E(rotated),E(cut));
  return E(EQ(U(check,R(cert)),AND(EQ(n,U(len,rotated)),AND(NOT(A(lt,n,U(nat,cut))),A(rows,n,R(cert))))));
}
static Symbol part_fit_checked_rotation(DefinitionState *s){
  Operations o=operations(s);
  Symbol check=four_color_parts_require(s,PT_CHECK),fit=four_color_parts_require(s,PT_FIT),
    len=require_list_length(s),cat=require_list_concat(s);
  const DefinitionExpr *box=V0,*rotated=P0(V1),*cut=P1(V1),*front=P0(R(Y)),*back=P1(R(Y));
  Symbol cert=four_color_part_rotation_certificate(s,E(box),E(rotated),E(cut));
  const DefinitionExpr *old=A(cat,front,back),*newer=A(cat,back,front);
  const DefinitionExpr *guard=AND(U(check,R(cert)),AND(EQ(U(len,front),cut),AND(EQ(U(len,box),U(len,old)),A(fit,box,old))));
  return E(IMP(guard,A(fit,rotated,newer)));
}
static Symbol graph_chromatic_bound(DefinitionState *s) {
  Operations o=operations(s);
  Symbol nat=require_natural(s),color=require_graph_coloring(s),
    chromatic=require_chromatic_number(s),le=require_integer_le(s);
  const DefinitionExpr *palette=P0(R(Y)),*size=U(chromatic,R(X));
  return E(IMP(AND(U(nat,palette),A(color,R(X),R(Y))),
    AND(U(nat,size),A(le,size,palette))));
}
static const DefinitionChallenge catalogue[]={
#define CHALLENGE_V(n,desc,a,b,v) {n,desc,{"challenge.fourcolor.finite." n v,NULL,a,0,b,NULL}}
#define CHALLENGE(n,desc,a,b) CHALLENGE_V(n,desc,a,b,".v1")
#define CHALLENGE2(n,desc,a,b) CHALLENGE_V(n,desc,a,b,".v2")
 CHALLENGE("four-color-combinatorial","Every eligible finite map admits a face coloring",0,require_combinatorial_four_color),
 CHALLENGE("graph-chromatic-bound","A graph coloring in a natural palette bounds the natural chromatic number",2,graph_chromatic_bound),
 CHALLENGE("occurrence-cone-dual-fields","The dual occurrence cone is a finite map with the three stated steps",1,four_color_occurrence_cone_fields_body),
 CHALLENGE("occurrence-cone-dual-node","The dual node orbit at an occurrence consists of its three triangle sides",2,four_color_occurrence_cone_node_body),
 CHALLENGE("occurrence-cone-dual-faces","The dual face orbits at a base side and a rim side are the tagged primal node and face orbits",2,four_color_occurrence_cone_faces_body),
 CHALLENGE("occurrence-cone-dual-geometry","A plain map with distinct node classes across edges has a plain, bridgeless and precubic occurrence dual",1,four_color_occurrence_cone_geometry_body),
 CHALLENGE("occurrence-cone-dual-component","Each occurrence-cone component consists of all three sides over one original component",2,four_color_occurrence_cone_component_body),
 CHALLENGE("occurrence-cone-dual-counts","The occurrence dual counts darts, triangle nodes, the two types of faces and components",1,four_color_occurrence_cone_counts_body),
 CHALLENGE("occurrence-cone-dual-eligible","The occurrence dual of a loopless plain Euler-planar map is an eligible finite map",1,four_color_occurrence_cone_eligible_body),
 CHALLENGE("excluded-degree-interval-empty","The half-open degree interval with equal endpoints excludes all its degrees",2,four_color_empty_degree_interval_body),
 CHALLENGE("excluded-degree-interval-step","Exclusion of the upper degree extends an excluded half-open interval",2,four_color_extend_degree_interval_body),
 CHALLENGE("excluded-degree-cover","Inside and outside exclusions cover every degree",2,four_color_cover_degrees_body),
 CHALLENGE("excluded-degree-eliminate","Positive charge and exclusion at every degree rule out a minimal map",0,four_color_eliminate_positive_hub_body),
 CHALLENGE("map-minimal-charge-baseline","The dart and face counts of a minimal map give baseline charge 120",1,four_color_minimal_charge_baseline_body),
 CHALLENGE("map-face-partition","The finite face orbits form a disjoint partition of the darts",1,four_color_map_face_partition_body),
 CHALLENGE("map-face-representative","A face class has a live representative with that orbit",2,four_color_map_face_representative_body),
 CHALLENGE("map-discharge-class-charge","The actual face charge equals its chosen representative's charge",2,four_color_map_discharge_class_charge_body),
 CHALLENGE("map-discharge-face-charge","Actual charge expands as the Euler baseline plus its face's signed scores",2,four_color_map_discharge_face_charge_body),
 CHALLENGE("map-discharge-score-conservation","The signed discharge scores add to zero across all darts",1,four_color_map_discharge_score_conservation_body),
 CHALLENGE("map-discharge-face-total","Sum the actual face charges once per face",1,four_color_map_discharge_face_total_body),
 CHALLENGE("minimal-positive-charge","Every minimal map has a live dart on a positively charged face",0,require_minimal_positive_charge),
 CHALLENGE("degree-range-empty-fits","An empty degree range contains no observation",2,degree_range_empty_fits),
 CHALLENGE("degree-range-subset-fits","Containment transports a fitting degree",2,degree_range_subset_fits),
 CHALLENGE("degree-range-disjoint-fits","Disjoint degree ranges cannot both fit",2,degree_range_disjoint_fits),
 CHALLENGE("degree-range-meet-fits","An intersection contains exactly the shared fitting degrees",2,degree_range_meet_fits),
 CHALLENGE("degree-range-cut-cover","Complementary cuts cover a fitting degree",2,degree_range_cut_cover),
 CHALLENGE("degree-range-cut-bounds","A degree determines the side of a range cut",2,degree_range_cut_bounds),
 CHALLENGE("degree-range-cut-with-floor","A finite upper cut retains an arbitrary lower bound",2,degree_range_cut_with_floor),
 CHALLENGE("degree-range-cut-order","The strict successor cut is the non-strict order at the original bound",2,degree_range_cut_order),
 CHALLENGE("degree-range-strict-split","A strict interval split keeps each original endpoint on its side of the cut",2,degree_range_strict_split),
 CHALLENGE("degree-range-meet-universal","Meeting the universal range normalizes the other range",2,degree_range_meet_universal),
 CHALLENGE("local-fit-count-cardinality","The fit count is the cardinality of the fitting index set",2,local_fit_count_cardinality),
 CHALLENGE("local-fit-count-zero","The fitting count is zero exactly when no index fits",2,local_fit_count_zero),
 CHALLENGE("local-fit-count-singleton","The singleton fitting count is the indicator of its box",2,local_fit_count_singleton),
 CHALLENGE("local-fit-count-natural","Full fitting counts are natural",2,four_color_local_fit_count_natural_body),
 CHALLENGE("local-fit-count-empty","There are no fitting indices in an empty list",2,four_color_local_fit_count_empty_body),
 CHALLENGE("local-fit-count-cons","Prepending a box adds its fitting indicator",2,four_color_local_fit_count_cons_body),
 CHALLENGE("local-fit-count-concat","Concatenation adds the two fitting counts",2,four_color_local_fit_count_concat_body),
 CHALLENGE("semantic-upper-default","The full list length bounds its fitting count",2,semantic_upper_default),
 CHALLENGE("semantic-lower-zero","Zero is a lower bound on fitting counts",2,semantic_lower_zero),
 CHALLENGE("semantic-upper-disjoint","Padded disjointness gives zero fitting count",2,four_color_semantic_upper_disjoint_body),
 CHALLENGE("semantic-upper-disjoint-bounded","Disjointness at a shared index gives zero fitting count",2,four_color_semantic_upper_disjoint_bounded_body),
 CHALLENGE("semantic-upper-excluded","An excluded box contributes zero",2,four_color_semantic_upper_excluded_body),
 CHALLENGE("semantic-lower-contained","A contained state gives one fitting occurrence",2,four_color_semantic_lower_contained_body),
 CHALLENGE("semantic-refine-transitive","Observation refinements compose",2,four_color_semantic_refine_transitive_body),
 CHALLENGE("semantic-upper-refine","Refinement preserves an upper count bound",2,four_color_semantic_upper_refine_body),
 CHALLENGE("semantic-lower-refine","Refinement preserves a lower count bound",2,four_color_semantic_lower_refine_body),
 CHALLENGE("semantic-count-identity","A list has the same pointwise count as itself",2,four_color_semantic_count_identity_body),
 CHALLENGE("semantic-count-refine","Pointwise count equalities compose after refinement",2,four_color_semantic_count_refine_body),
 CHALLENGE("semantic-upper-equivalent","Pointwise equality transports an upper count bound",2,four_color_semantic_upper_equivalent_body),
 CHALLENGE("semantic-charge-refine","Refinement preserves a local charge bound",2,four_color_semantic_charge_refine_body),
 CHALLENGE("semantic-charge-arithmetic","Upper and lower fitting counts give a local charge bound",2,four_color_semantic_charge_arithmetic_body),
 CHALLENGE("semantic-charge-upper-only","An upper fitting count can bound charge using a zero lower count",2,four_color_semantic_charge_upper_only_body),
 CHALLENGE("semantic-upper-join","Upper bounds add when fitting tables are concatenated",2,four_color_semantic_upper_join_body),
 CHALLENGE("semantic-lower-join","Lower bounds add when fitting tables are concatenated",2,four_color_semantic_lower_join_body),
 CHALLENGE("semantic-upper-cons","A singleton upper bound adds to the tail upper bound",2,four_color_semantic_upper_cons_body),
 CHALLENGE("semantic-lower-cons","A singleton lower bound adds to the tail lower bound",2,four_color_semantic_lower_cons_body),
 CHALLENGE("semantic-count-drop","A zero fitting contribution may be removed from a table",2,four_color_semantic_count_drop_body),
 CHALLENGE("semantic-count-keep","Equal fitting counts stay equal after adding the same box",2,four_color_semantic_count_keep_body),
 CHALLENGE("semantic-count-join","Pointwise count equalities add under concatenation",2,four_color_semantic_count_join_body),
 CHALLENGE("semantic-root","The semantic root proves the original local bound conclusion",2,four_color_semantic_root_body),
 CHALLENGE("guarded-match-boxes-avoid","Avoiding each checked match box gives zero fitting exclusions",2,four_color_guarded_match_boxes_avoid_body),
 CHALLENGE("semantic-guarded-root","The guarded root proves the original vector bound",2,four_color_semantic_guarded_root_body),
 CHALLENGE("semantic-map-root","An actual map fit uses the guarded vector bound under configuration exclusions",2,four_color_semantic_map_root_body),
 CHALLENGE("semantic-charge-empty","An empty coordinate leaves no admissible observation",2,four_color_semantic_charge_empty_body),
 CHALLENGE("semantic-charge-excluded","Containment in an excluded box leaves no admissible observation",2,four_color_semantic_charge_excluded_body),
 CHALLENGE("semantic-charge-coordinate","Covered coordinate refinements give the parent charge bound",2,four_color_semantic_charge_coordinate_body),
 CHALLENGE("semantic-charge-skip-excluded","A zero-fit box may be added to the exclusions",2,four_color_semantic_charge_skip_excluded_body),
 CHALLENGE("semantic-charge-split","Target fit or exclusion selects a child charge bound",2,four_color_semantic_charge_split_body),
 CHALLENGE("semantic-upper-empty","An empty coordinate permits any upper count bound",2,four_color_semantic_upper_empty_body),
 CHALLENGE("semantic-upper-impossible","Containment in an excluded box permits any upper count bound",2,four_color_semantic_upper_impossible_body),
 CHALLENGE("semantic-upper-coordinate","A coordinate cover combines two upper count bounds",2,four_color_semantic_upper_coordinate_body),
 CHALLENGE("semantic-upper-split","Splitting on fit of a table box combines two upper count bounds",2,four_color_semantic_upper_split_body),
 CHALLENGE("semantic-upper-weaken","An upper count bound may be increased",2,four_color_semantic_upper_weaken_body),
 CHALLENGE("semantic-source-root","A source count bound gives the original source instance under selected exclusions",2,four_color_semantic_source_root_body),
 CHALLENGE("semantic-source-map","Checked same-hub matches selected from the original list give the actual map bound",2,four_color_semantic_source_map_body),
 CHALLENGE("semantic-refine-meet","Intersection refines the admissible observations of the left box",2,four_color_semantic_refine_meet_body),
 CHALLENGE("semantic-upper-intersection-excluded","An excluded intersection gives a zero target count",2,four_color_semantic_upper_intersection_excluded_body),
 CHALLENGE("local-table-band-rows","A table band checks each table entry at the selected coordinate",2,four_color_local_table_band_rows_body),
 CHALLENGE("local-table-band-list","Table-band requirements are a list conjunction",2,four_color_local_table_band_list_body),
 CHALLENGE("table-band-empty","The empty table has every band",2,four_color_table_band_empty_body),
 CHALLENGE("table-band-cons","A cons table has a band if its head and tail satisfy it",2,four_color_table_band_cons_body),
 CHALLENGE("table-band-cat","A concatenation has a band if both of its tables have it",2,four_color_table_band_cat_body),
 CHALLENGE("semantic-count-band-zero","An interval-separated band has zero fitting entries",2,four_color_semantic_count_band_zero_body),
 CHALLENGE("semantic-charge-mixed","Target fits plus selected source misses bound the charge",2,four_color_semantic_charge_mixed_body),
 CHALLENGE("source-subtable-empty","An empty source table has no fits",2,four_color_source_subtable_empty_body),
 CHALLENGE("source-subtable-identity","A source table bounds its own fitting count",2,four_color_source_subtable_identity_body),
 CHALLENGE("source-subtable-drop","Dropping a source preserves the fitting-count bound",2,four_color_source_subtable_drop_body),
 CHALLENGE("source-subtable-keep","Keeping a common source preserves the fitting-count bound",2,four_color_source_subtable_keep_body),
 CHALLENGE("source-subtable-join","Concatenation composes the source fitting-count bounds",2,four_color_source_subtable_join_body),
 CHALLENGE("semantic-cover-head","Complementary head cuts cover a cons box",2,four_color_semantic_cover_head_body),
 CHALLENGE("semantic-cover-prefix","An unchanged head preserves coverage of its tail",2,four_color_semantic_cover_prefix_body),
 CHALLENGE("semantic-box-same","Every degree box is coordinatewise equal to itself",2,four_color_semantic_box_same_body),
 CHALLENGE("local-exclusions-cover-image","Coverage is inclusion of the exclusion list images",2,four_color_local_exclusions_cover_image_body),
 CHALLENGE("local-fit-count-zero-image","Zero fitting count excludes fits of every box in the list image",2,four_color_local_fit_count_zero_image_body),
 CHALLENGE("semantic-exclusions-empty","Every exclusion list covers the empty list",2,four_color_semantic_exclusions_empty_body),
 CHALLENGE("semantic-exclusions-same","An exclusion list covers itself",2,four_color_semantic_exclusions_same_body),
 CHALLENGE("semantic-exclusions-cons","A checked occurrence extends exclusion coverage",2,four_color_semantic_exclusions_cons_body),
 CHALLENGE("semantic-refine-contained","Containment and exclusion coverage yield state refinement",2,four_color_semantic_refine_contained_body),
 CHALLENGE("semantic-refine-exclusion","Adding one excluded box refines a state",2,four_color_semantic_refine_exclusion_body),
 CHALLENGE("semantic-upper-exclusions","Adding exclusions preserves upper count bounds",2,four_color_semantic_upper_exclusions_body),
 CHALLENGE("semantic-lower-exclusions","Adding exclusions preserves lower count bounds",2,four_color_semantic_lower_exclusions_body),
 CHALLENGE("semantic-count-upper","A residual table length bounds the original fitting count",2,four_color_semantic_count_upper_body),
 CHALLENGE("semantic-count-drop-separated","A separated head can be dropped from a fitting count",2,four_color_semantic_count_drop_separated_body),
 CHALLENGE("map-quiz-move-live","Quiz moves send a live dart to a live dart",2,four_color_map_quiz_move_live_body),
 CHALLENGE("map-quiz-location-live","A sector location reached from a live anchor stays on its map",2,four_color_map_quiz_location_live_body),
 CHALLENGE("map-face-cycle-value","A bounded face-cycle read stays on the same face and preserves arity",2,four_color_map_face_cycle_value_body),
 CHALLENGE("map-face-cycle-start","A face-cycle starts with its live anchor",2,four_color_map_face_cycle_start_body),
 CHALLENGE("map-face-cycle-coordinate","Every dart on the face has a bounded readback coordinate",2,four_color_map_face_cycle_coordinate_body),
 CHALLENGE("map-face-cycle-index-readback","Reading a bounded face-cycle index and inverting returns that index",2,four_color_map_face_cycle_index_readback_body),
 CHALLENGE("map-face-cycle-transport-anchor","Facewise cycle transport sends the source anchor to the target anchor",2,four_color_map_face_cycle_transport_anchor_body),
 CHALLENGE("map-face-cycle-transport-point","Equal-arity facewise transport preserves membership arity and the face step",2,four_color_map_face_cycle_transport_point_body),
 CHALLENGE("map-face-cycle-step","Successive cyclic face-cycle reads follow the face permutation",2,four_color_map_face_cycle_step_body),
 CHALLENGE("map-quiz-permutation-laws","The map permutations satisfy the local quiz identities",2,four_color_map_quiz_permutation_laws_body),
 CHALLENGE("map-quiz-basic-transitions","Basic quiz sector transitions use the map permutations",2,four_color_map_quiz_basic_transitions_body),
 CHALLENGE("map-quiz-fan-inputs","The two additional fan entry moves reduce to the hat transitions",2,four_color_map_quiz_fan_inputs_body),
 CHALLENGE("map-quiz-basic-faces","Basic quiz moves read their designated spoke and hat faces",2,four_color_map_quiz_basic_faces_body),
 CHALLENGE("map-quiz-face-period-5","A quiz face of arity five returns after five face steps",2,four_color_map_quiz_face_period_5_body),
 CHALLENGE("map-quiz-face-period-6","A quiz face of arity six returns after six face steps",2,four_color_map_quiz_face_period_6_body),
 CHALLENGE("map-quiz-face-period-7","A quiz face of arity seven returns after seven face steps",2,four_color_map_quiz_face_period_7_body),
 CHALLENGE("map-quiz-face-period-8","A quiz face of arity eight returns after eight face steps",2,four_color_map_quiz_face_period_8_body),
 CHALLENGE("map-quiz-fan-wrap-5","A five-sector fan uses the fixed wrap transitions",2,four_color_map_quiz_fan_wrap_5_body),
 CHALLENGE("map-quiz-fan-wrap-6","A six-sector fan uses the fixed wrap transitions",2,four_color_map_quiz_fan_wrap_6_body),
 CHALLENGE("map-quiz-fan-wrap-7","A seven-sector fan uses the fixed wrap transitions",2,four_color_map_quiz_fan_wrap_7_body),
 CHALLENGE("map-quiz-fan-wrap-8","An eight-sector fan uses the fixed wrap transitions",2,four_color_map_quiz_fan_wrap_8_body),
 CHALLENGE("map-quiz-right-fan-faces","Right fan moves read their designated faces",2,four_color_map_quiz_right_fan_faces_body),
 CHALLENGE("map-quiz-left-fan-faces-6","Left fan moves of arity six read their designated faces",2,four_color_map_quiz_left_fan_faces_6_body),
 CHALLENGE("map-quiz-left-fan-faces-7","Left fan moves of arity seven read their designated faces",2,four_color_map_quiz_left_fan_faces_7_body),
 CHALLENGE("map-quiz-left-fan-faces-8","Left fan moves of arity eight read their designated faces",2,four_color_map_quiz_left_fan_faces_8_body),
 CHALLENGE("map-quiz-root-edges","Quiz root moves identify the designated edge dart",2,four_color_map_quiz_root_edges_body),
 CHALLENGE("map-quiz-inner-roots-5","The five-sector inner quiz root has the designated face and children",2,four_color_map_quiz_inner_roots_5_body),
 CHALLENGE("map-quiz-inner-roots-6","The six-sector inner quiz root has the designated face and children",2,four_color_map_quiz_inner_roots_6_body),
 CHALLENGE("map-quiz-inner-roots-7","The seven-sector inner quiz root has the designated face and children",2,four_color_map_quiz_inner_roots_7_body),
 CHALLENGE("map-quiz-inner-roots-8","The eight-sector inner quiz root has the designated face and children",2,four_color_map_quiz_inner_roots_8_body),
 CHALLENGE("map-degree-prefix-zero","The observed degree prefix starts at its chosen dart",2,four_color_map_degree_prefix_zero_body),
 CHALLENGE("map-degree-prefix-step","The next degree sector appends five observations",2,four_color_map_degree_prefix_step_body),
 CHALLENGE("map-degree-prefix-observations","The degree prefix projects to the actual observation list",2,four_color_map_degree_prefix_observations_body),
 CHALLENGE("map-degree-prefix-shape","A natural number of degree sectors has five observations per sector",2,four_color_map_degree_prefix_shape_body),
 CHALLENGE("map-degree-prefix-indexed-value","A sector coordinate is within the observation list and reads its actual degree",2,four_color_map_degree_prefix_indexed_value_body),
 CHALLENGE("map-degree-prefix-fit","Fit of a decoded prefix equals fit at every sector and its corresponding anchor",2,four_color_map_degree_prefix_fit_body),
 CHALLENGE("map-degree-prefix-anchor","An in-range degree sector starts at the corresponding map face-cycle dart",2,four_color_map_degree_prefix_anchor_body),
 CHALLENGE("map-degree-prefix-compose","A degree prefix advances the anchor and concatenates the two observation blocks",2,four_color_map_degree_prefix_compose_body),
 CHALLENGE("map-degree-prefix-period","Traversing one complete nonempty face returns to the starting dart",2,four_color_map_degree_prefix_period_body),
 CHALLENGE("map-degree-observations-split","Moving the anchor exchanges the two blocks of a full face observation word",2,four_color_map_degree_observations_split_body),
 CHALLENGE("map-degree-native-width","Native five-cell sector width agrees with integer repeated addition",1,four_color_map_degree_native_width_body),
 CHALLENGE("map-degree-observations-width","The actual observation list has five coordinates for each natural sector",2,four_color_map_degree_observations_width_body),
 CHALLENGE("discharge-box-width","Decoding a discharge part gives five coordinates per sector",1,four_color_discharge_box_width_body),
 CHALLENGE("discharge-box-prefix-shape","Decoded rows concatenate to a list with five coordinates per row",2,four_color_discharge_box_prefix_shape_body),
 CHALLENGE("discharge-box-prefix-indexed-value","A decoded box coordinate reads its original sector row",2,four_color_discharge_box_prefix_indexed_value_body),
 CHALLENGE("discharge-box-sector-read","Native flat box coordinates read their decoded sector rows",2,four_color_discharge_box_sector_read_body),
 CHALLENGE("discharge-box-prefix-cons","Decoding a bounded cons prefix separates its head sector",2,four_color_discharge_box_prefix_cons_body),
 CHALLENGE("discharge-box-cons","Decoding a cons gives its head sector followed by the decoded tail",2,four_color_discharge_box_cons_body),
 CHALLENGE("map-degree-prefix-head","The head observation sector advances the remaining prefix to the next face dart",2,four_color_map_degree_prefix_head_body),
 CHALLENGE("map-degree-observations-head","Degree observations separate their first sector and the observations at its face successor",2,four_color_map_degree_observations_head_body),
 CHALLENGE("discharge-box-fit-empty","The empty raw discharge part fits actual observations",1,four_color_discharge_box_fit_empty_body),
 CHALLENGE("discharge-box-fit-cons","A fitting decoded sector and fitting successor tail give a raw discharge fit",2,four_color_discharge_box_fit_cons_body),
 CHALLENGE("discharge-fit-count-cardinality","A discharge count counts the selected rule positions",2,four_color_discharge_fit_count_cardinality_body),
 CHALLENGE("discharge-fit-count-natural","A discharge count on a natural prefix is natural",2,four_color_discharge_fit_count_natural_body),
 CHALLENGE("map-discharge-outgoing-indices","Actual outgoing discharge counts fitting rule positions at the double face predecessor",2,four_color_map_discharge_outgoing_indices_body),
 CHALLENGE("map-discharge-incoming-bound","The incoming discharge count is bounded by the original-index converse count",2,four_color_map_discharge_incoming_bound_body),
 CHALLENGE("structure-subtract-remainder","Native subtraction below a natural endpoint returns its additive remainder",2,four_color_structure_subtract_remainder_body),
 CHALLENGE("discharge-rotation-indices","Inverse rotation moves the two consecutive observation blocks to their exchanged positions",2,four_color_discharge_rotation_indices_body),
 CHALLENGE("discharge-alignment-shift","The native alignment offset is the bounded cyclic double predecessor",2,four_color_discharge_alignment_shift_body),
 CHALLENGE("map-discharge-aligned-anchor","The native alignment offset reads the actual double face predecessor of a live site",2,four_color_map_discharge_aligned_anchor_body),
 CHALLENGE("map-discharge-aligned-fit","The native alignment transports fitting ranges to the actual reanchored observation word",2,four_color_map_discharge_aligned_fit_body),
 CHALLENGE("map-discharge-target-table-bound","The actual incoming count is bounded by the fitting native target table at its site",2,four_color_map_discharge_target_table_bound_body),
 CHALLENGE("discharge-catalog-validity","The fixed symmetrized discharge catalog consists of valid parts",2,four_color_discharge_catalog_validity_body),
 CHALLENGE("discharge-part-validation","Part validation is the ordinary conjunction of its sector checks",2,four_color_discharge_part_validation_body),
 CHALLENGE("discharge-rule-validation","Catalog validation is the ordinary conjunction of its part checks",2,four_color_discharge_rule_validation_body),
 CHALLENGE("hubcap-weight-sum-meaning","The native weight count is a finite integer sum of its rows",2,four_color_hubcap_weight_sum_body),
 CHALLENGE("hubcap-positive-sum-meaning","The native positive budget is a finite integer sum of its rows",2,four_color_hubcap_positive_sum_body),
 CHALLENGE("hubcap-negative-sum-meaning","The native negative budget is a finite integer sum of its rows",2,four_color_hubcap_negative_sum_body),
 CHALLENGE("hubcap-total-sum-meaning","The native signed score total is the finite integer sum of its face entries",2,four_color_hubcap_total_sum_body),
 CHALLENGE("presentation-degree-root","A successful scoped presentation with its checked initial part excludes positive charge at that degree",2,four_color_presentation_degree_root_body),
 CHALLENGE("map-initial-part-fits","The checked plain initial part fits exact observations of the corresponding minimal-map face",2,four_color_map_initial_part_fits_body),
 CHALLENGE("map-initial-sector-fits","The standard plain sector fits the actual initial map degrees",2,four_color_map_initial_sector_fits_body),
 CHALLENGE("uniform-charge-range","A scoped uniform outgoing cap of five excludes positive charge outside degree five through eleven",2,four_color_uniform_charge_range_body),
 CHALLENGE("uniform-source-unsupported","Outgoing discharge vanishes outside the checked rule-length support",2,four_color_uniform_source_unsupported_body),
 CHALLENGE("map-discharge-source-at-anchor","The site-two source table at a dart's double face predecessor counts its outgoing discharge",2,four_color_map_discharge_source_at_anchor_body),
 CHALLENGE("uniform-source-case-index","An arity inside checked support indexes its case at the difference from the lower endpoint",2,four_color_uniform_source_case_index_body),
 CHALLENGE("uniform-source-coverage","The checked source cases and rule support bound outgoing discharge at every live dart",1,four_color_uniform_source_coverage_body),
 CHALLENGE("map-discharge-charge-cap","A global outgoing cap of five bounds a face charge by sixty minus five times its arity",2,four_color_map_discharge_charge_cap_body),
 CHALLENGE("hubcap-weighted-aggregation","Exact double coverage and the checked budget imply a nonpositive hubcap charge",2,four_color_hubcap_weighted_aggregation_body),
 CHALLENGE("hubcap-count-score","Checked local bounds and entry shapes give the hubcap score premises",2,four_color_hubcap_count_score_body),
 CHALLENGE("hubcap-score-map","The scoped hubcap on actual scores bounds map discharge charge",2,four_color_hubcap_score_map_body),
 CHALLENGE("discharge-sector-box-same","Equal discharge sector fields give equal normalized decoded intervals",2,four_color_discharge_sector_box_same_body),
 CHALLENGE("discharge-part-box-same","Discharge part equality preserves the decoded degree box",2,four_color_discharge_part_box_same_body),
 CHALLENGE("discharge-source-normalized","The source filter uses only the normalized hub size",2,four_color_discharge_source_normalized_body),
 CHALLENGE("discharge-target-normalized","The target filter uses only the normalized hub size",2,four_color_discharge_target_normalized_body),
 CHALLENGE("discharge-align-normalized","The local table alignment uses only the normalized hub and site",2,four_color_discharge_align_normalized_body),
 CHALLENGE("discharge-score-count-bound","A natural target-count upper bound and exact source count imply the signed score bound",2,four_color_discharge_score_count_bound_body),
 CHALLENGE("map-discharge-local-score","The local count conclusion bounds the signed scores at one or two actual face sites",2,four_color_map_discharge_local_score_body),
 CHALLENGE("map-discharge-score-position","Each native score word entry is the actual score at the corresponding face dart",2,four_color_map_discharge_score_position_body),
 CHALLENGE("map-discharge-charge-same-face","The actual discharge charge agrees at live anchors of the same face",2,four_color_map_discharge_charge_same_face_body),
 CHALLENGE("discharge-mirror-prefix","A native mirror prefix appends one sector for each bounded row",2,four_color_discharge_mirror_prefix_body),
 CHALLENGE("discharge-mirror-rows","The native typed mirror is a length-preserving list with exact bounded row reads",1,four_color_discharge_mirror_rows_body),
 CHALLENGE("map-discharge-mirror-rays","The same spoke and the preceding native mirrored hat give the original two degrees",2,four_color_map_discharge_mirror_rays_body),
 CHALLENGE("map-discharge-mirror-cycle","The native mirror face cycle starting at the predecessor gives the original cycle in reverse order",2,four_color_map_discharge_mirror_cycle_body),
 CHALLENGE("map-discharge-mirror-fan","A mirror fan ray reads the original degree at the complementary spoke index",2,four_color_map_discharge_mirror_fan_body),
 CHALLENGE("map-discharge-mirror-fit","Exact fitting of a reflected typed part transports to the native mirror and its preceding anchor",2,four_color_map_discharge_mirror_fit_body),
 CHALLENGE("discharge-comparison-rows","A native typed comparison of two equal-width parts at code two compares every sector at code two",2,four_color_discharge_comparison_rows_body),
 CHALLENGE("discharge-comparison-minimum","The minimum of two bounded comparison codes is bounded and attains two only when both inputs do",2,four_color_discharge_comparison_minimum_body),
 CHALLENGE("discharge-comparison-sector","Code two implies containment of the spoke, hat and every active target fan range",2,four_color_discharge_comparison_sector_body),
 CHALLENGE("discharge-comparison-cell","A typed sector comparison with code two transports each decoded cell fit",2,four_color_discharge_comparison_cell_body),
 CHALLENGE("discharge-comparison-box","A typed part comparison with code two transports fit at equal widths",2,four_color_discharge_comparison_box_body),
 CHALLENGE("discharge-rotation-predecessor","The native rotation cut at the preceding width reads one cyclic predecessor",2,four_color_discharge_rotation_predecessor_body),
 CHALLENGE("discharge-reflect-prefix","The native five-step reflected prefix has its length and exact bounded rows",2,four_color_discharge_reflect_prefix_body),
 CHALLENGE("discharge-reflect-rows","The native five-step reflected part preserves its width and has exact bounded rows",1,four_color_discharge_reflect_rows_body),
 CHALLENGE("discharge-reflect-indexed-row","A bounded reflected sector reads the original sector five cyclic predecessors earlier",2,four_color_discharge_reflect_indexed_row_body),
 CHALLENGE("discharge-reflect-valid","The native five-step rotation preserves typed-part validity",1,four_color_discharge_reflect_valid_body),
 CHALLENGE("discharge-cyclic-predecessor-inverse","The native predecessor undoes a bounded native successor",2,four_color_discharge_cyclic_predecessor_inverse_body),
 CHALLENGE("map-discharge-prefix-face-advance","Changing the prefix anchor by one face step advances the prefix cursor by one face step",2,four_color_discharge_prefix_face_advance_body),
 CHALLENGE("map-discharge-prefix-predecessor-site","A bounded cyclic predecessor at the advanced anchor keeps the same actual degree-sector dart",2,four_color_discharge_prefix_predecessor_site_body),
 CHALLENGE("map-discharge-reflect-fit","The native five right rotations match exact fit at the five-step advanced face anchor",2,four_color_discharge_reflect_fit_body),
 CHALLENGE("discharge-fit-count-cons","The exact map fit count adds the head's contribution to its tail count",2,four_color_discharge_count_cons_body),
 CHALLENGE("discharge-fit-count-concat","The exact map fit count adds over concatenated blocks",2,four_color_discharge_count_concat_body),
 CHALLENGE("discharge-fit-count-empty","The empty list contributes zero exact map fits",2,four_color_discharge_count_empty_body),
 CHALLENGE("discharge-comparison-map-fit","Typed comparison containment transports exact fit between normalized parts of equal width",2,four_color_discharge_comparison_map_fit_body),
 CHALLENGE("map-discharge-fit-selectors","Exact map fit at an anchor depends on the carrier and its edge and face graphs",2,four_color_map_discharge_fit_selectors_body),
 CHALLENGE("map-discharge-mirror-field-pairs","The outgoing mirror has inverse face graphs and double reflection preserves the observations' map fields",1,four_color_discharge_mirror_field_pairs_body),
 CHALLENGE("map-discharge-mirror-block-sites","The two native outgoing anchors correspond under the five-step rule reflection",2,four_color_discharge_mirror_block_sites_body),
 CHALLENGE("map-discharge-mirror-block-fit","The original and rotated mirror rules exchange exact fits at the two native outgoing anchors",2,four_color_discharge_mirror_block_fit_body),
 CHALLENGE("map-discharge-mirror-block-count","Each native one-or-two-entry symmetrized rule block contributes equally on the reflected map",2,four_color_discharge_mirror_block_count_body),
 CHALLENGE("map-discharge-sym-prefix-count","A prefix of valid base rules contributes the same exact fit count after map reflection",2,four_color_discharge_sym_prefix_count_body),
 CHALLENGE("map-discharge-outgoing-fit-count","Outgoing charge counts exact fits of the full symmetrized part list",2,four_color_discharge_outgoing_native_count_body),
 CHALLENGE("map-discharge-outgoing-mirror","The native outgoing count is unchanged by map reflection at the same dart",2,four_color_discharge_outgoing_mirror_body),
 CHALLENGE("map-discharge-score-mirror","The native score at a dart is preserved by reflection",2,four_color_discharge_score_mirror_body),
 CHALLENGE("map-discharge-charge-congruent-faces","Two live enumerations of the same face with pointwise equal scores give equal actual charge",2,four_color_discharge_charge_congruent_faces_body),
 CHALLENGE("map-discharge-charge-mirror","The native face charge is preserved by reflection at the same dart",2,four_color_discharge_charge_mirror_body),
 CHALLENGE("discharge-base-validity","Every bounded position of the fixed base catalog is a valid typed part",1,four_color_discharge_base_validity_body),
 CHALLENGE("discharge-mirror-indices","The native mirror reads the reverse row and its bounded cyclic successor",2,four_color_discharge_mirror_indices_body),
 CHALLENGE("discharge-mirror-fields","The native typed mirror row reads its exact spoke, adjacent hat and reversed active fan fields",2,four_color_discharge_mirror_fields_body),
 CHALLENGE("discharge-mirror-row-valid","A bounded mirrored row of a valid typed part is a valid sector",2,four_color_discharge_mirror_row_valid_body),
 CHALLENGE("discharge-mirror-valid","Native typed reflection preserves valid discharge parts",1,four_color_discharge_mirror_valid_body),
 CHALLENGE("map-discharge-source-table","The native source table fitting count equals outgoing discharge at its site",2,four_color_map_discharge_source_table_body),
 CHALLENGE("map-discharge-source-table-exact","Valid catalog entries make the source table count equal to actual outgoing discharge at its site",2,four_color_map_discharge_source_table_exact_body),
 CHALLENGE("map-discharge-raw-fit-full","Raw discharge fits extend through the full face with padded intervals",2,four_color_map_discharge_raw_fit_full_body),
 CHALLENGE("discharge-source-table-count","The aligned source-table count selects fitting original rule indices",2,four_color_discharge_source_table_count_body),
 CHALLENGE("discharge-target-table-count","The aligned target-table count selects fitting original converse indices",2,four_color_discharge_target_table_count_body),
 CHALLENGE("map-discharge-outgoing-natural","Actual outgoing discharge is a natural count",2,four_color_map_discharge_outgoing_natural_body),
 CHALLENGE("map-discharge-outgoing-anchor","The actual outgoing anchor is live and lies on the same face",2,four_color_map_discharge_outgoing_anchor_body),
 CHALLENGE("discharge-map-exact-fit-observations","An exact rule fit is its sector count and its decoded degree fit",2,four_color_discharge_map_exact_fit_observations_body),
 CHALLENGE("discharge-map-fit-sector","An exact rule fit constrains each live decoded sector observation",2,four_color_discharge_map_fit_sector_body),
 CHALLENGE("map-discharge-converse-anchor","Crossing the scored edge gives a live converse anchor on its mate face",2,four_color_map_discharge_converse_anchor_body),
 CHALLENGE("discharge-part-positive","A list whose normalized discharge part is nonempty is valid and equals its normalization",1,four_color_discharge_part_positive_body),
 CHALLENGE("discharge-valid-sector","Each bounded sector of a valid discharge rule satisfies the native sector constraints",2,four_color_discharge_valid_sector_body),
 CHALLENGE("discharge-converse-spoke-range","The converse hub range follows from the source spoke and native c5 sector constraints",2,four_color_discharge_converse_spoke_range_body),
 CHALLENGE("discharge-converse-range","A fitted rule meets its converse hub range across an edge between faces of size at least five",2,four_color_discharge_converse_range_body),
 CHALLENGE("map-discharge-converse-range","In a minimal map an exact rule fit meets its converse range at the reanchored edge mate",2,four_color_map_discharge_converse_range_body),
 CHALLENGE("discharge-plain-sector-fit","A plain discharge sector fits when its actual spoke and hat degrees fit",2,four_color_discharge_plain_sector_fit_body),
 CHALLENGE("discharge-sector-in-range","An in-range source sector reads the original raw rule row",2,four_color_discharge_sector_in_range_body),
 CHALLENGE("discharge-sector-fields","Decoding retains the original active fields of a discharge sector",1,four_color_discharge_sector_fields_body),
 CHALLENGE("discharge-sector-valid-fields","A valid raw sector has its checked tag, width, all field constraints and the typed spoke interval",1,discharge_sector_valid_fields),
 CHALLENGE("discharge-part-valid-rows","A discharge part is valid exactly when every bounded sector is valid",1,discharge_part_valid_rows),
 CHALLENGE("discharge-sector-fit-active","Fitting the active fields is sufficient for a decoded sector to fit",2,four_color_discharge_sector_fit_active_body),
 CHALLENGE("discharge-map-sector-constraints","An actual source rule fit gives the raw active fields at each bounded sector",2,four_color_discharge_map_sector_constraints_body),
 CHALLENGE("discharge-fit-source-rule","An exact fitted rule on a face of size at least five is its own valid normalization",2,four_color_discharge_fit_source_rule_body),
 CHALLENGE("discharge-converse-c5-fit","The raw c5 suffix fits with the first hat supplied by c4 and the required face sizes",2,four_color_discharge_converse_c5_fit_body),
 CHALLENGE("map-discharge-converse-c5-fit","The c5 suffix of a fitted rule in a minimal map fits at its target anchor given the c4 hat fit",2,four_color_map_discharge_converse_c5_fit_body),
 CHALLENGE("map-discharge-c4-rotations","Fixed c4 and c5 face comparisons follow from the minimal-map permutations",2,four_color_map_discharge_c4_rotations_body),
 CHALLENGE("map-discharge-c4-faces","Each c4 sector coordinate reads its designated original face",2,four_color_map_discharge_c4_faces_body),
 CHALLENGE("map-discharge-c4-wrap-5","A degree-five spoke makes the c5 hat read the original sector-one hat",2,four_color_map_discharge_c4_wrap_5_body),
 CHALLENGE("map-discharge-c4-wrap-6","A degree-six spoke makes the c5 hat read the original sector-one first fan",2,four_color_map_discharge_c4_wrap_6_body),
 CHALLENGE("map-discharge-c4-wrap-7","A degree-seven spoke makes the c5 hat read the original sector-one second fan",2,four_color_map_discharge_c4_wrap_7_body),
 CHALLENGE("map-discharge-c12-faces","The two c12 sectors read the designated original faces",2,four_color_map_discharge_c12_faces_body),
 CHALLENGE("map-discharge-c12-wrap-5","A degree-five spoke identifies the original sector-four hat with the second c12 hat",2,four_color_map_discharge_c12_wrap_5_body),
 CHALLENGE("map-discharge-c12-wrap-6","A degree-six spoke gives the original sector-four hat at the first c12 fan",2,four_color_map_discharge_c12_wrap_6_body),
 CHALLENGE("map-discharge-c12-wrap-7","A degree-seven spoke gives the original sector-four hat at the second c12 fan",2,four_color_map_discharge_c12_wrap_7_body),
 CHALLENGE("map-discharge-converse-c4-fit","The c4 constructor supplies the c5 hat fit and extends any fitting suffix",2,four_color_map_discharge_converse_c4_fit_body),
 CHALLENGE("map-discharge-converse-c3-fit","The c3 constructor prepends its fitted sector when its supplied hat and suffix fit",2,four_color_map_discharge_converse_c3_fit_body),
 CHALLENGE("map-discharge-converse-c12-fit","The c12 constructor supplies the c3 hat and adds two fitting sectors at the converse anchor",2,four_color_map_discharge_converse_c12_fit_body),
 CHALLENGE("map-discharge-converse-fit","An exact rule fit gives the raw converse part fit and hub range at the reanchored edge mate",2,four_color_map_discharge_converse_fit_body),
 CHALLENGE("map-discharge-face-step","A face successor is live and on the original face of its finite map dart",2,four_color_map_discharge_face_step_body),
 CHALLENGE("map-discharge-face-back","The live face predecessor advances back to the original dart",2,four_color_map_discharge_face_back_body),
 CHALLENGE("map-discharge-converse-outgoing-site","The converse of an incoming rule reanchors at this site's outgoing rule position",2,four_color_map_discharge_converse_outgoing_site_body),
 CHALLENGE("map-discharge-converse-advance","The two face successors of the converse anchor return to the reanchored edge mate",2,four_color_map_discharge_converse_advance_body),
 CHALLENGE("map-degree-cell-fits","An exact map fit puts its ambient observation in the quiz cell interval",2,four_color_map_degree_cell_fits_body),
 CHALLENGE("map-degree-cell-arity","A positive quiz cell arity reads the actual degree observation",2,four_color_map_degree_cell_arity_body),
 CHALLENGE("map-degree-match-hub-natural","A checked quiz match has a natural hub size",1,four_color_map_degree_match_hub_natural_body),
 CHALLENGE("map-degree-quiz-exact-arity","A positive exact quiz arity equals the natural degree in its interval",2,four_color_map_degree_quiz_exact_arity_body),
 CHALLENGE("map-degree-sector-next","The native next sector is the bounded cyclic successor",2,four_color_map_degree_sector_next_body),
 CHALLENGE("map-degree-sector-prev","The native previous sector is the bounded inverse of the next sector",2,four_color_map_degree_sector_prev_body),
 CHALLENGE("map-degree-sector-locations","Native next and previous sectors follow the actual map face cycle",2,four_color_map_degree_sector_locations_body),
 CHALLENGE("map-degree-quiz-fan-values","An active quiz fan records an exact spoke degree and its offset from five",2,four_color_map_degree_quiz_fan_values_body),
 CHALLENGE("map-degree-location-range","The positive quiz range equals the actual face arity of its location",2,four_color_map_degree_location_range_body),
 CHALLENGE2("map-degree-location-left","A nonempty native left step is typed and follows the corresponding actual map move",2,four_color_map_degree_location_left_body),
 CHALLENGE2("map-degree-location-right","A nonempty native right step is typed and follows the corresponding actual map move",2,four_color_map_degree_location_right_body),
 CHALLENGE("map-degree-range-nonnil","A positive quiz range refers to a nonempty location kind",2,four_color_map_degree_range_nonnil_body),
 CHALLENGE("map-degree-match-root-edge","A checked quiz root pair crosses an actual ambient edge",2,four_color_map_degree_match_root_edge_body),
 CHALLENGE("map-degree-match-visit","An active matched row visits a live ambient dart with the checked degree",2,four_color_quiz_checked_map_visit_body),
 CHALLENGE("map-degree-match-active-start","An active quiz row has a bounded nonnil start location and a positive test range",2,four_color_quiz_checked_map_start_body),
 CHALLENGE_V("map-degree-match-visit-motion","An active ambient visit is the checked native move from its live start dart",2,four_color_quiz_checked_map_visit_motion_body,".v2"),
 CHALLENGE("quiz-checked-match-rows","A checked match satisfies every bounded location row",1,four_color_quiz_checked_match_rows_body),
 CHALLENGE("quiz-checked-source-local","The full quiz check implies its local tree and cover check",1,four_color_quiz_checked_source_local_body),
 CHALLENGE("quiz-checked-source-rows","A locally checked source quiz satisfies its bounded node and cover rows",1,four_color_quiz_checked_source_rows_body),
 CHALLENGE("quiz-checked-same-location","Matching both quiz location coordinates preserves their actual dart",2,four_color_quiz_checked_same_location_body),
 CHALLENGE("quiz-checked-face-cardinality","The selected quiz rows have cardinality one on kernel faces and zero outside",2,four_color_quiz_checked_face_cardinality_body),
 CHALLENGE("quiz-checked-face-index","The chosen bounded source-face row is its unique active quiz row",2,four_color_quiz_checked_face_index_body),
 CHALLENGE("quiz-checked-source-visit","An active source quiz row visits the actual bounded dart with its declared arity",2,four_color_quiz_checked_source_visit_body),
 CHALLENGE("quiz-checked-source-start","Each checked source row starts at a live source dart",2,four_color_quiz_checked_source_start_body),
 CHALLENGE("quiz-checked-face-assignment","A source kernel dart is assigned to the active quiz row visiting its face",2,four_color_quiz_checked_face_assignment_body),
 CHALLENGE("quiz-checked-row-index","Each active quiz row is recovered at its source visit dart",2,four_color_quiz_checked_row_index_body),
 CHALLENGE_V("quiz-occurrence-point","The selected face transport is live, commutes with faces and preserves arity at source kernel darts",2,four_color_quiz_occurrence_point_body,".v2"),
 CHALLENGE_V("quiz-occurrence-face-morphism","The quiz occurrence graph has the source carrier as domain and satisfies typing, face and arity axioms",2,four_color_quiz_occurrence_face_morphism_body,".v2"),
 CHALLENGE_V("quiz-occurrence-visit-image","The occurrence graph sends each active source visit to the matching ambient visit",2,four_color_quiz_occurrence_visit_image_body,".v2"),
 CHALLENGE_V("quiz-occurrence-roots","The two checked root visits lie in the source kernel and are the two darts of a central edge",2,four_color_quiz_occurrence_roots_body,".v2"),
 CHALLENGE("quiz-occurrence-child-left","The native left-child relations describe the same source and ambient rotations",2,four_color_quiz_occurrence_child_left_body),
 CHALLENGE("quiz-occurrence-child-right","The native right-child relations describe the same source and ambient rotations",2,four_color_quiz_occurrence_child_right_body),
 CHALLENGE("quiz-checked-row-parent","Each bounded nonroot quiz row has an actual parent at a strictly higher row index",2,four_color_quiz_checked_row_parent_body),
 CHALLENGE("map-quiz-corner-moves","Face-edge corners of the quiz moves are given by the map rotation products",2,four_color_map_quiz_corner_moves_body),
 CHALLENGE("map-quiz-corner-cubic","At a cubic quiz corner the other face successor is the next node dart",2,four_color_map_quiz_corner_cubic_body),
 CHALLENGE("map-quiz-face-cubic-rotation","A face successor at a cubic node is the double node step after the edge",2,four_color_map_quiz_face_cubic_rotation_body),
 CHALLENGE_V("map-quiz-corner-extension","A central attachment supplies child corners supported on the three incident faces",2,four_color_map_quiz_corner_extension_body,".v2"),
 CHALLENGE("map-quiz-root-seed","The right step from a paired root edge has the initial kernel corner",2,four_color_map_quiz_root_seed_body),
 CHALLENGE("quiz-occurrence-row-attachment","The actual checked row attaches along a central edge and supplies its virtual child corners",2,four_color_quiz_occurrence_row_attachment_body),
 CHALLENGE("quiz-occurrence-child-attachment","A parent corner passes to the actual checked child with both face supports",2,four_color_quiz_occurrence_child_attachment_body),
 CHALLENGE("quiz-occurrence-left-root-child","A child of the left root takes its first corner from the two root faces",2,four_color_quiz_occurrence_left_root_child_body),
 CHALLENGE("quiz-occurrence-right-root-child","A child of the right root takes its first corner from the two root faces",2,four_color_quiz_occurrence_right_root_child_body),
 CHALLENGE("quiz-occurrence-forest","Each active row is a checked root or inherits a paired kernel corner",2,four_color_quiz_occurrence_forest_body),
 CHALLENGE("quiz-occurrence-central-cover","The matched quiz visits cover each kernel face with a central dart",2,four_color_quiz_occurrence_central_cover_body),
 CHALLENGE("quiz-source-suffix-end","Removing the entire index ordinal leaves the two root faces",2,four_color_quiz_source_suffix_end_body),
 CHALLENGE("quiz-source-suffix-step","A suffix adds the active face at its first index",2,four_color_quiz_source_suffix_step_body),
 CHALLENGE("quiz-source-suffix-entry","An active index in the suffix contributes its actual source face",2,four_color_quiz_source_suffix_entry_body),
 CHALLENGE("quiz-source-suffix-monotone","Moving the suffix start downward retains its visited faces",2,four_color_quiz_source_suffix_monotone_body),
 CHALLENGE("quiz-occurrence-supported-corners","The inherited corner belongs to the later visited faces and the roots",2,four_color_quiz_occurrence_supported_corners_body),
 CHALLENGE("quiz-occurrence-suffix-kernel","The union of all visited faces, including the two roots, is the source kernel",2,four_color_quiz_occurrence_suffix_kernel_body),
 CHALLENGE("quiz-occurrence-connected","The central darts of the actual matched kernel are R-link connected",2,four_color_quiz_occurrence_connected_body),
 CHALLENGE("quiz-match-occurrence","An exact observed fit and checked quiz give an actual configuration occurrence",2,four_color_quiz_match_occurrence_body),
 CHALLENGE("quiz-source-check-factors","Quiz validation combines exactly the structural check and local quiz obligations",2,four_color_quiz_source_check_factors_body),
 CHALLENGE("structure-quiz-face-view","A checked structural face row identifies its orbit head, arity and ring-kernel membership",1,four_color_structure_quiz_face_view_body),
 CHALLENGE2("structure-quiz-rotations","Checked source rotations have bounded reads and agree with the actual map",1,four_color_structure_quiz_rotations_body),
 CHALLENGE("structure-quiz-face-count","The checked quiz face counter counts its selected question indices",2,four_color_structure_quiz_face_count_body),
 CHALLENGE("structure-quiz-parent-count","The checked quiz parent counter counts its selected question indices",2,four_color_structure_quiz_parent_count_body),
 CHALLENGE("map-degree-sector-shape","Full degree observations have the designated sector shape",2,four_color_map_degree_sector_shape_body),
 CHALLENGE("map-degree-sector-reads","The five sector cells read the arities of their spoke, hat and fan faces",2,four_color_map_degree_sector_reads_body),
 CHALLENGE("part-fit-universal-range","The padded interval accepts every observation",2,part_fit_universal_range),
 CHALLENGE("part-fit-same-range","Equal normalized endpoints preserve interval fit",2,part_fit_same_range),
 CHALLENGE("part-fit-at","A fitting box satisfies every padded coordinate",2,part_fit_at),
 CHALLENGE("part-fit-present","A fitting box satisfies the raw range at every present index",2,part_fit_present),
 CHALLENGE("part-fit-rows","A fitting box satisfies exactly its bounded coordinate tests",2,part_fit_rows),
 CHALLENGE("part-fit-cons","Cons box fit separates the head and tail observations",2,part_fit_cons),
 CHALLENGE("part-fit-concat","Matching fitting blocks concatenate at their common boundary",2,part_fit_concat),
 CHALLENGE("part-fit-concat-split","Fit of concatenated matching-width blocks is equivalent to fit in both blocks",2,part_fit_concat_split),
 CHALLENGE("part-fit-observations","A fitting box satisfies its padded ranges on an observation word",2,four_color_part_observation_fit_body),
 CHALLENGE("part-fit-observation-prefix","Observation fit restricts to a prefix and extends beyond the box's width",2,four_color_part_observation_prefix_body),
 CHALLENGE("part-fit-native-alignment","The native padded alignment fits precisely when the raw box fits the exchanged observation blocks",2,four_color_part_fit_native_alignment_body),
 CHALLENGE("part-fit-meet-prefix","The intersection list reads each processed row in reverse order",2,part_fit_meet_prefix),
 CHALLENGE("local-table-prefix","The native aligned rule table prepends its processed rows",2,local_table_prefix),
 CHALLENGE("local-align-prefix","The native aligned box prepends its processed coordinates",2,local_align_prefix),
 CHALLENGE("local-table-map","The native rule table maps decoded alignment over the original rule list",2,local_table_map),
 CHALLENGE("box-align-length","The native aligned box has five cells per sector",2,local_aligned_length),
 CHALLENGE("box-align-at","A native aligned coordinate reads the padded inverse rotation",2,local_aligned_at),
 CHALLENGE("box-align-range","A native aligned range reads the padded inverse rotation",2,local_aligned_range),
 CHALLENGE("part-fit-match-prefix","The match-box list reads each processed row in reverse order",2,part_fit_match_prefix),
 CHALLENGE("part-fit-typed-split-prefix","A typed split prefix is a list with the prepended sectors in reverse order",2,part_fit_typed_split_prefix),
 CHALLENGE("part-fit-typed-split-read","A bounded typed split read updates exactly the selected sector",2,part_fit_typed_split_read),
 CHALLENGE("part-fit-typed-split-update","A good typed split preserves list shape and updates precisely its selected sector",2,part_fit_typed_split_update),
 CHALLENGE("discharge-typed-split-fields","The typed sector update writes only its selected raw interval and retains all five field positions",2,discharge_typed_split_fields),
 CHALLENGE("discharge-typed-split-intervals","At degree at least five the native typed masks characterize the two sides of the cut",2,discharge_typed_split_intervals),
 CHALLENGE("discharge-typed-split-valid-intervals","A checked strict typed cut retains validity of the selected range in both branches",2,discharge_typed_split_valid_intervals),
 CHALLENGE("discharge-typed-split-retained-location","A checked retained constructor changes an active location and restricts spoke updates to plain sectors",2,discharge_typed_split_retained_location),
 CHALLENGE("discharge-typed-split-retained-sector","Updating a retained constructor with a checked split preserves sector validity",2,discharge_typed_split_retained_sector),
 CHALLENGE("discharge-typed-split-sector-valid","Every checked local typed split produces a valid sector",2,discharge_typed_split_sector_valid),
 CHALLENGE("discharge-typed-split-retained-part","A checked part split retaining the constructor produces a valid normalized part",2,discharge_typed_split_retained_part),
 CHALLENGE("discharge-typed-split-part-shape","A checked typed split has normalized input and valid normalized output",2,discharge_typed_split_part_shape),
 CHALLENGE("discharge-typed-split-good-round","The native typed part check is a rounded proposition",2,discharge_typed_split_good_round),
 CHALLENGE("discharge-typed-split-good-sector-round","The native typed sector check is a rounded proposition",2,discharge_typed_split_good_sector_round),
 CHALLENGE("discharge-typed-split-opposite","The other typed branch preserves the check and reverses the low-side flag",2,discharge_typed_split_opposite),
 CHALLENGE("discharge-typed-split-valid-part","A checked typed update with a valid selected sector gives a valid part",2,discharge_typed_split_valid_part),
 CHALLENGE("map-discharge-sector-minimum","The five actual sector observations all fit the unbounded degree range starting at five",2,map_discharge_sector_minimum),
 CHALLENGE("map-discharge-sector-cut","The updated interval at a selected actual observation fits exactly on its side of the cut",2,map_discharge_sector_cut),
 CHALLENGE("map-discharge-sector-raw-cell","At a valid sector on an actual map the decoded and raw coordinate fits agree",2,map_discharge_sector_raw_cell),
 CHALLENGE("map-discharge-typed-split-cell","At an actual hub a valid typed sector update adds the chosen cut precisely at its selected coordinate",2,map_discharge_typed_split_cell),
 CHALLENGE("map-discharge-typed-retained-fit","A checked retaining split fits the actual sector exactly when the original sector fits on the selected side",2,map_discharge_typed_retained_fit),
 CHALLENGE("map-discharge-typed-sector-fit","With valid sectors on both sides the typed split adds exactly the selected degree cut",2,map_discharge_typed_sector_fit),
 CHALLENGE("map-discharge-typed-split-fit","A checked typed split fits the whole actual part exactly on the chosen side",2,map_discharge_typed_split_fit),
 CHALLENGE("discharge-part-normal","A valid typed list is fixed by discharge normalization",1,discharge_part_normal),
 CHALLENGE("presentation-typed-part-fit","A normalized typed part has the exact presentation fit at its checked hub",2,presentation_typed_part_fit),
 CHALLENGE("presentation-typed-split-fit","A checked typed split restricts the presentation fit to the selected degree branch",2,presentation_typed_split_fit),
 CHALLENGE("presentation-typed-split-cover","The two directions of a checked typed split cover the parent box",1,presentation_typed_split_cover),
 CHALLENGE("presentation-typed-split-force","Forcedness transfers to the first typed branch with its exact base fallback",2,presentation_typed_split_force),
 CHALLENGE("discharge-typed-promotion-range","An exact degree-six through degree-eight spoke determines its positive native fan rank and typed interval",1,discharge_typed_promotion_range),
 CHALLENGE("discharge-typed-promotion-location","A checked promotion exposes an active fan at the new rank and preserves its exact spoke",2,discharge_typed_promotion_location),
 CHALLENGE("discharge-typed-promotion-sector","Updating a checked plain sector by promoting a fan preserves sector validity",2,discharge_typed_promotion_sector),
 CHALLENGE("part-fit-match-boxes-read","The full exclusion list reads each match box at its original index",2,part_fit_match_boxes_read),
 CHALLENGE("part-fit-meet-shape","A box intersection has the length of its left operand",2,part_fit_meet_shape),
 CHALLENGE("part-fit-meet-at","A present intersection coordinate is the intersection of its padded ranges",2,part_fit_meet_at),
 CHALLENGE("part-fit-meet-left","A fitting intersection satisfies its left operand",2,part_fit_meet_left),
 CHALLENGE("part-fit-meet-right","A fitting intersection satisfies its right operand within the left width",2,part_fit_meet_right),
 CHALLENGE("part-fit-meet-both","An observation fitting both boxes fits their intersection",2,part_fit_meet_both),
 CHALLENGE("box-meet-at","Total raw lookup of a box intersection",2,box_meet_at),
 CHALLENGE("box-meet-range","Total padded lookup of a box intersection",2,box_meet_range),
 CHALLENGE("box-meet-range-unrestricted","An unrestricted second coordinate gives the normalized first range",2,box_meet_range_unrestricted),
 CHALLENGE("part-fit-mask-profile","A natural-index range mask has one selected row and all earlier rows unrestricted",2,part_fit_mask_profile),
 CHALLENGE("part-fit-mask-from-range","A range mask fits when the selected observation lies in its range",2,part_fit_mask_from_range),
 CHALLENGE("semantic-cover-masks","Complementary masks cover a box at a bounded coordinate",2,semantic_cover_masks),
 CHALLENGE("box-mask-length","A mask at a natural position ends at that position",2,box_mask_length),
 CHALLENGE("box-mask-list","A mask at a natural position is a list",2,box_mask_list),
 CHALLENGE("box-mask-at","Total raw lookup of a mask with a natural position",2,box_mask_at),
 CHALLENGE("box-mask-range","Total padded lookup of a mask with a natural position",2,box_mask_range),
 CHALLENGE("part-fit-subset","Padded box containment preserves fitting observations",2,part_fit_subset),
 CHALLENGE("part-fit-same-box","Coordinatewise equality preserves box fit in both directions",2,part_fit_same_box),
 CHALLENGE2("part-fit-split-check","The native kind-three split checks its index and paired interval rows",1,part_fit_split_check),
 CHALLENGE("part-fit-rotation-check","The native kind-four rotation checks its cut, widths and rotated interval rows",1,part_fit_rotation_check),
 CHALLENGE("part-fit-checked-rotation","A checked left rotation fits the exchanged observation blocks",2,part_fit_checked_rotation),
 CHALLENGE("part-fit-split","The checked low and high boxes characterize both sides of a degree-box split",2,part_fit_split),
 CHALLENGE("presentation-forced-reflexive","A presentation box forces itself",2,four_color_presentation_forced_reflexive_body),
 CHALLENGE("presentation-forced-transitive","Presentation forces compose",2,four_color_presentation_forced_transitive_body),
 CHALLENGE("presentation-success-pullback","A forced box transports presentation success",2,four_color_presentation_success_pullback_body),
 CHALLENGE("presentation-forced-from-success","Success gives any forced conclusion",2,four_color_presentation_forced_from_success_body),
 CHALLENGE("presentation-obligation-weaken","A stronger presentation hypothesis preserves an obligation",2,four_color_presentation_obligation_weaken_body),
 CHALLENGE("presentation-cover-success","A presentation cover combines successful branches",2,four_color_presentation_cover_success_body),
 CHALLENGE("presentation-cover-forced-right","A presentation cover transports the right force",2,four_color_presentation_cover_forced_right_body),
 CHALLENGE("presentation-plain-split-fit","A checked plain split restricts actual fitting to its low or high branch",2,four_color_presentation_plain_split_fit_body),
 CHALLENGE("presentation-plain-split-cover","The two checked plain branches cover every fitting valid hub",2,four_color_presentation_plain_split_cover_body),
 CHALLENGE("presentation-plain-split-force","A common checked cut preserves the base-to-box force on either branch",2,four_color_presentation_plain_split_force_body),
 CHALLENGE("presentation-asymmetric-split","A successful first branch supplies the second branch's scoped hypothesis",2,four_color_presentation_asymmetric_split_body),
 CHALLENGE("presentation-hypotheses-empty","An empty presentation hypothesis list holds",2,four_color_presentation_hypotheses_empty_body),
 CHALLENGE("presentation-hypotheses-cons","A presentation hypothesis list separates its first clause",2,four_color_presentation_hypotheses_cons_body),
 CHALLENGE("presentation-hypotheses-same","Equal normalized label lists express the same presentation hypotheses",2,four_color_presentation_hypotheses_same_body),
 CHALLENGE2("presentation-step-plain-split","A native plain split step follows from its immediate child obligations",2,four_color_presentation_plain_step_body),
 CHALLENGE2("presentation-step-typed-split","A native typed split step follows from its immediate child obligations including fallback",2,four_color_presentation_typed_step_body),
 CHALLENGE2("presentation-step-plain-native","The native guarded equation for a plain presentation split step",2,four_color_presentation_plain_step_equation_body),
 CHALLENGE2("presentation-step-typed-native","The native guarded equation for a typed presentation split step",2,four_color_presentation_typed_step_equation_body),
 CHALLENGE("presentation-step-label-reuse","A scoped label provides success of its cited base",2,four_color_presentation_label_reuse_body),
 CHALLENGE("presentation-step-local-rotation","A rotated scoped reuse is sound at the reanchored hub",2,four_color_presentation_local_rotation_body),
 CHALLENGE("presentation-step-local-mirror","A mirrored scoped reuse is sound at the reflected and reanchored hub",2,four_color_presentation_local_mirror_body),
 CHALLENGE("presentation-step-closed-rotation","A rotated reuse of a closed proved node is sound",2,four_color_presentation_closed_rotation_body),
 CHALLENGE("presentation-step-closed-mirror","A mirrored reuse of a closed proved node is sound",2,four_color_presentation_closed_mirror_body),
 CHALLENGE("presentation-step-hubcap","A checked hubcap covers its presentation terminal under its exclusions",2,four_color_presentation_hubcap_step_body),
 CHALLENGE("presentation-step-reducibility","A checked occurrence contradicts its cited exclusion at a fitting terminal",2,four_color_presentation_match_step_body),
 CHALLENGE("presentation-step-soundness","Each native presentation step proves its claim from the local data and immediate child claims",2,four_color_presentation_step_body),
 CHALLENGE("presentation-step-native","The exact guarded semantic equation for each native presentation step",2,four_color_presentation_step_equation_body),
 CHALLENGE("presentation-fit-subset","Padded containment into a box of the hub width preserves actual hub fit",2,four_color_presentation_subset_fit_body),
 CHALLENGE("presentation-checked-mirror-fit","The typed mirror of a fitted part fits at the reflected valid hub",2,four_color_presentation_checked_mirror_fit_body),
 CHALLENGE("presentation-valid-same-face","Changing the live anchor within a face preserves presentation hub validity",2,four_color_presentation_valid_same_face_body),
 CHALLENGE("presentation-valid-mirror","Reflection transports a valid positive-charge hub to the native inverse-face anchor",2,four_color_presentation_valid_mirror_body),
 CHALLENGE("presentation-checked-rotation-fit","A checked box rotation fits at its reanchored valid positive-charge hub",2,four_color_presentation_checked_rotation_fit_body),
 CHALLENGE("presentation-fit-same-box","Equivalent degree boxes have the same presentation fit",2,four_color_presentation_fit_same_box_body),
 CHALLENGE("presentation-forced-same-box","Equivalent degree boxes force one another",2,four_color_presentation_forced_same_box_body),
 CHALLENGE("presentation-semantic-root","A proved direct presentation root establishes the degree conclusion",2,four_color_presentation_semantic_root_body),
 CHALLENGE("color-cases","A clamped color is one of the four ordinal colors",1,color_cases),
 CHALLENGE("color-distinct","The four ordinal colors are distinct",0,color_distinct),
 CHALLENGE("color-codec-0","Low/high bits characterize color zero",1,color_codec_0),
 CHALLENGE("color-codec-1","Low/high bits characterize color one",1,color_codec_1),
 CHALLENGE("color-codec-2","Low/high bits characterize color two",1,color_codec_2),
 CHALLENGE("color-codec-3","Low/high bits characterize color three",1,color_codec_3),
 CHALLENGE("color-edge-clauses","Different clamped colors supply all four edge clauses",2,color_edge_clauses),
 CHALLENGE("color-contract-clauses","Equal clamped colors supply all eight contraction clauses",2,color_contract_clauses),
 CHALLENGE("graph-contract-edge","An actual edge has equal colors exactly when contracted",2,graph_contract_edge),
 CHALLENGE("palette-normal-prefix","Palette order supplies each first-occurrence condition",2,palette_prefix_rule),
 CHALLENGE("diagram-candidate-contract","A semantic candidate supplies contracted graph coloring",2,candidate_contract),
 CHALLENGE("bulk-readback","Valid indexed trees read their values from their flattened lists",1,bulk_readback),
 CHALLENGE("bulk-readback-block","A valid tree reads its block inside any prefix and suffix",2,bulk_readback_block),
 CHALLENGE("bulk-range-length","A successful tree range has the length of its flattened list",1,bulk_range_length),
 CHALLENGE("bulk-list-valid","Bulk flattening always produces a list, including malformed nodes",1,bulk_list_valid),
 {"bulk-fold-default","Malformed nodes evaluate their default algebra body",{"challenge.fourcolor.finite.bulk-fold-default.v2",NULL,2,2,bulk_fold_default,NULL}},
 {"bulk-rule-fork","A fork row applies its joining algebra body",{"challenge.fourcolor.finite.bulk-rule-fork.v2",NULL,2,2,bulk_rule_fork,NULL}},
 {"bulk-fold-fork","The chosen fold evaluates a fork from its child folds",{"challenge.fourcolor.finite.bulk-fold-fork.v2",NULL,2,2,bulk_fold_fork,NULL}},
 {"bulk-fold-agreement","A chosen valuation agrees with the fold at every node in its domain",{"challenge.fourcolor.finite.bulk-fold-agreement.v2",NULL,2,2,bulk_fold_agreement,NULL}},
 {"bulk-fold-solution","The chosen valuation is a descendant-recursive solution",{"challenge.fourcolor.finite.bulk-fold-solution.v2",NULL,2,2,bulk_fold_solution,NULL}},
 {"bulk-rule-leaf","A leaf row applies the leaf algebra body",{"challenge.fourcolor.finite.bulk-rule-leaf.v2",NULL,2,2,bulk_rule_leaf,NULL}},
 {"bulk-fold-leaf","The chosen fold evaluates a leaf",{"challenge.fourcolor.finite.bulk-fold-leaf.v2",NULL,2,2,bulk_fold_leaf,NULL}},
 {"bulk-fold-valuation","The chosen bulk valuation satisfies every defining row",{"challenge.fourcolor.finite.bulk-fold-valuation.v2",NULL,2,2,bulk_fold_valuation,NULL}},
 {"bulk-rule-locality","Bulk evaluation reads only transitive descendants",{"challenge.fourcolor.finite.bulk-rule-locality.v2",NULL,2,2,bulk_rule_locality,NULL}},
 CHALLENGE("embedding-patch-geometry","Embeddable patches satisfy the geometric conditions",2,embedding_geometry),
 CHALLENGE("embedding-patch-arities","Embeddable patches have boundary face arities three to six",2,embedding_arities),
 CHALLENGE("embedding-patch-perimeter-edge-off","The edge mate of an embeddable perimeter dart lies off the perimeter",2,embedding_patch_perimeter_edge_off),
 CHALLENGE("embedding-patch-off-perimeter-node","The off-perimeter carrier is closed under the node step and every node there is cubic",2,embedding_patch_off_perimeter_node),
 CHALLENGE("embedding-patch-off-perimeter-kernel-cases","An off-perimeter dart with neither edge end in the kernel has a perimeter mate and a kernel node successor",2,embedding_patch_off_perimeter_kernel_cases),
 CHALLENGE("embedding-patch-kernel-off-perimeter","The source kernel is contained in the off-perimeter carrier",1,embedding_patch_kernel_off_perimeter),
 CHALLENGE("embedding-patch-kernel-mate-off","The edge mate of a kernel dart lies in the off-perimeter carrier",2,embedding_patch_kernel_mate_off),
 CHALLENGE("embedding-patch-disk-face-membership","Same-face off-perimeter darts remain in one face of the actual source disk",2,embedding_patch_disk_face_membership),
 CHALLENGE("embedding-patch-disk-data","The actual source disk has the off-perimeter carrier and ordered edge seam, with the original node and interior edge values",1,embedding_patch_disk_data),
 CHALLENGE("embedding-patch-disk-coloring","A coloring of the source map restricts to its actual embedding disk",2,embedding_patch_disk_coloring),
 CHALLENGE("embedding-patch-disk-colors","The ordered source-disk seam color word and trace are the right rotations of the source perimeter word and trace",2,embedding_patch_disk_colors),
 CHALLENGE("embedding-patch-contract-disk-colors","The same ordered disk seam identity holds for a source contract coloring",2,embedding_patch_contract_disk_colors),
 CHALLENGE("embedding-patch-perimeter-edge-ring","The perimeter edge images in source order form a simple rlink ring with the same face band",1,embedding_patch_perimeter_edge_ring),
 CHALLENGE("embedding-patch-perimeter-edge-disk","The edge-image ring of a nonempty perimeter cuts out the off-perimeter node region and the kernel face interior",1,embedding_patch_perimeter_edge_disk),
 CHALLENGE("embedding-patch-source-empty-child","A rooted source disk with perimeter tail and no strict face gives a shorter disk with the same properties",2,embedding_patch_source_empty_child),
 CHALLENGE("embedding-patch-source-disk-nonempty","A proper rooted source disk with perimeter tail and off-perimeter node region contains a strict face",2,embedding_patch_source_disk_nonempty),
 CHALLENGE("embedding-patch-source-chordless","An edge with both darts off the source perimeter has at least one dart in the kernel",2,embedding_patch_source_chordless),
 CHALLENGE("embedding-patch-perimeter-dart-count","Every live face outside the kernel has exactly two darts with edge mates in the perimeter band",2,embedding_patch_perimeter_dart_count),
 CHALLENGE("embedding-patch-kernel-incidence-bounds","Every live face outside the kernel has one through four darts with edge mates in the kernel",2,embedding_patch_kernel_incidence_bounds),
 CHALLENGE("embedding-patch-kernel-radius-path","Any two kernel darts give a five-entry kernel path from the edge mate of the first dart to the second",2,embedding_patch_kernel_radius_path),
 CHALLENGE("embedding-patch-radius","Embeddable patch kernels have radius two",2,embedding_radius),
 CHALLENGE("embedding-dart-valid","A dart of a normalized map implies raw validity",2,embedding_dart_valid),
 CHALLENGE("embedding-patch-valid","An embeddable patch has a valid raw map",2,embedding_patch_valid),
 CHALLENGE("embedding-mirror-region","Reflection preserves the intersection of a set with map darts",2,mirror_region),
 CHALLENGE("embedding-mirror-rlink","Reflection preserves the R-link relation",2,mirror_rlink),
 CHALLENGE("embedding-mirror-adjacent","Reflection preserves face adjacency",2,mirror_adjacent),
 CHALLENGE("embedding-mirror-face-closure","Reflection preserves the union of face orbits through a set",2,mirror_face_closure),
 CHALLENGE("embedding-mirror-path","Reflection preserves the same R-link path",2,mirror_rlink_path),
 CHALLENGE("embedding-mirror-at-radius","Reflection preserves the same two-hop face adjacency",2,mirror_at_radius),
 CHALLENGE("embedding-mirror-radius","Reflection preserves the radius-two region predicate",2,mirror_radius),
 CHALLENGE("embedding-mirror-rlink-connected","Reflection preserves restricted R-link connectivity",2,mirror_rlink_connected),
 CHALLENGE("embedding-mirror-embeddable","The reflected patch is embeddable on the same kernel",2,mirror_embeddable),
 CHALLENGE("embedding-mirror-kernel-step","The original kernel contains each inverse face step",2,mirror_kernel_step),
 CHALLENGE("embedding-mirror-preembedding","The original kernel preembedding works for the reflected maps",2,mirror_preembedding),
 CHALLENGE("embedding-mirror-occurrence","The same witness gives a reflected occurrence in the reflected ambient map",2,mirror_occurrence),
 CHALLENGE("embedding-occurs-normal-ring","Occurrence depends only on the normalized boundary list",2,occurs_normal_ring),
 CHALLENGE("embedding-occurs-ambient-valid","An occurrence supplies a dart of its ambient raw map",2,occurs_ambient_valid),
 CHALLENGE("reflection-rows","A checked reflection supplies its shape and universal dart and ring rows",1,reflection_rows),
 CHALLENGE("reflection-reverse-index","Native reflection subtraction agrees with the bounded reverse index",2,reflection_reverse_index),
 CHALLENGE("reflection-ring","A checked reflection recovers the source ring from the valid target",1,reflection_ring),
 CHALLENGE("reflection-map","A checked reflection identifies the source map with the mirror of the valid plain target",1,reflection_map),
 CHALLENGE("reflection-patch","An embeddable target of a checked reflection identifies the reflected source map and ring",1,reflection_patch),
 CHALLENGE("reflection-soundness","A checked reflection transports configuration exclusion",1,reflection_soundness),
 CHALLENGE("patch-boundary-subset","The mapped disk boundary is contained in the disk image",1,patch_boundary_subset),
 CHALLENGE("patch-cover-overlap","The two patch images cover the ambient carrier and overlap on the boundary",1,patch_cover_overlap),
 CHALLENGE("patch-plain","A plain remainder and a disk plain off its boundary give a plain ambient map",1,patch_plain),
 CHALLENGE("patch-precubic","A precubic disk and a quasicubic remainder give a precubic ambient map",1,patch_precubic),
 CHALLENGE("patch-bridgeless-sides","Both sides of a bridgeless ambient patch are bridgeless",1,patch_bridgeless_sides),
 CHALLENGE("patch-bridgeless-from-sides","Bridgeless patch sides with a chordless disk seam give a bridgeless map",1,patch_bridgeless_from_sides),
 CHALLENGE("patch-dart-count","The two patch carriers count the ambient darts plus the boundary length",1,patch_dart_count),
 CHALLENGE("patch-replacement-smaller","A smaller remainder at equal disk size and seam length decreases the ambient dart count",2,patch_replacement_smaller),
 CHALLENGE("patch-reverse-shape","The reversed boundary is a list of the original length",1,patch_reverse_shape),
 CHALLENGE("patch-reverse-value","A reversed boundary entry reads the corresponding original entry",2,patch_reverse_value),
 CHALLENGE("patch-reverse-range","Reversing a boundary preserves its range",1,patch_reverse_range),
 CHALLENGE("patch-reverse-involution","Reversing a typed boundary twice recovers its ordered list",1,patch_reverse_involution),
 CHALLENGE("patch-boundary-images","The mapped boundaries have their exact injection images",1,patch_boundary_images),
 CHALLENGE("patch-disk-seam","Only disk boundary darts map into the remainder image",2,patch_disk_seam),
 CHALLENGE("patch-remainder-seam","Only remainder boundary darts map into the disk image",2,patch_remainder_seam),
 CHALLENGE("patch-boundary-lengths","The two patch boundary lists have the same length",1,patch_boundary_lengths),
 CHALLENGE("patch-boundary-match","Reversed boundary positions give typed darts with equal ambient images",2,patch_boundary_match),
 CHALLENGE("patch-seam-step","Reversed boundary positions match a disk edge and a remainder node step",2,patch_seam_step),
 CHALLENGE("patch-disk-edge-boundary","The disk edge preserves boundary membership in both directions",2,patch_disk_edge_boundary),
 CHALLENGE("patch-seam","The disk edge and remainder node obey the exact mixed seam equivalence",2,patch_seam_pair),
 CHALLENGE("patch-disk-face-off-boundary","The disk injection preserves a face step outside its boundary",2,patch_disk_face),
 CHALLENGE("patch-remainder-face-off-boundary","The remainder injection preserves a face step landing outside its boundary",2,patch_remainder_face),
 CHALLENGE("patch-mixed-face","The mixed disk and remainder face steps obey the seam equivalence",2,patch_mixed_face),
 CHALLENGE("patch-disk-face-simple","Each disk face orbit meets the boundary in at most one dart",2,patch_disk_face_simple),
 CHALLENGE("patch-disk-face-step-orbit","The disk injection takes every disk face step to a dart in the same ambient face",2,patch_disk_face_step_orbit),
 CHALLENGE("patch-disk-face-orbit","Every disk face orbit maps into one ambient face orbit",2,patch_disk_face_orbit),
 CHALLENGE("patch-remainder-face-step-orbit","The remainder injection takes every remainder face step to a dart in the same ambient face",2,patch_remainder_face_step_orbit),
 CHALLENGE("patch-remainder-face-orbit","An ambient face orbit intersected with the remainder image is the corresponding remainder orbit image",2,patch_remainder_face_orbit),
 CHALLENGE("patch-disk-face-interior","Disk faces disjoint from the seam map onto distinct ambient faces missing the remainder",2,patch_disk_face_interior),
 CHALLENGE("patch-face-count","A valid patch counts the two side face families as ambient faces plus seam positions",1,patch_face_count),
 CHALLENGE("patch-edge-node-count","A nonempty patch adds one seam orbit to the sum of edge and node counts",1,patch_edge_node_count),
 CHALLENGE("patch-planar-from-sides","Connected planar patch sides sewn along a nonempty seam give a planar ambient map",1,patch_planar_from_sides),
 CHALLENGE("patch-planar-sides","Connected sides of a planar patch with a nonempty seam are both planar",1,patch_planar_sides),
 CHALLENGE("patch-connected-components","A patch with connected sides and a nonempty seam has a single ambient component",1,patch_connected_components),
 CHALLENGE("patch-glue-disk-value","The glued graph reads each disk color at its image",2,patch_glue_disk_value),
 CHALLENGE("patch-glue-remainder-value","Seam agreement gives remainder readback in the glued graph",2,patch_glue_rem_value),
 CHALLENGE("patch-glue-coloring","Agreed side colorings give a finite clamped ambient coloring",2,patch_glue_coloring),
 CHALLENGE("patch-restrict-disk-value","Disk restriction reads the ambient color at the injected dart",2,patch_restrict_disk_value),
 CHALLENGE("patch-restrict-remainder-value","Remainder restriction reads the ambient color at the injected dart",2,patch_restrict_rem_value),
 CHALLENGE("patch-disk-color-face","The ambient colors pulled back to the disk are constant along faces",2,patch_disk_color_face),
 CHALLENGE("patch-restrict-colorings","An ambient coloring restricts to both sides with seam agreement",2,patch_restrict_colorings),
 CHALLENGE("boundary-color-word","Clamped boundary colors form a color word of the boundary length",2,boundary_color_word),
 CHALLENGE("boundary-color-value","A boundary word reads the clamped color at its bounded dart index",2,boundary_color_value),
 CHALLENGE("patch-agreement-trace","Seam agreement gives compatibility of the cyclic boundary traces",2,patch_agreement_trace),
 CHALLENGE("patch-trace-agreement","Compatible traces give seam agreement after translating disk colors",2,patch_trace_agreement),
 CHALLENGE("patch-colorability","An ambient patch is colorable exactly when both sides have compatible colorings",1,patch_colorability),
 CHALLENGE("patch-colorability-trace-families","A valid patch is colorable exactly when its disk and remainder trace families meet across the seam",1,patch_colorability_trace_families),
 CHALLENGE("embedding-pre-typed","Preembeddings map source darts into the target",2,embedding_typed),
 CHALLENGE("embedding-pre-faces","Preembeddings preserve faces on the region",2,embedding_faces),
 CHALLENGE("embedding-pre-arities","Preembeddings preserve face arities on the region",2,embedding_pre_arities),
 CHALLENGE("embedding-pre-cover","Preembedding central darts cover the region by faces",2,embedding_cover),
 CHALLENGE("embedding-pre-connected","Preembedding central darts satisfy restricted R-link connectivity",2,embedding_connected),
 CHALLENGE("embedding-occurs-patch","An occurrence supplies an embeddable patch",2,embedding_occurs_patch),
 CHALLENGE("embedding-occurs-pre","An occurrence supplies a preembedding of its kernel",2,embedding_occurs_pre),
 CHALLENGE("map-ring-kernel-face-closed","The carrier kernel away from a ring's face band is closed under faces",2,map_ring_kernel_face_closed),
 CHALLENGE("map-ring-kernel-face-contained","The whole face of a kernel dart stays in the kernel",2,map_ring_kernel_face_contained),
 CHALLENGE("embedding-occurs-face-image","An occurrence preembedding maps each kernel face onto its ambient image face",2,embedding_occurs_face_image),
 CHALLENGE("embedding-occurs-face-injective","The occurrence preembedding is injective on each kernel face",2,embedding_occurs_face_injective),
 CHALLENGE("embedding-occurs-central-triangle","Two preserved edges at a cubic kernel node force preservation of its third edge",2,embedding_occurs_central_triangle),
 CHALLENGE("embedding-occurs-central-cover","Every kernel face contains a kernel dart with a preserved edge",2,embedding_occurs_central_cover),
 CHALLENGE("embedding-occurs-central-edge","The edge equation holds at a carrier dart exactly when it holds at its edge mate",2,embedding_occurs_central_edge),
 CHALLENGE("embedding-occurs-central-walk","Kernel central darts give a nonempty path from a departure edge to a chosen kernel face",2,embedding_occurs_central_walk),
 CHALLENGE("embedding-occurs-central-cycle","A kernel edge returns in a simple rlink ring with a central kernel tail",2,embedding_occurs_central_cycle),
 CHALLENGE("embedding-occurs-exceptional-proper","An rlink ring with one noncentral dart and a central kernel tail is proper",2,embedding_occurs_exceptional_proper),
 CHALLENGE("embedding-occurs-oriented-exception","An internal noncentral edge gives an exceptional loop whose disk lies in the kernel",2,embedding_occurs_oriented_exception),
 CHALLENGE("embedding-occurs-rooted-exception","A kernel exception gives a cycle rooted at its lone exceptional dart with disk in the kernel",2,embedding_occurs_rooted_exception),
 CHALLENGE("embedding-occurs-splice-data","The exceptional cycle opens into a face-simple path ending at the edge mate of its next node dart",2,embedding_occurs_splice_data),
 CHALLENGE("embedding-occurs-second-child-nohit","A second-next exceptional dart with no face contact supplies a smaller exceptional disk",2,embedding_occurs_second_child_nohit),
 CHALLENGE("embedding-occurs-second-child-contact","Contact with a second-next exceptional face cuts the parent to a smaller exceptional disk",2,embedding_occurs_second_child_contact),
 CHALLENGE("embedding-occurs-first-child","A first-next exceptional dart supplies a smaller exceptional disk via the first returning face contact",2,embedding_occurs_first_child),
 CHALLENGE("embedding-occurs-exception-descent","Each rooted exceptional disk in the kernel gives a strictly smaller rooted exceptional disk",2,embedding_occurs_exception_descent),
 CHALLENGE("embedding-occurs-kernel-edge-preserving","The occurrence edge equation holds at every edge with both darts in the kernel",2,embedding_occurs_kernel_edge_preserving),
 CHALLENGE("embedding-occurs-kernel-face-step","Occurrence images of kernel darts are live and respect the face step",2,embedding_occurs_kernel_face_step),
 CHALLENGE("embedding-occurs-kernel-face-predecessor","The source face predecessor stays in the kernel and maps to the ambient face predecessor",2,embedding_occurs_kernel_face_predecessor),
 CHALLENGE("embedding-kernel-face-predecessor","A typed face morphism already preserves predecessors in the source kernel",2,embedding_kernel_face_predecessor),
 CHALLENGE("map-ring-kernel-node-cubic","Every kernel dart of a quasicubic map satisfies the third node rotation",2,map_ring_kernel_node_cubic),
 CHALLENGE("embedding-central-edge-typed","Centrality is invariant across an edge for any typed map between plain maps",2,embedding_central_edge_typed),
 CHALLENGE("embedding-central-carrier","The central darts are a subset of the source dart carrier",2,embedding_central_carrier),
 CHALLENGE("embedding-occurs-lift-face-dart","Every dart in the ambient image face lifts into the original kernel face",2,embedding_occurs_lift_face_dart),
 CHALLENGE("embedding-occurs-kernel-rlink","A source rlink between kernel darts has its edge mate in the kernel and transports to the ambient map",2,embedding_occurs_kernel_rlink),
 CHALLENGE("embedding-occurs-kernel-path-image","The actual list image of a kernel rlink path is an ambient rlink path on live darts",2,embedding_occurs_kernel_path_image),
 CHALLENGE("embedding-occurs-hom-ring-intro","An ambient closing link and injective image face labels turn a kernel path into a hom ring",2,embedding_occurs_hom_ring_intro),
 CHALLENGE("embedding-occurs-hom-ring-proper","A kernel hom ring that fails to close in the source has a proper ambient image ring",2,embedding_occurs_hom_ring_proper),
 CHALLENGE("embedding-hom-face-labels","Mapping ambient face classes after an occurrence equals mapping the composed face label",2,embedding_hom_face_labels),
 CHALLENGE("embedding-occurs-mirror-kernel-word-image","Mirroring commutes with the occurrence on a kernel word whose edge mates also lie in the kernel",2,embedding_occurs_mirror_kernel_word_image),
 CHALLENGE("embedding-occurs-hom-ring-closing-image","The ambient last dart of a hom ring links to its ambient head",2,embedding_occurs_hom_ring_closing_image),
 CHALLENGE("embedding-occurs-kernel-path-prefix-mates","Every dart before the last position of a kernel path has its edge mate in the kernel",2,embedding_occurs_kernel_path_prefix_mates),
 CHALLENGE("embedding-occurs-hom-ring-reverse","A defective hom ring has a defective hom ring whose image is its rotated mirror",2,embedding_occurs_hom_ring_reverse),
 CHALLENGE("embedding-occurs-short-hom-ring-side","A defective hom ring of length at most five gives a defective hom ring enclosing zero strict faces or a pentagon enclosing exactly one",2,embedding_occurs_short_hom_ring_side),
 CHALLENGE("embedding-occurs-empty-hom-ring-contact","The third face at the terminal image of a defective empty hom ring has a source rim representative strictly between the endpoints",2,embedding_occurs_empty_hom_ring_contact),
 CHALLENGE("embedding-occurs-hom-ring-reflect-link","An ambient link between actual hom-ring entries starting before the last reflects to a source link",2,embedding_occurs_hom_ring_reflect_link),
 CHALLENGE("embedding-occurs-empty-hom-ring-child","A defective hom ring with empty strict interior has a strictly shorter defective hom ring with empty strict interior",2,embedding_occurs_empty_hom_ring_child),
 CHALLENGE("embedding-occurs-empty-hom-ring-close","A hom ring with empty strict interior closes in the source",2,embedding_occurs_empty_hom_ring_close),
 CHALLENGE("embedding-occurs-spoke-link-lift","An ambient face-face-edge step along a kernel path fixes the source step and preserves the next-node face",2,embedding_occurs_spoke_link_lift),
 CHALLENGE("embedding-occurs-spoke-link-close","An ambient closing spoke step with the common next-node face in the kernel closes the source path",2,embedding_occurs_spoke_link_close),
 CHALLENGE("embedding-occurs-pentagon-hom-ring-close","A hom ring of length five whose image strictly encloses exactly one live face closes in the source",2,embedding_occurs_pentagon_hom_ring_close),
 CHALLENGE("embedding-occurs-short-hom-ring-close","Every hom ring of length at most five closes in the source",2,embedding_occurs_short_hom_ring_close),
 CHALLENGE("embedding-occurs-kernel-full-path","A kernel edge in the ambient image lifts along a source path of at most five kernel darts",2,embedding_occurs_kernel_full_path),
 CHALLENGE("embedding-occurs-kernel-full","An ambient edge between images of kernel darts was already an edge between those darts in the source",2,embedding_occurs_kernel_full),
 CHALLENGE("embedding-occurs-kernel-injective","An occurrence is injective on its whole source kernel",2,embedding_occurs_kernel_injective),
 CHALLENGE("embedding-occurs-extension-values","The actual boundary extension is live off the perimeter and has its kernel, edge and node values",2,embedding_occurs_extension_values),
 CHALLENGE("embedding-occurs-extension-edge","The actual boundary extension preserves edges with both ends off the source perimeter",2,embedding_occurs_extension_edge),
 CHALLENGE("embedding-occurs-extension-node","The actual boundary extension preserves the node step off the source perimeter",2,embedding_occurs_extension_node),
 CHALLENGE("embedding-occurs-extension-injective","The actual boundary extension is injective on the off-perimeter carrier",2,embedding_occurs_extension_injective),
 CHALLENGE("embedding-occurs-contract-node-relation","The actual disk embedding preserves and reflects the source node relation off the perimeter",2,embedding_occurs_contract_node_relation),
 CHALLENGE("embedding-occurs-contract-basic","The embedded contract preserves its endpoint word, size and node sparsity",2,embedding_occurs_contract_basic),
 CHALLENGE("embedding-occurs-contract-face-forward","The actual occurrence extension preserves source face membership on the disk carrier",2,embedding_occurs_contract_face_forward),
 CHALLENGE("embedding-occurs-contract-kernel-face","The actual occurrence extension reflects membership in a kernel face on the disk carrier",2,embedding_occurs_contract_kernel_face),
 CHALLENGE("embedding-occurs-contract-triad","The original triad dart maps to an ambient triad for the embedded endpoints",2,embedding_occurs_contract_triad),
 CHALLENGE("embedding-occurs-ambient-valid-contract","An occurrence transports a valid source contract to a valid ambient contract with empty reference ring",2,embedding_occurs_ambient_valid_contract),
 CHALLENGE("embedding-occurs-contract-remainder-coloring","The ambient contract coloring restricts to a proper coloring of the actual exterior",2,occurrence_contract_remainder_coloring),
 CHALLENGE("embedding-occurs-contract-source-coloring","The ambient contract coloring pulls back to the source contract coloring",2,occurrence_contract_source_coloring),
 CHALLENGE("embedding-occurs-contract-patch-trace","The source and exterior readings of the same ambient contract coloring have compatible seam traces",2,occurrence_contract_patch_trace),
 CHALLENGE("embedding-occurs-contract-exterior-trace","The pulled-back contract trace lies in the actual decoded exterior and its trace space",2,occurrence_contract_exterior_trace),
 CHALLENGE("embedding-occurs-patch-footprint","The extension graph embeds the disk node and interior edge, and its image has the exact seam closure hypotheses",1,embedding_occurs_patch_footprint),
 CHALLENGE("embedding-occurs-actual-patch","An occurrence in a minimal map gives the actual finite disk and remainder patch",1,embedding_occurs_actual_patch),
 CHALLENGE("embedding-occurs-remainder-geometry","The actual remainder is planar and plain with a node perimeter and cubicity off it, and has the original seam length",1,embedding_occurs_remainder_geometry),
 CHALLENGE("embedding-occurs-exterior-closed","The actual cotrace and its decoded-orientation exterior family are Kempe-closed at the source perimeter length",1,embedding_occurs_exterior_closed),
 CHALLENGE("embedding-occurs-exterior-orientation","The decoded-orientation exterior family is the image of the exact cotrace under reversal followed by left rotation",1,embedding_occurs_exterior_orientation),
 CHALLENGE("map-perimeter-exterior-seam","The exterior cotrace right-rotates the perimeter trace, and the mirror trace left-rotates its reversal",2,map_perimeter_exterior_seam),
 CHALLENGE("embedding-occurs-seam-glue","A source coloring with trace in the decoded-orientation exterior family glues to a coloring of the ambient map",2,embedding_occurs_seam_glue),
 CHALLENGE("map-diagram-coloring-pullback","Proper colorings of the labeled dual graph pull back to source map colorings with the same ordered trace",2,map_diagram_coloring_pullback),
 CHALLENGE("embedding-occurs-diagram-good-contradiction","Goodness at a member of the actual decoded exterior family contradicts a minimal occurrence of the labeled diagram",2,embedding_occurs_diagram_good_contradiction),
 CHALLENGE("encoding-diagram-labeling","Certified structural and encoding data give the exact face labels and ordered boundary of the decoded diagram",1,encoding_diagram_labeling),
 CHALLENGE("encoding-contract-graph-coloring","The representative coloring of a decoded graph preserves dart colors and contracts exactly its selected edges",2,encoding_contract_graph_coloring),
 CHALLENGE("encoding-occurrence-coloring-witness","One decoded graph contract coloring from a minimal occurrence has its trace in the actual exterior and trace space",2,encoding_occurrence_coloring_witness),
 CHALLENGE("encoding-occurrence-code-valid","The exact structural and encoding premises give a valid decoded diagram code",1,encoding_occurrence_code_valid),
 CHALLENGE("encoding-occurrence-normalize-candidate","A valid decoded contract coloring with a bad trace supplies a candidate in every finite order",2,encoding_occurrence_normalize_candidate),
 CHALLENGE("palette-first-key-facts","A color key is its first observation or a distinct natural index outside the order",2,palette_first_key_facts),
 CHALLENGE("palette-first-key-injective","Distinct colors have distinct first occurrence keys",2,palette_first_key_injective),
 CHALLENGE("palette-key-rank-order","The ranks of color keys preserve and reflect their strict order",2,palette_key_rank_order),
 CHALLENGE("palette-first-permutation","The four first occurrence ranks form a palette permutation with exact point values",1,palette_first_permutation),
 CHALLENGE("palette-order-coloring-normal","First occurrence relabeling gives the exact normal palette clauses and preserves pointwise readings on the extended domain",2,palette_order_coloring_normal),
 CHALLENGE("palette-interval-split","Split an arbitrary palette interval at its first index",2,palette_interval_split),
 CHALLENGE("palette-interval-rule","Bounded palette normality gives the three exact native prefix clauses",2,require_palette_interval_rule),
 CHALLENGE("encoding-color-edge-rule","Bounded native edge queries give the exact decoded contraction color test",2,require_encoding_color_edge_rule),
 CHALLENGE("sparse-structure-soundness","The checked sparse incidences imply the native dense structural predicate",1,sparse_structure_soundness),
 CHALLENGE("encoding-occurs-good-contradiction","A checked decoded configuration cannot occur in a minimal map with an exterior trace that is good for the decoded diagram",2,encoding_occurs_good_contradiction),
 CHALLENGE("configuration-exclusion-witness","Failure of exclusion supplies an actual occurrence in a minimal map",1,configuration_exclusion_witness),
 CHALLENGE("encoding-occurrence-transport","A minimal occurrence of a checked configuration supplies a candidate in any order",2,four_color_encoding_occurrence_transport_body),
 CHALLENGE("embedding-occurs-kernel-path-collision","A repeated ambient face label yields a shorter kernel tail or a shorter defective hom ring",2,embedding_occurs_kernel_path_collision),
 CHALLENGE("contract-kernel-disjoint-band","The ring kernel is disjoint from its boundary face band",2,kernel_apart),
 CHALLENGE2("contract-valid-off-ring","A valid contract avoids the ring",2,contract_off),
 CHALLENGE2("contract-valid-sparse","A valid contract is node-simple on its edge endpoints",2,contract_sparse),
 CHALLENGE2("contract-valid-size","A valid contract contains one to four edges",2,contract_size),
 CHALLENGE2("contract-valid-triad","A valid four-edge contract has a kernel triad",2,contract_triad),
 CHALLENGE("contract-endpoints-empty","The empty contract has no endpoints",1,contract_endpoints_empty),
 CHALLENGE("contract-endpoints-cons","The interleaved endpoints of a contract cons prepend its dart and its original edge mate",2,contract_endpoints_cons),
 CHALLENGE("contract-endpoints-list","The interleaved endpoints form a list for any contract input",2,contract_endpoints_list),
 CHALLENGE("contract-endpoints-range","Prepending a contracted edge adds exactly the unordered pair of its darts to the endpoint set",2,contract_endpoints_range),
 CHALLENGE("contract-endpoints-normalized","Endpoint lists depend only on the normalized contract word",2,contract_endpoints_normalized),
 CHALLENGE("contract-endpoints-support","The endpoint set is the union of the selected darts and the image under the edge permutation",2,contract_endpoints_support),
 CHALLENGE("contract-endpoints-edge","On a plain map, a dart belongs to the endpoint set iff its edge is selected, invariant under edge reversal",2,contract_endpoints_edge),
 CHALLENGE("contract-endpoints-map","A function commuting with edge steps on a contract word maps its interleaved endpoint list exactly",2,contract_endpoints_map),
 CHALLENGE("map-sparse-index","Two bounded positions in a sparse word have the same node orbit exactly when their indices agree",2,contract_sparse_index),
 CHALLENGE("map-sparse-node-separated","Distinct values of a sparse word lie on distinct nodes",2,contract_sparse_separated),
 CHALLENGE("map-sparse-map","A carrier map reflecting node equality preserves sparsity of a mapped word",2,contract_sparse_map),
 CHALLENGE("map-contract-ring-empty-child","An empty strict side of a sparse contract ring gives a shorter such ring",2,contract_ring_empty_child),
 CHALLENGE("map-contract-ring-rooted-interior","A rooted proper sparse contract ring has a nonempty strict interior",2,contract_ring_rooted_interior),
 CHALLENGE("map-contract-ring-nontrivial","A sparse contract ring in a minimal counterexample has a strict face on each side",2,contract_ring_nontrivial),
 CHALLENGE("map-contract-ring-tail-injection","A proper contract ring tail injects into the selected edge positions, preserving the chosen edges",2,contract_ring_tail_injection),
 CHALLENGE("map-contract-ring-length","A proper contract ring has length at most one more than its selected word",2,contract_ring_length),
 CHALLENGE("map-contract-ring-five","With at most four selected edges a contract obstruction has size five and at most one strict face on one side",2,contract_ring_five),
 CHALLENGE("map-short-contract-no-ring","At most three selected edges with node-sparse endpoints admit no contract ring",1,short_contract_no_ring),
 CHALLENGE("map-contract-ring-endpoint-band","When the length bound is tight every selected endpoint is in the contract ring's face band",2,contract_ring_endpoint_band),
 CHALLENGE("map-contract-triad-band-impossible","A triad cannot coexist with a center adjacent to every selected endpoint face",2,contract_triad_band_impossible),
 CHALLENGE("map-four-contract-no-ring","A four-edge node-sparse contract with a live triad admits no contract ring",2,four_contract_no_ring),
 CHALLENGE("map-valid-contract-no-ring","A valid contract in a minimal counterexample admits no contract ring",2,valid_contract_no_ring),
 CHALLENGE("map-contract-coloring-under-bound","Eligible maps within a fixed minimality bound admit a coloring of their ring-free selected edges",2,contract_coloring_under_bound),
 CHALLENGE("map-valid-contract-coloring","Every valid contract in a minimal counterexample admits a contract coloring",2,valid_contract_coloring),
 CHALLENGE("map-contract-edge-valid","Two WalkupF operations delete both ends of a plain edge, preserve validity and planarity, and lower the dart count by two",2,contract_edge_valid),
 CHALLENGE("map-contract-edge-inherited","Edge application in a contracted map is inherited on surviving darts",2,contract_edge_inherited),
 CHALLENGE("map-contract-edge-orbits","Edge and node orbits after contraction are the corresponding old orbits with the two contracted darts removed",2,contract_edge_orbits),
 CHALLENGE("map-contract-edge-geometry","Contraction preserves plainness and precubicity independently of bridges",2,contract_edge_geometry),
 CHALLENGE("map-contract-edge-eligible","Absence of contract rings makes the contracted map valid, eligible and strictly smaller",2,contract_edge_eligible),
 CHALLENGE("map-contract-residual-word","Filtering selected roots leaves a strictly shorter list with exactly the surviving root values",2,contract_residual_word),
 CHALLENGE("map-contract-residual-endpoints","A residual contract has surviving roots and its endpoints agree with the old endpoints off the contracted edge",2,contract_residual_endpoints),
 CHALLENGE("map-contract-edge-rlink","A link between survivors is an old link or passes through the joined incident faces",2,contract_edge_rlink),
 CHALLENGE("map-contract-edge-ring-labels","A simple contracted ring has distinct original face labels and lies in the original map",2,contract_edge_ring_labels),
 CHALLENGE("map-contract-residual-no-ring","One-edge contraction preserves the absence of contract rings for the residual contract",2,contract_residual_no_ring),
 CHALLENGE("map-contract-edge-face-relation","Two surviving darts share a face after contraction exactly when they did before or both belonged to the incident face pair",2,contract_edge_face_relation),
 CHALLENGE("map-contract-joined-face-class","The lifted old face class is the original face or the joined pair of incident faces",2,contract_joined_face_class),
 CHALLENGE("map-contract-lift-coloring","Residual contract coloring lifts to the original map under the exact endpoint support equation",2,contract_lift_coloring),
 CHALLENGE("contract-size-empty","An empty contract is outside the valid size range",0,contract_size_empty),
 CHALLENGE("contract-coloring-face","Contract coloring preserves face colors",2,contract_face),
 CHALLENGE("diagram-matching-witness-data","The matching witness uses model/trace data only",2,witness_data),
 CHALLENGE("color-matching-matrix-empty","Zero ports produce empty chord data for every matching",2,matrix_empty),
 CHALLENGE("diagram-decode-graph","The decoded diagram exposes exactly its constructed graph",1,decoded_graph),
 CHALLENGE("diagram-decode-ring","The decoded diagram exposes exactly its boundary ring",1,decoded_ring),
 CHALLENGE("diagram-bad-valid","A computational bad boundary requires a valid code",2,bad_valid),
 CHALLENGE("diagram-invalid-good","Malformed codes are harmless in totalized goodness",2,invalid_good),
 CHALLENGE("diagram-model-empty","Without seeds model goodness is semantic code goodness",2,model_empty),
 CHALLENGE("color-predecessors-empty","An empty move family requires no predecessor goodness",1,predecessors_empty),
 CHALLENGE("color-predecessors-round","Rounded predecessor folds express all semantic move obligations",2,predecessors_round),
 CHALLENGE("color-predecessors-semantic","Raw semantic-goodness predecessor folds equal their bounded universals",2,predecessors_semantic),
 CHALLENGE("color-sufficient-flips","Semantic cover and good predecessors imply guarded diagram goodness in each direction",2,sufficient_flips),
 CHALLENGE("color-predecessors-cons","A raw predecessor fold separates one move and its tail",2,predecessors_cons),
 CHALLENGE("color-predecessors-append","Raw predecessor obligations distribute over list concatenation",2,predecessors_append),
 CHALLENGE("color-predecessors-palette","Palette moves require the compiled run and remaining predecessors",2,predecessors_palettes),
 CHALLENGE("color-matching-factor-fold","The raw matching polynomial is the finite join of its chord products",1,factor_fold),
 CHALLENGE("color-move-coverage-empty","No candidate moves give zero coverage",2,coverage_empty),
 CHALLENGE("color-move-coverage-cons","Raw coverage splits a move from its tail",2,coverage_cons),
 CHALLENGE("color-move-coverage-concat","Raw coverage distributes over concatenated move lists",2,coverage_concat),
 CHALLENGE("color-move-cover-definition","Pointwise cover is the implication between raw weighted folds",2,cover_definition),
 CHALLENGE("color-move-cover-empty","An empty move cover holds exactly when no matching factor holds",2,cover_empty),
 CHALLENGE("color-code-append-empty","Code append preserves an arbitrary tail at empty input",2,code_append_empty),
 CHALLENGE("color-code-head-empty","An empty code list has zero head",0,code_head_empty),
 CHALLENGE("color-code-head-cons","The code head of a cons is its head",2,code_head_cons),
 CHALLENGE("color-code-append-normalized","Normalizing code append gives list concatenation",2,code_append_normalized),
 CHALLENGE("color-code-append-cons","Code append preserves the cons head; X=(head,tail)",2,code_append_cons),
 CHALLENGE("color-mask-empty","The empty list is a binary mask",0,mask_empty),
 CHALLENGE("color-mask-cons","A binary mask cons has a binary head and tail",2,mask_cons),
 CHALLENGE("color-chord-rows-zero","Zero row shifts preserve the input",1,chord_rows_zero),
 CHALLENGE("color-chord-rows-shift","A successor row shift removes the first row before iteration",2,chord_rows_shift),
 CHALLENGE("color-mask-cons-zero","Prepending zero preserves binary-mask validity",1,mask_cons_zero),
 CHALLENGE("color-mask-cons-one","Prepending one preserves binary-mask validity",1,mask_cons_one),
 CHALLENGE("color-mask-ports-empty","An empty port count produces no ports",2,mask_ports_empty),
 CHALLENGE("color-mask-ports-cons","A port-count tick exposes the mask head and first chord row; X=(count,mask)",2,mask_ports_cons),
 CHALLENGE("color-mask-action-empty","All eighteen semantic mask actions preserve the empty word",2,mask_action_empty),
 CHALLENGE("color-mask-action-shape","Semantic mask actions produce lists of the input length",2,mask_action_shape),
 CHALLENGE("color-mask-action-cons","An active head consumes one mask position; all other letters copy the mask position",2,mask_action_cons),
 CHALLENGE("color-mask-program-empty","Empty masks compile to their palette program",0,mask_program_empty),
 CHALLENGE("color-reverse-index-last","The last index of a natural successor reverses to zero",1,reverse_index_last),
 CHALLENGE("color-reverse-index-step","Extending the carrier increments each earlier reverse index",2,reverse_index_step),
 CHALLENGE("color-reverse-index-bound","Reverse indices stay inside the natural carrier",2,reverse_index_bound),
 CHALLENGE("color-reverse-index-translate","Translating both endpoints preserves the interval size",2,reverse_index_translate),
 CHALLENGE("color-reverse-index-partition","The prefix and remaining interval lengths sum to the carrier",2,reverse_index_partition),
 CHALLENGE("color-reverse-index-offset","Adding a common natural prefix preserves a chord's interval size",2,reverse_index_offset),
 CHALLENGE("color-mask-program-cons","A mask head prepends one transition to the compiled tail, for arbitrary templates",2,mask_program_cons),
 CHALLENGE("color-mask-program-bits","All binary mask constructor rows for the eighteen compiled programs",1,mask_program_bits),
 CHALLENGE("color-mask-program-normalized","The generic mask compiler ignores list normalization",2,mask_program_normalized),
 CHALLENGE("color-mask-program-decomposition","One-step view of any mask compiler, with its empty case",2,mask_program_decomposition),
 CHALLENGE("color-nonzero-membership","The three nonzero colors as exact equality tests",1,nonzero_membership),
 CHALLENGE("color-mask-program-rows","All compiled mask rows, including arbitrary and exhausted masks",1,mask_program_rows),
 CHALLENGE("color-mask-program-empty-tail","An exhausted mask and its tail compile identically",2,mask_program_empty_tail),
 CHALLENGE("color-mask-program-advance","An active letter consumes one mask entry; all others retain the program",2,mask_program_advance),
 CHALLENGE("color-mask-program-emit","Compiled rows emit the semantic masked and renamed letter, copying invalid letters",2,mask_program_emit),
 CHALLENGE("color-program-normalized","Running a program ignores list normalization",2,program_normalized),
 CHALLENGE("color-mask-program-action","All compiled mask programs perform the semantic action on arbitrary lists",2,mask_program_action),
 CHALLENGE("diagram-path-empty","An empty projection path preserves its input",2,path_empty),
 CHALLENGE("diagram-seeds-empty","No seed witness gives false",2,seeds_empty),
 CHALLENGE("diagram-interior-empty","No interior edge constraint gives true",2,interior_empty),
 CHALLENGE("diagram-edge-irreflexive","An encoded vertex does not differ from itself",2,edge_irreflexive),
 CHALLENGE("diagram-colors-partition","Four Boolean color cases exhaust arbitrary data",2,colors_partition),
 CHALLENGE("minimal-map-noncolorable","A minimal map counterexample is not colorable",1,minimal_noncolorable),
 CHALLENGE("minimal-map-eligible","A minimal map counterexample is eligible",1,minimal_eligible),
 CHALLENGE("to-finite-map-identity","Map normalization fixes valid finite maps",1,map_identity),
 CHALLENGE("orbit-subset","An orbit is contained in its carrier",2,orbit_subset),
 CHALLENGE("orbit-self","A carrier point belongs to its orbit",2,orbit_self),
 CHALLENGE("orbit-outside","An out-of-carrier start has empty orbit",2,orbit_outside),
 CHALLENGE("orbit-least","An orbit lies in every closed carrier subset containing its start",2,orbit_least),
 CHALLENGE("orbit-simple-path","Every orbit member is reached by a simple finite path of the graph step",2,orbit_simple_path),
 CHALLENGE("orbit-simple-path-in-orbit","A simple path to an orbit member can stay inside that orbit",2,orbit_path_in_orbit),
 CHALLENGE("orbit-list-cycle-range","A nonempty list cycle with graph steps enumerates the orbit of its head",2,orbit_list_cycle_range),
 CHALLENGE("orbit-simple-cycle-range","Closing a nonempty simple graph path back to its start exhausts the orbit",2,orbit_simple_cycle_range),
 CHALLENGE("orbit-cycle-word","The chosen cycle word is a simple cyclic enumeration of a finite permutation orbit",2,orbit_cycle_word_law),
 CHALLENGE("orbit-simple-path-step","A simple graph path contains the successor of each dart other than the end",2,orbit_simple_path_step),
 CHALLENGE("orbit-simple-path-predecessor","Every noninitial dart of a simple graph path has a nonterminal predecessor in it",2,orbit_simple_path_predecessor),
 CHALLENGE("orbit-simple-path-backward","A permutation cannot enter a simple graph path anywhere except at its head",2,orbit_simple_path_backward),
 CHALLENGE("orbit-simple-path-approach","A simple path from outside a segment to its head avoids the segment before arriving",2,orbit_simple_path_approach),
 CHALLENGE("orbit-first-return","First-return steps preserve exactly the part of an ambient orbit on the retained carrier",2,orbit_first_return),
 CHALLENGE("orbit-projected-family-count","Intersected orbits count exactly the ambient orbits meeting the retained carrier",1,orbit_projected_family_count),
 CHALLENGE("orbit-image-transport","A pointwise morphism maps a source orbit onto its target orbit",2,orbit_image_transport),
 CHALLENGE("orbit-closed-agreement","Restricting to a closed subset with the same successor values preserves its orbits",2,orbit_closed_agreement),
 CHALLENGE("orbit-closed-block-count","Orbit counts add over disjoint closed blocks with the same steps",2,orbit_closed_block_count),
 CHALLENGE("orbit-transitive","A reachable start has a smaller orbit",2,orbit_transitive),
 CHALLENGE("orbit-closed","Orbits in a closed carrier are closed",2,orbit_closed),
 CHALLENGE("orbit-fixed-singleton","A point of a closed carrier has a singleton orbit exactly when its step fixes it",2,orbit_fixed_singleton),
 CHALLENGE("orbit-step-decomposition","An orbit in a closed carrier is its root together with the successor orbit",2,orbit_step_decomposition),
 CHALLENGE("orbit-comparable-points","Two points reached from one root of a closed step are comparable by reachability",2,orbit_comparable_points),
 CHALLENGE("orbit-finite","Orbits of finite carriers are finite",2,orbit_finite),
 CHALLENGE("permutation-inverse","A permutation and its inverse have the same carrier",2,permutation_inverse),
 CHALLENGE("permutation-closed-carrier","A permutation preserves its carrier",2,permutation_closed_carrier),
 CHALLENGE("permutation-closed-inverse","A finite closed subset is closed under the inverse permutation",2,permutation_closed_inverse),
 CHALLENGE("orbit-inverse","Inverting a permutation leaves every orbit unchanged",2,orbit_inverse),
 CHALLENGE("orbit-family-inverse","Inverting a permutation leaves its orbit family unchanged",1,orbit_family_inverse),
 CHALLENGE("permutation-closed-restriction","A permutation restricted to a closed finite subset is onto it",2,permutation_closed_restriction),
 CHALLENGE("permutation-restrict-closed","Restriction to a closed subset preserves a finite permutation and its values there",2,permutation_restrict_closed),
 CHALLENGE("permutation-disjoint-union","Permutations on disjoint carriers form a permutation with the original values on both blocks",1,permutation_disjoint_union),
 CHALLENGE("permutation-closed-complement","The complement of a closed subset of a finite permutation is closed",2,permutation_closed_complement),
 CHALLENGE("delete-dart-carrier-member","Deleting a dart retains exactly the other carrier members",2,delete_dart_member),
 CHALLENGE("delete-dart-carrier-size","Deleting a carrier dart leaves a finite subset of exact predecessor cardinality",2,delete_dart_size),
 CHALLENGE("skip-orbit-empty","Only the fixed singleton orbit can disappear under a permutation skip",2,skip_orbit_empty),
 CHALLENGE("skip-orbit-family","Erasing a dart maps the old orbit family bijectively to the new family with a possible empty image",1,skip_orbit_family),
 CHALLENGE("skip-orbit-count","Ordinary permutation skip loses exactly one orbit when the removed dart is fixed",1,skip_orbit_count),
 CHALLENGE("map-walkup-e-skip-counts","The WalkupE node and face orbit counts lose a cycle exactly at a fixed deleted dart",2,walkup_e_skip_counts),
 CHALLENGE("permutation-skip-value","A surviving dart skips the removed point in one permutation step",2,permutation_skip_value),
 CHALLENGE("permutation-skip-closed","A permutation skip step stays in the surviving carrier",2,permutation_skip_closed),
 CHALLENGE("permutation-skip-left-inverse","Skipping through the inverse permutation undoes a forward skip",2,permutation_skip_left_inverse),
 CHALLENGE("permutation-skip-valid","Skipping a dart leaves a permutation of the surviving finite carrier",1,permutation_skip_valid),
 CHALLENGE("permutation-skip-inverse","The inverse of a finite permutation skip is the skip of the inverse",1,permutation_skip_inverse),
 CHALLENGE("permutation-skip-orbit","Each surviving finite permutation orbit is the old orbit minus the removed dart",2,permutation_skip_orbit),
 CHALLENGE("permutation-skip-singleton","Deleting the only carrier dart leaves an empty permutation graph",1,permutation_skip_singleton),
 CHALLENGE("permutation-skip-fixed","A surviving step is unchanged when the removed dart is fixed",2,permutation_skip_fixed),
 CHALLENGE("permutation-skip-bypass","A step entering the removed dart jumps to its surviving successor",2,permutation_skip_bypass),
 CHALLENGE("permutation-skip-unchanged","An old step whose target survives is unchanged by ordinary skip",2,permutation_skip_unchanged),
 CHALLENGE("map-walkup-e-edge-value","The coupled WalkupE edge reads the prescribed four-branch value",2,walkup_e_edge_value),
 CHALLENGE("map-walkup-e-step","The coupled edge is inverse face after inverse node and satisfies the surviving triple product",2,walkup_e_step),
 CHALLENGE("map-walkup-e-valid","Coupled WalkupE gives a valid raw map with the exact surviving fields",2,walkup_e_valid),
 CHALLENGE("map-walkup-e-two-fixed","If two map fields fix a dart, the third fixes it as well",2,walkup_e_two_fixed),
 CHALLENGE("map-cycle-valid","Cyclically permuting the three map fields preserves validity and the carrier",1,map_cycle_valid),
 CHALLENGE("map-cycle-orbits","Cyclically permuting a raw map permutes its three orbit descriptions",2,map_cycle_orbits),
 CHALLENGE("map-walkup-n-valid","WalkupN is valid with the coupled node and the skipped edge and face fields",2,walkup_n_valid),
 CHALLENGE("map-walkup-f-valid","WalkupF is valid with the coupled face and the skipped edge and node fields",2,walkup_f_valid),
 CHALLENGE("map-walkup-e-unchanged","A surviving edge whose relevant targets avoid the deletion is unchanged",2,walkup_e_unchanged),
 CHALLENGE("map-walkup-e-values","WalkupE reads the coupled edge and the skipped node and face",2,walkup_e_values),
 CHALLENGE("map-walkup-n-values","WalkupN reads the skipped edge, coupled node and skipped face",2,walkup_n_values),
 CHALLENGE("map-walkup-f-values","WalkupF reads the skipped edge and node and the coupled face",2,walkup_f_values),
 CHALLENGE("map-walkup-e-normalized-values","WalkupE equations on normalized source and destination fields",2,walkup_e_normal_values),
 CHALLENGE("map-walkup-n-normalized-values","WalkupN equations on normalized source and destination fields",2,walkup_n_normal_values),
 CHALLENGE("map-walkup-f-normalized-values","WalkupF equations on normalized source and destination fields",2,walkup_f_normal_values),
 CHALLENGE("map-rotation-products","The map product identity holds under all three cyclic orders",2,map_rotation_products),
 CHALLENGE("map-node-inverse-normalized","The inverse node on a carrier dart is face after edge",2,map_node_inverse_normalized),
 CHALLENGE("map-face-inverse-normalized","The inverse face on a carrier dart is edge after node",2,map_face_inverse_normalized),
 CHALLENGE("map-three-dart-nonplanar","A three-dart map whose node and face both traverse the triple has unequal Euler sides",2,map_three_dart_nonplanar),
 CHALLENGE("map-moebius-covers-if-minimal","A forbidden path covers its carrier if every smaller valid planar map has finite separation",2,moebius_covers),
 CHALLENGE("map-planar-jordan-step","Under separation for smaller maps, a valid planar map has no forbidden path",1,planar_jordan_step),
 CHALLENGE("map-planar-jordan","A valid Euler-planar map has no forbidden finite clink path",1,planar_jordan),
 CHALLENGE("map-walkup-e-clink","Deleting an edge dart preserves clink between survivors",2,walkup_e_clink),
 CHALLENGE("map-walkup-n-clink","Deleting a node dart preserves clink at surviving targets outside its face successor",2,walkup_n_clink),
 CHALLENGE("map-walkup-f-clink","Deleting a face dart preserves clink at surviving targets outside its face after edge",2,walkup_f_clink),
 CHALLENGE("map-walkup-e-clink-path","Edge deletion transports a clink path avoiding the cut",2,walkup_e_path),
 CHALLENGE("map-walkup-n-clink-path","Node deletion transports a clink path avoiding the cut and its exceptional tail target",2,walkup_n_path),
 CHALLENGE("map-walkup-f-clink-path","Face deletion transports a clink path avoiding the cut and its exceptional tail target",2,walkup_f_path),
 CHALLENGE("map-walkup-n-path-predecessor","For a nonfixed cut the exceptional face successor becomes the terminal node predecessor",2,walkup_n_path_predecessor),
 CHALLENGE("map-walkup-f-path-bypass","The exceptional forward face link bypasses a cut with nonfixed node step",2,walkup_f_path_bypass),
 CHALLENGE("map-walkup-n-path-unchanged","A surviving node step avoids both coupled exceptions",2,walkup_n_path_unchanged),
 CHALLENGE("map-walkup-e-loop-edge","At a deleted loop the WalkupE edge is ordinary permutation skip",2,walkup_e_loop_edge),
 CHALLENGE("map-walkup-e-edge-swap","Off loops the coupled edge swaps two surviving successors and transports the cross-edge test",2,walkup_e_edge_swap),
 CHALLENGE("map-walkup-e-edge-join","The nonloop noncrossing WalkupE edge joins the two cut darts",2,walkup_e_edge_join),
 CHALLENGE("map-walkup-e-edge-count","The actual WalkupE edge orbit count has the prescribed loop, split and merge changes",2,walkup_e_edge_count),
 CHALLENGE("map-closed-node-face","A carrier subset closed under node and face is closed under every map field",2,map_closed_node_face),
 CHALLENGE("map-closed-edge-face","A carrier subset closed under edge and face is closed under every map field",2,map_closed_edge_face),
 CHALLENGE("map-orbits-in-component","Each field orbit of a carrier dart lies in its map component",2,map_orbits_in_component),
 CHALLENGE("map-walkup-e-closed-subset","Deleting the dart from a closed carrier subset gives a closed subset in WalkupE",2,walkup_e_closed_subset),
 CHALLENGE("map-walkup-e-component-restrict","A surviving component lies in its old component and is unchanged away from the deletion",2,walkup_e_component_restrict),
 CHALLENGE("map-walkup-e-component-region","The new components of the old node and face targets cover the surviving affected component",2,walkup_e_component_region),
 CHALLENGE("map-clink-closure","Map closure equals closure under inverse node and face on carrier subsets",2,map_clink_closure),
 CHALLENGE("map-walkup-e-clink-region","The clink successors of the removed dart generate exactly the surviving old component",2,walkup_e_clink_region),
 CHALLENGE("component-class-image","Taking the component of each dart in a component gives the singleton family",2,component_class_image),
 CHALLENGE("map-walkup-e-seed-joins","A fixed edge or a noncrossing nonloop joins the two surviving component seeds",2,walkup_e_seed_joins),
 CHALLENGE("map-walkup-e-component-partition","WalkupE retains the unaffected component family and partitions it from the replacement components",2,walkup_e_component_partition),
 CHALLENGE("map-walkup-e-component-seeds","The affected components are the classes of the surviving node and face targets",2,walkup_e_component_seeds),
 CHALLENGE("map-walkup-e-affected-count","The affected family has size zero at a barb, one in the ordinary case, or two at a disconnecting crossed edge",2,walkup_e_affected_count),
 CHALLENGE("map-walkup-e-component-count","Old and new component counts are the unchanged count plus one and plus the affected count",2,walkup_e_component_count),
 CHALLENGE("map-walkup-e-dart-count","The dart count of a valid map is the successor of the dart count after WalkupE",2,walkup_e_dart_count),
 CHALLENGE("map-walkup-n-dart-count","WalkupN decreases the dart count by one",2,walkup_n_dart_count),
 CHALLENGE("map-walkup-f-dart-count","WalkupF decreases the dart count by one",2,walkup_f_dart_count),
 CHALLENGE("map-walkup-e-euler-left","WalkupE satisfies the left Euler correction and the ordering of the corrections",2,walkup_e_euler_left),
 CHALLENGE("map-walkup-e-euler-right","WalkupE satisfies the right Euler correction",2,walkup_e_euler_right),
 CHALLENGE("map-euler-empty","A map with an empty carrier has both Euler sides zero",1,map_euler_empty),
 CHALLENGE("map-walkup-e-euler-order","Euler inequality passes to the original map and Euler equality bounds the reduced map in reverse",2,walkup_e_euler_order),
 CHALLENGE("map-euler-inequality","Every valid finite map satisfies the Euler inequality",1,map_euler_inequality),
 CHALLENGE("map-planarity-euler","Map planarity is exactly equality of the two Euler sides",1,map_planarity_euler),
 CHALLENGE("map-walkup-e-planar","WalkupE preserves planarity of a valid finite map",2,walkup_e_planar),
 CHALLENGE("map-cycle-component","Cyclic field permutation preserves the component of a dart in a valid map",2,map_cycle_component),
 CHALLENGE("map-cycle-components","Cyclic field permutation preserves the component family of a valid map",1,map_cycle_components),
 CHALLENGE("map-cycle-planar","Cyclic field permutation preserves planarity of a valid finite map",1,map_cycle_planar),
 CHALLENGE("map-same-fields-component","Equal normalized fields determine the component of a carrier dart",2,map_same_fields_component),
 CHALLENGE("map-same-fields-components","Equal normalized fields determine the component family",2,map_same_fields_components),
 CHALLENGE("map-same-fields-planar","Equal normalized fields determine map planarity",2,map_same_fields_planar),
 CHALLENGE("map-walkup-n-planar","WalkupN preserves planarity of a valid finite map",2,walkup_n_planar),
 CHALLENGE("map-walkup-f-planar","WalkupF preserves planarity of a valid finite map",2,walkup_f_planar),
 CHALLENGE("map-walkup-f-face-surgery","The coupled WalkupF face is ordinary skip at a fixed field and otherwise swaps the two surviving face successors",2,walkup_f_face_surgery),
 CHALLENGE("map-paired-walkup-valid","Paired boundary deletion is valid, clips exactly two darts, and preserves planarity",2,map_paired_walkup_valid),
 CHALLENGE("map-paired-walkup-edge","Paired boundary deletion keeps the edge step at each surviving dart",2,map_paired_walkup_edge),
 CHALLENGE("map-paired-walkup-node","Paired boundary deletion has the two exact node target replacements",2,map_paired_walkup_node),
 CHALLENGE("map-paired-walkup-plain","Paired boundary deletion preserves plainness",2,map_paired_walkup_plain),
 CHALLENGE("map-paired-walkup-size","Paired boundary deletion decreases the dart count by two",2,map_paired_walkup_size),
 CHALLENGE("map-paired-walkup-node-orbit","A node orbit avoiding both deleted darts is unchanged",2,map_paired_walkup_node_orbit),
 CHALLENGE("map-paired-perimeter-vertices","The reduced perimeter is injective, uses surviving darts and contains the surviving original perimeter",2,map_paired_perimeter_vertices),
 CHALLENGE("map-paired-perimeter-geometry","The paired deletion retains a unique node perimeter and cubicity away from it",2,map_paired_perimeter_properties),
 CHALLENGE("map-paired-perimeter-fixed-links","The fixed-face reduction exposes the surviving tail and old terminal link",2,map_paired_perimeter_fixed_links),
 CHALLENGE("map-paired-perimeter-external-links","The external-face reduction exposes the surviving opening and terminal links",2,map_paired_perimeter_external_links),
 CHALLENGE("permutation-swap-orbits","Swapping successors splits one orbit or merges two at the chosen points",2,permutation_swap_orbits),
 CHALLENGE("permutation-swap-merged-orbit","Swapping successors at points of distinct orbits gives their exact union as the merged orbit",2,permutation_swap_merged_orbit),
 CHALLENGE("permutation-swap-merge-relation","After swapping successors from distinct orbits a point is reachable exactly by its old orbit or through the merged union",2,permutation_swap_merge_relation),
 CHALLENGE("permutation-swap-unaffected","Orbits avoiding both swapped points remain equal",2,permutation_swap_unaffected),
 CHALLENGE("permutation-swap-count","A successor swap increases or decreases the orbit count by one",2,permutation_swap_count),
 CHALLENGE("permutation-swap-split-orbit","One new orbit after a same-orbit successor swap is the old successor segment stopped at the two cuts",2,permutation_swap_split_orbit),
 CHALLENGE("orbit-symmetric","Finite permutation reachability is symmetric",2,orbit_symmetric),
 CHALLENGE("orbit-equal","Two points in one finite permutation orbit have equal orbits",2,orbit_equal),
 CHALLENGE("orbit-predecessor","Every point of a finite permutation orbit has a predecessor in that orbit",2,orbit_predecessor),
 CHALLENGE("orbit-disjoint-or-equal","Finite permutation orbits are disjoint or equal",2,orbit_disjoint),
 CHALLENGE("orbit-uniform-count","A finite permutation with equal orbit sizes counts its darts by a product",2,orbit_uniform_count),
 CHALLENGE("orbit-family-finite","A finite carrier has a finite orbit family",2,orbit_family_finite),
 CHALLENGE("orbit-family-union","The orbit family covers exactly the carrier",2,orbit_family_union),
 CHALLENGE("orbit-family-members","Orbit-family members are nonempty carrier subsets",2,orbit_family_members),
 CHALLENGE("orbit-cardinality","Orbit cardinality is bounded by finite carrier cardinality",2,orbit_cardinality),
 CHALLENGE("orbit-family-cardinality","The number of orbits is bounded by finite carrier cardinality",2,orbit_family_cardinality),
 CHALLENGE("map-from-functions","A finite endofunction system with node-face-edge identity is a map",1,map_from_functions),
 CHALLENGE("map-from-edge-node","Two permutations on a finite carrier construct a valid map with the prescribed fields",1,map_from_edge_node),
 CHALLENGE("replacement-edge-fields","The two-dart replacement is valid with its specified fields",0,replacement_edge_fields),
 CHALLENGE("replacement-triangle-fields","The triangle replacement is valid with its specified fields",0,replacement_triangle_fields),
 CHALLENGE("replacement-four-fields","The four-port replacement is valid with its specified fields",0,replacement_four_fields),
 CHALLENGE("replacement-five-fields","The five-port replacement is valid with its specified fields",0,replacement_five_fields),
 CHALLENGE("replacement-wheel-fields","The wheel replacement is valid with its specified fields",0,replacement_wheel_fields),
 CHALLENGE("replacement-edge-face-table","The two-dart replacement has the explicit face graph and dart count",0,replacement_edge_face_table),
 CHALLENGE("replacement-triangle-face-table","The triangle replacement has the explicit face graph and dart count",0,replacement_triangle_face_table),
 CHALLENGE("replacement-four-face-table","The four-port replacement has the explicit face graph and dart count",0,replacement_four_face_table),
 CHALLENGE("replacement-five-face-table","The eight-dart replacement has the explicit face graph and dart count",0,replacement_five_face_table),
 CHALLENGE("replacement-wheel-face-table","The wheel replacement has the explicit face graph and dart count",0,replacement_wheel_face_table),
 CHALLENGE("replacement-edge-component","The two-dart replacement is plain and has a single component",0,replacement_edge_component),
 CHALLENGE("replacement-triangle-component","The triangle replacement is plain and has a single component",0,replacement_triangle_component),
 CHALLENGE("replacement-four-component","The four-port replacement is plain and has a single component",0,replacement_four_component),
 CHALLENGE("replacement-five-component","The eight-dart replacement is plain and has a single component",0,replacement_five_component),
 CHALLENGE("replacement-wheel-component","The wheel replacement is plain and has a single component",0,replacement_wheel_component),
 CHALLENGE("replacement-edge-orbit-counts","The two-dart replacement has the given orbit counts and is bridgeless",0,replacement_edge_orbit_counts),
 CHALLENGE("replacement-triangle-orbit-counts","The triangle replacement has the given orbit counts and is bridgeless",0,replacement_triangle_orbit_counts),
 CHALLENGE("replacement-four-orbit-counts","The four-port replacement has the given orbit counts and is bridgeless",0,replacement_four_orbit_counts),
 CHALLENGE("replacement-five-orbit-counts","The eight-dart replacement has the given orbit counts and is bridgeless",0,replacement_five_orbit_counts),
 CHALLENGE("replacement-wheel-orbit-counts","The wheel replacement has the given orbit counts and is bridgeless",0,replacement_wheel_orbit_counts),
 CHALLENGE("replacement-edge-geometry","The two-dart replacement is planar and quasicubic off its perimeter",0,replacement_edge_geometry),
 CHALLENGE("replacement-triangle-geometry","The triangle replacement is planar and quasicubic off its perimeter",0,replacement_triangle_geometry),
 CHALLENGE("replacement-four-geometry","The four-port replacement is planar and quasicubic off both perimeters",0,replacement_four_geometry),
 CHALLENGE("replacement-five-geometry","The eight-dart replacement is planar and quasicubic off all five perimeters",0,replacement_five_geometry),
 CHALLENGE("replacement-wheel-geometry","The wheel replacement is planar and quasicubic off its perimeter",0,replacement_wheel_geometry),
 CHALLENGE("replacement-four-trace","Both four-port replacement traces have the prescribed equal pairs",1,replacement_four_trace),
 CHALLENGE("replacement-five-trace","Each short five-port replacement trace has its prescribed equal adjacent pair",1,replacement_five_trace),
 CHALLENGE("replacement-wheel-trace","The wheel replacement trace has three equal cyclically consecutive entries",1,replacement_wheel_trace),
 CHALLENGE("replacement-two-trace-shape","A trace of length two is constant",1,short_trace_two_shape),
 CHALLENGE("replacement-three-trace-shape","A trace of length three uses three different colors",1,short_trace_three_shape),
 CHALLENGE("replacement-four-trace-shape","A trace of length four is constant or has two color pairs",1,short_trace_four_shape),
 CHALLENGE("replacement-five-trace-shape","A trace of length five has a triple and two singleton colors",1,short_trace_five_shape),
 CHALLENGE("replacement-two-trace-compatibility","Two nonempty Kempe-closed families of length two have a compatible reversed pair",2,short_trace_two_compatibility),
 CHALLENGE("replacement-three-trace-compatibility","Two nonempty Kempe-closed families of length three have a compatible reversed pair",2,short_trace_three_compatibility),
 CHALLENGE("replacement-four-constant-switch","A constant four-trace supplies an actual adjacent-pair switch in its closed family",1,four_constant_switch),
 CHALLENGE("replacement-four-basis-palettes","A closed family that meets both four-port replacements contains a constant trace or both adjacent palettes",1,replacement_four_basis_palettes),
 CHALLENGE("replacement-four-trace-compatibility","Two closed families meeting both four-port replacements contain a compatible reversed pair",2,replacement_four_trace_compatibility),
 CHALLENGE("replacement-five-basis-support","The six actual five-port replacement hits imply the singleton support constraints",1,replacement_five_basis_support),
 CHALLENGE("replacement-five-support-switch","A four-active switch moves the other singleton to a neighbor in the punctured five-cycle",1,replacement_five_support_switch),
 CHALLENGE("replacement-five-support-overlap","Two five-port supports satisfying the local move and replacement clauses share an edge after reflection",2,replacement_five_support_overlap),
 CHALLENGE("replacement-five-trace-compatibility","Two closed families meeting all six five-port replacements contain a compatible reversed pair",2,replacement_five_trace_compatibility),
 CHALLENGE("replacement-four-chord-shortens","A chord in a nontrivial four-ring yields a nontrivial simple three-ring",2,replacement_four_chord_shortens),
 CHALLENGE("replacement-five-chord-shortens","A chord in a nontrivial five-ring yields a nontrivial simple three- or four-ring",2,replacement_five_chord_shortens),
 CHALLENGE("replacement-two-basis-hits","A chordless two-port cut disk meets its smaller replacement across the seam",1,replacement_two_basis_hits),
 CHALLENGE("replacement-three-basis-hits","A chordless three-port cut disk meets its smaller replacement across the seam",1,replacement_three_basis_hits),
 CHALLENGE("replacement-four-basis-hits","A chordless four-port cut disk meets both smaller replacements across the seam",1,replacement_four_basis_hits),
 CHALLENGE("replacement-five-basis-hits","A chordless five-port cut disk meets all six smaller replacements across the seam",1,replacement_five_basis_hits),
 CHALLENGE("replacement-two-edge-boundary-chordless","A two-port simple edge boundary in a bridgeless map is chordless",1,short_two_edge_boundary_chordless),
 CHALLENGE("replacement-two-rlink-ring","Two linked carrier darts on distinct faces form a simple two-ring",2,replacement_two_rlink_ring),
 CHALLENGE("replacement-three-rlink-ring","Three cyclically linked darts on distinct faces form a simple three-ring",2,replacement_three_rlink_ring),
 CHALLENGE("replacement-four-rlink-ring","Four cyclically linked darts on distinct faces form a simple four-ring",2,replacement_four_rlink_ring),
 CHALLENGE("replacement-three-edge-boundary-chordless","A three-port simple edge boundary in a bridgeless map is chordless",1,short_three_edge_boundary_chordless),
 CHALLENGE("replacement-edge-perimeters","The two-dart replacement has its specified node perimeter",0,replacement_edge_perimeters),
 CHALLENGE("replacement-triangle-perimeters","The triangle replacement has its specified node perimeter",0,replacement_triangle_perimeters),
 CHALLENGE("replacement-four-perimeters","Both four-port replacement orientations are node perimeters",0,replacement_four_perimeters),
 CHALLENGE("replacement-five-perimeters","All five orientations of the eight-dart replacement are node perimeters",0,replacement_five_perimeters),
 CHALLENGE("replacement-wheel-perimeters","The wheel replacement has its specified node perimeter",0,replacement_wheel_perimeters),
 CHALLENGE("replacement-matching-four-ports","A noncrossing matching on four ports has one of the two cyclic adjacent pairings",1,replacement_matching_four_ports),
 CHALLENGE("structure-map-valid","Dense structural witnesses give raw map validity",1,dense_map_valid),
 CHALLENGE("indexed-structure-map-valid","Indexed structural witnesses give raw map validity",1,indexed_map_valid),
 CHALLENGE("map-empty-valid","The empty map is a valid finite map",0,map_empty_valid),
 CHALLENGE("map-empty-carrier-colorable","A map with empty normalized dart carrier is colorable",1,map_empty_carrier_colorable),
 CHALLENGE("map-empty-colorable","The empty finite map is colorable",0,map_empty_colorable),
 CHALLENGE("map-counterexample-valid","Every noncolorable map is raw valid and fixed by normalization",1,map_counterexample_valid),
 CHALLENGE("map-bad-size-member","Membership in the bounded size set is a bound and a raw counterexample witness",2,map_bad_size_member),
 CHALLENGE("map-counterexample-bad-sizes","A counterexample supplies a natural size in its own nonempty bounded bad-size set",1,map_counterexample_bad_sizes),
 CHALLENGE("map-counterexample-exists-minimal","Every eligible noncolorable input implies the existence of a minimal counterexample",1,map_counterexample_exists_minimal),
 CHALLENGE("minimal-counterexample-reduction","Absence of minimal counterexamples implies the combinatorial four-color statement",0,minimal_counterexample_reduction),
 CHALLENGE("orbit-invariant","A function invariant under one step is constant on every orbit",2,orbit_invariant),
 CHALLENGE("orbit-sequence-reachable","A finite sequence of permutation steps stays in the initial orbit",2,orbit_sequence),
 CHALLENGE("orbit-representative-cardinality","Invariant orbit representatives count the orbit family by their fixed points",2,orbit_representative_cardinality),
 CHALLENGE("map-normal-valid","Normalized maps are valid",1,map_normal_valid),
 CHALLENGE("map-restriction-valid","The canonical restriction to a closed carrier subset is valid with exact normalized fields",2,map_restriction_valid),
 CHALLENGE("map-restriction-values","Restriction to a closed carrier subset preserves the three values there",2,map_restriction_values),
 CHALLENGE("map-restriction-walkup","WalkupE outside a closed subset preserves its exact restricted map",2,map_restriction_walkup),
 CHALLENGE("map-restriction-orbits","The three orbits of a dart in a closed subset agree with its orbits in the restriction",2,map_restriction_orbits),
 CHALLENGE("map-restriction-planar","Restriction of a planar map to a closed carrier subset is planar",2,map_restriction_planar),
 CHALLENGE("map-restriction-eligible","Restriction of an eligible map to a closed carrier subset is eligible",2,map_restriction_eligible),
 CHALLENGE("map-restriction-component-smaller","Restriction to a proper component of an eligible map gives a strictly smaller eligible map",2,map_restriction_component_smaller),
 CHALLENGE("map-colorable-components","Colorable component restrictions give a coloring of the whole finite map",1,map_colorable_components),
 CHALLENGE("map-minimal-connected","A minimal counterexample has nonempty dart carrier and is connected",1,map_minimal_connected),
 CHALLENGE("map-permutations","Normalized map selectors are finite carrier permutations",1,map_permutations),
 CHALLENGE("map-closed-carrier","Every normalized map preserves its dart carrier",1,map_closed_carrier),
 CHALLENGE("component-subset","A component is contained in the dart carrier",2,component_subset),
 CHALLENGE("component-self","A dart belongs to its component",2,component_self),
 CHALLENGE("component-outside","An out-of-carrier start has empty component",2,component_outside),
 CHALLENGE("component-least","A component lies in every closed dart subset containing its start",2,component_least),
 CHALLENGE("component-transitive","A reachable dart has a smaller component",2,component_transitive),
 CHALLENGE("component-closed","Components are closed under all map permutations",2,component_closed),
 CHALLENGE("component-closed-complement","The complement of a closed dart subset is closed",2,component_complement),
 CHALLENGE("component-symmetric","Component reachability is symmetric",2,component_symmetric),
 CHALLENGE("component-equal","Two darts in one component have equal components",2,component_equal),
 CHALLENGE("component-disjoint-or-equal","Components are disjoint or equal",2,component_disjoint),
 CHALLENGE("component-finite","Every component is finite",2,component_finite),
 CHALLENGE("component-family-members","Component-family members are nonempty dart subsets",2,component_members),
 CHALLENGE("component-family-union","Components cover exactly the dart carrier",1,component_union),
 CHALLENGE("component-family-finite","The component family is finite",1,component_family_finite),
 CHALLENGE("component-cardinality","Component cardinality is bounded by the dart cardinality",2,component_cardinality),
 CHALLENGE("component-family-cardinality","The number of components is bounded by the dart cardinality",1,component_family_cardinality),
 CHALLENGE("component-ranked-cover","Strictly decreasing adjacent parent ranks connect every dart to the root",2,component_ranked_cover),
 CHALLENGE("component-family-singleton","A root reaching every dart gives exactly one component",2,component_family_singleton),
 CHALLENGE("structure-connected","Dense structural ranks connect every dart to zero",1,dense_connected),
 CHALLENGE("indexed-structure-connected","Indexed structural ranks connect every dart to zero",1,indexed_connected),
 CHALLENGE("structure-endpoint-sparse","Endpoint rows give node-orbit sparsity",1,dense_endpoint_sparse),
 CHALLENGE("indexed-structure-endpoint-sparse","Indexed endpoint rows give node-orbit sparsity",1,indexed_endpoint_sparse),
 CHALLENGE("structure-map-radius","Dense radius witnesses give radius two in the ring kernel",1,dense_radius),
 CHALLENGE("structure-map-triad","Four contract edges have a semantic triad witness",1,dense_triad),
 CHALLENGE("indexed-structure-map-triad","Indexed four-edge contracts have a semantic triad witness",1,indexed_triad),
 CHALLENGE("structure-graph-labels","Dense adjacency rows identify the labeled graph",1,dense_graph_labels),
 CHALLENGE("indexed-structure-graph-labels","Sparse incidence witnesses identify the labeled graph",1,indexed_graph_labels),
 CHALLENGE("structure-directed-labels","Dense adjacency rows identify ordered incidences",1,dense_directed_labels),
 CHALLENGE("indexed-structure-directed-labels","Sparse incidence witnesses identify ordered incidences",1,indexed_directed_labels),
 CHALLENGE("structure-neighbor-symmetry","Dense neighbor incidences are symmetric and bounded",2,dense_neighbor_symmetry),
 CHALLENGE("indexed-structure-neighbor-symmetry","Sparse neighbor incidences are symmetric and bounded",2,indexed_neighbor_symmetry),
 CHALLENGE("structure-edge-distinct","Dense dart endpoints have distinct vertex labels",1,dense_edge_distinct),
 CHALLENGE("indexed-structure-edge-distinct","Sparse dart endpoints have distinct vertex labels",1,indexed_edge_distinct),
 CHALLENGE("structure-neighbor-distinct","Dense neighbor incidences have distinct endpoints",2,dense_neighbor_distinct),
 CHALLENGE("indexed-structure-neighbor-distinct","Sparse neighbor incidences have distinct endpoints",2,indexed_neighbor_distinct),
 CHALLENGE("structure-soundness","Dense structural checks imply the complete semantic conclusion",1,dense_structure_soundness),
 CHALLENGE("indexed-structure-soundness","Indexed structural checks imply the complete semantic conclusion",1,indexed_structure_soundness),
 CHALLENGE("structure-face-labels","Face labels are constant on each face orbit",2,structure_face_labels),
 CHALLENGE("structure-diagram-label-rows","Structural face labels lie on the dual vertices and are preserved by face steps, with exact edge readback",1,structure_diagram_label_rows),
 CHALLENGE("structure-diagram-face-representatives","The structural representative indexed by a dart label lies in its face",1,structure_diagram_face_representatives),
 CHALLENGE("structure-adjacency-cardinality","Adjacency count is the cardinality of its index fiber",2,adjacency_cardinality),
 CHALLENGE("encoding-ring-labels","The compact decoded ring is the named structural ring",1,encoding_ring_labels),
 CHALLENGE("encoding-names","Compact encoding names form an injection on their index ordinal",1,encoding_names),
 CHALLENGE("encoding-group-cardinality","Group occurrence count is the cardinality of its index fiber",2,encoding_group_cardinality),
 CHALLENGE("encoding-degree-cardinality","The degree sum counts numbered neighbor positions",2,encoding_degrees),
 CHALLENGE("encoding-cross-degree-cardinality","The cross-degree sum counts numbered cross-edge positions",2,encoding_cross_degrees),
 CHALLENGE("encoding-vertices","Compact decoded vertices are precisely the names at valid indices",1,encoding_vertices),
 CHALLENGE("encoding-edges-subset","Every compact edge is a relabeled neighbor edge",1,encoding_edges_subset),
 CHALLENGE("encoding-group-injective","Distinct boundary positions have distinct numbered vertices",1,encoding_group_unique),
 CHALLENGE("structure-count-injective","Count-one fibers make a native list injective",1,structure_count_injective),
 CHALLENGE("structure-cyclic-no-two-cycle","A cyclic list with more than two entries has no period-two index",2,structure_cyclic_no_two_cycle),
 CHALLENGE("encoding-neighbors-injective","Checked neighbor rows are injective lists",1,encoding_neighbors_injective),
 CHALLENGE("encoding-cross-injective","Checked cross-edge rows are injective lists",1,encoding_cross_injective),
 CHALLENGE("encoding-neighbor-incidences","The degree sum is the cardinality of ordered neighbor incidences",1,encoding_neighbor_incidences),
 CHALLENGE("encoding-neighbor-condition","Dense structure supplies bounded symmetric loop-free encoding neighbors",1,dense_encoding_neighbor_condition),
 CHALLENGE("indexed-encoding-neighbor-condition","Indexed structure supplies bounded symmetric loop-free encoding neighbors",1,indexed_encoding_neighbor_condition),
 CHALLENGE("encoding-soundness","Dense compact encoding has the exact semantic conclusion",1,dense_encoding_soundness),
 CHALLENGE("indexed-encoding-soundness","Indexed compact encoding has the exact semantic conclusion",1,indexed_encoding_soundness),
 CHALLENGE("encoding-edges-equal","Incidence exhaustion identifies the decoded and relabeled edge sets",1,encoding_edges_equal),
 CHALLENGE("encoding-incidence-exhaustion","Every neighbor incidence is represented by an encoded oriented edge",1,encoding_incidence_exhaustion),
 CHALLENGE("encoding-cross-incidences","The cross-degree sum is the cardinality of ordered cross incidences",1,encoding_cross_incidences),
 CHALLENGE("encoding-edge-cardinality","Unordered edge match count is the cardinality of its index fiber",2,encoding_edge_cardinality),
 CHALLENGE("encoding-internal-unique","Equal internal edges in either orientation have equal indices",2,encoding_internal_unique),
 CHALLENGE("encoding-boundary-unique","Equal cyclic boundary edges in either orientation have equal indices",2,encoding_boundary_unique),
 CHALLENGE("structure-contract-label-bounds","Each stored contraction endpoint is a vertex index",1,dense_contract_bounds),
 CHALLENGE("indexed-structure-contract-label-bounds","Indexed structural checks bound stored contraction endpoints",1,indexed_contract_bounds),
 CHALLENGE("encoding-contract","Compact contraction edges are the relabeled structural contraction",1,dense_encoding_contract),
 CHALLENGE("indexed-encoding-contract","Indexed compact contraction edges are the relabeled structural contraction",1,indexed_encoding_contract),
 CHALLENGE("structure-ring-labels","Ring rows identify the labeled boundary function",1,dense_ring_labels),
 CHALLENGE("indexed-structure-ring-labels","Indexed ring rows identify the labeled boundary function",1,indexed_ring_labels),
 CHALLENGE("structure-contract-labels","Contract rows identify the unordered labeled edge set",1,dense_contract_labels),
 CHALLENGE("indexed-structure-contract-labels","Indexed contract rows identify the unordered labeled edge set",1,indexed_contract_labels),
 CHALLENGE("structure-map-contract","Dense structural rows give the complete contract predicate",1,dense_contract),
 CHALLENGE("indexed-structure-map-contract","Indexed structural rows give the complete contract predicate",1,indexed_contract),
 CHALLENGE("structure-incidence-cardinality","The incidence count counts its selected face-cycle indices",2,incidence_cardinality),
 CHALLENGE("structure-map-endpoints","Contract rows identify the semantic endpoint list",1,dense_endpoints),
 CHALLENGE("indexed-structure-map-endpoints","Indexed contract rows identify the semantic endpoint list",1,indexed_endpoints),
 CHALLENGE("structure-map-embeddable","Dense structural witnesses give the complete patch eligibility predicate",1,dense_embeddable),
 CHALLENGE("indexed-structure-map-embeddable","Indexed structural witnesses give the complete patch eligibility predicate",1,indexed_embeddable),
 CHALLENGE("indexed-structure-map-radius","Indexed radius witnesses give radius two in the ring kernel",1,indexed_radius),
 CHALLENGE("map-face-band-complement","Avoiding a face band is disjointness from its generating image",2,face_band_complement),
 CHALLENGE("structure-intersection-disjoint","Zero intersection count means disjoint list images",2,intersection_disjoint),
 CHALLENGE("structure-intersection-cardinality","Intersection counts count indices whose values belong to the other image",2,intersection_cardinality),
 CHALLENGE("structure-occurrence-membership","A positive occurrence count is image membership",2,occurrence_membership),
 CHALLENGE("structure-occurrence-cardinality","Occurrence counts are cardinalities of selected indices",2,occurrence_cardinality),
 CHALLENGE("structure-node-head-cardinality","Node-head counts are cardinalities of the representative indices",2,node_head_cardinality),
 CHALLENGE("structure-face-head-cardinality","Face-head counts are cardinalities of the representative indices",2,face_head_cardinality),
 CHALLENGE("structure-edge-head-cardinality","Edge-head counts are cardinalities of the representative indices",2,edge_head_cardinality),
 CHALLENGE("structure-cycle-index-orbit","Every position of a checked cycle is reachable from its head",2,cycle_index_orbit),
 CHALLENGE("structure-cycle-member-orbit","Every occurring dart of a checked cycle is in its head orbit",2,cycle_member_orbit),
 CHALLENGE("structure-cycle-orbit-image","The image of a checked cycle is precisely its head orbit",1,cycle_orbit_image),
 CHALLENGE("indexed-orbit-head","Cyclic positions place the listed head in the dart orbit",2,indexed_head_orbit),
 CHALLENGE("indexed-orbit-head-position","The head lies in its orbit with position zero",2,indexed_head_position),
 CHALLENGE("indexed-cycle-invariant","The indexed cycle list is constant on each orbit",2,indexed_cycle_invariant),
 CHALLENGE("indexed-cycle-enumeration","Every listed position decodes a dart in the orbit with that position",2,indexed_cycle_enumeration),
 CHALLENGE("structure-cycle-bijection","A checked cycle bijectively enumerates its head orbit",1,dense_cycle_bijection),
 CHALLENGE("indexed-cycle-bijection","An indexed cycle bijectively enumerates its dart orbit",2,indexed_cycle_bijection),
 CHALLENGE("indexed-cycle-valid","The indexed partition validates the dense cycle test",2,indexed_cycle_valid),
 CHALLENGE("indexed-cycle-membership","Present darts in an indexed cycle are exactly those with its head",2,indexed_cycle_membership),
 CHALLENGE("indexed-structure-dense","Indexed structure validation gives the exact dense structural check",1,indexed_structure_dense),
 CHALLENGE("structure-node-table-cycles","Dense node lists bijectively enumerate their dart orbits",1,dense_node_cycles),
 CHALLENGE("structure-face-table-cycles","Dense face lists bijectively enumerate their dart orbits",1,dense_face_cycles),
 CHALLENGE("indexed-structure-node-table-cycles","Indexed node lists bijectively enumerate their dart orbits",1,indexed_node_cycles),
 CHALLENGE("indexed-structure-face-table-cycles","Indexed face lists bijectively enumerate their dart orbits",1,indexed_face_cycles),
 CHALLENGE("structure-map-bridgeless","Dense structural face witnesses exclude bridges",1,dense_bridgeless),
 CHALLENGE("indexed-structure-map-bridgeless","Indexed structural face witnesses exclude bridges",1,indexed_bridgeless),
 CHALLENGE("structure-map-patch-geometry","Dense structural witnesses give the patch geometry",1,dense_patch_geometry),
 CHALLENGE("indexed-structure-map-patch-geometry","Indexed structural witnesses give the patch geometry",1,indexed_patch_geometry),
 CHALLENGE("structure-map-simple-ring","Dense structural ring rows give a simple node ring",1,dense_simple_ring),
 CHALLENGE("indexed-structure-map-simple-ring","Indexed structural ring rows give a simple node ring",1,indexed_simple_ring),
 CHALLENGE("structure-map-arities","Dense cycle lengths give quasicubic nodes and ring face arities",1,dense_arities),
 CHALLENGE("indexed-structure-map-arities","Indexed cycle lengths give quasicubic nodes and ring face arities",1,indexed_arities),
 CHALLENGE("structure-map-plain-connected","Dense structural witnesses give a plain connected map",1,dense_plain_connected),
 CHALLENGE("indexed-structure-map-plain-connected","Indexed structural witnesses give a plain connected map",1,indexed_plain_connected),
 CHALLENGE("structure-map-planar","Dense structural witnesses give a valid planar map",1,dense_map_planar),
 CHALLENGE("indexed-structure-map-planar","Indexed structural witnesses give a valid planar map",1,indexed_map_planar),
 CHALLENGE("structure-edge-orbit-count","Checked edge heads count involution orbits",1,dense_edge_count),
 CHALLENGE("indexed-structure-edge-orbit-count","Indexed edge heads count involution orbits",1,indexed_edge_count),
 CHALLENGE("structure-node-orbit-count","Checked node heads count node orbits",1,dense_node_count),
 CHALLENGE("structure-face-orbit-count","Checked face heads count face orbits",1,dense_face_count),
 CHALLENGE("indexed-structure-node-orbit-count","Indexed node heads count node orbits",1,indexed_node_count),
 CHALLENGE("indexed-structure-face-orbit-count","Indexed face heads count face orbits",1,indexed_face_count),
 CHALLENGE("to-color-word-identity","Word normalization fixes color words",1,word_identity),
 CHALLENGE("to-color-identity","Color normalization fixes the four colors",1,color_identity),
 CHALLENGE("to-color-word-idempotent","Color word normalization is idempotent",1,word_idempotent),
 CHALLENGE("to-trace-idempotent","Closed trace normalization is idempotent",1,trace_idempotent),
 CHALLENGE("diagram-vanishing-folds","Vanishing join folds are quantified vanishing row checks",2,vanishing_folds),
 CHALLENGE("boolean-support-or-zero","Vanishing joins are conjunctions of vanishing summands",2,boolean_support_or_zero_statement),
 CHALLENGE("diagram-interior-support","The interior meet fold is a quantified edge check on a Boolean support",2,interior_support),
 CHALLENGE("boolean-support-and","Support interpretation preserves conjunction",2,boolean_support_and_statement),
 CHALLENGE("boolean-support-not","A nonzero support deciding a value also decides its complement",2,boolean_support_not_statement),
 CHALLENGE("boolean-support-rounded","Nonzero supports preserve rounded Boolean inputs",2,boolean_support_rounded_statement),
 CHALLENGE("finite-boolean-support","A nonzero Boolean mask has a nonzero refinement deciding a finite family",2,finite_boolean_support),
 CHALLENGE("unordered-edge-color-transport","Distinct endpoint values are independent of the ordered presentation of an edge",2,upair_color_transport),
 CHALLENGE("diagram-extension-exclusion","A successful interior check cannot avoid collision on a semantically bad boundary",2,extension_exclusion),
 CHALLENGE("diagram-supported-coloring","Supported successful checks construct a proper four-coloring",2,supported_coloring),
 CHALLENGE("diagram-supported-trace","The supported graph coloring preserves the exact boundary trace",2,supported_trace),
 CHALLENGE("diagram-support-boundary-edges","The supported coloring is proper on the cyclic boundary edges",2,supported_boundary_edges),
 CHALLENGE("diagram-supported-boundary-value","The supported coloring agrees pointwise with the original rounded boundary colors",2,supported_boundary_value),
 CHALLENGE("color-word-trace-proper","A valid nonzero trace separates cyclic adjacent colors",2,trace_word_proper),
 CHALLENGE("color-xor-diagonal","Equal colors have zero color difference",1,color_xor_diagonal),
 CHALLENGE("color-bit-reconstruction","The two color bits reconstruct the normalized color",1,color_reconstruction),
 CHALLENGE("color-xor-bits","Color difference is Boolean xor on each bit",2,color_xor_bits),
 CHALLENGE("color-xor-cancel","Taking a color difference twice recovers the normalized color",2,color_xor_cancel),
 CHALLENGE("color-xor-commutative","Color difference is symmetric on arbitrary inputs",2,color_xor_commutative),
 CHALLENGE("color-xor-associative","Color difference associates without typing assumptions",2,color_xor_associative),
 CHALLENGE("color-xor-zero","Zero is neutral after color normalization",1,color_xor_zero),
 CHALLENGE("color-xor-prefix-zero","An empty XOR prefix is zero",2,xor_prefix_zero),
 CHALLENGE("color-xor-prefix-head","Split a nonempty XOR prefix at its first index",2,xor_prefix_head),
 CHALLENGE("color-trace-xor-empty","An empty trace has zero XOR",0,trace_xor_empty),
 CHALLENGE("color-trace-xor-cons","Trace XOR separates the first entry from the remaining word",2,trace_xor_cons),
 CHALLENGE("color-trace-xor-closed","Trace XOR always yields one of the four colors",1,trace_xor_closed),
  CHALLENGE("color-active-count-empty","An empty trace has no active entries",2,active_count_empty),
  CHALLENGE("color-active-count-cons","Active counts separate the head and tail",2,active_count_cons),
  CHALLENGE("color-count-zero-length","Zero length reduces semantic counters to their empty conditions",2,count_zero_length),
  CHALLENGE("color-count-zero-ticks","All 24 native zero-length count interfaces",2,count_zero_ticks),
  CHALLENGE("color-trace-xor-normalized","Trace XOR ignores list normalization",1,trace_xor_normalized),
  CHALLENGE("color-trace-support-cons","Nonzero trace support separates head and tail",2,trace_support_cons),
  CHALLENGE("color-xor-target","XOR cancellation transports equality targets",2,xor_target),
  CHALLENGE("color-count-cons-components","Semantic counter cons from shared support, length, active count and XOR laws",2,count_cons_components),
  CHALLENGE("color-count-fixed-heads","Semantic count transitions for all nonzero heads and tick shapes",2,count_fixed_heads),
  CHALLENGE("color-count-positive","Positive-length semantic counts split by their three nonzero heads",2,count_positive),
  CHALLENGE("color-count-positive-ticks","All 24 native positive-length count interfaces",2,count_positive_ticks),
 CHALLENGE("diagram-deterministic-step","One-color weighted states simulate the four-coordinate scan step",2,deterministic_step_law),
 CHALLENGE("diagram-deterministic-run","One-color weighted states simulate the complete row fold",2,deterministic_run_law),
 CHALLENGE("diagram-deterministic-scan","Scan acceptance is the scalar coefficient with empty remainder and final color zero",2,deterministic_scan_law),
 CHALLENGE("diagram-color-scan-empty","An empty scalar scan tests empty trace and zero initial color",1,color_scan_empty_law),
 CHALLENGE("diagram-color-scan-cons","A scalar scan consumes one nonzero trace letter and the current color weight",2,color_scan_cons_law),
 CHALLENGE("color-path-trace-shape","Open traces are lists of the original normalized length",2,path_shape),
 CHALLENGE("color-path-trace-empty","The open trace of an empty list is empty",1,color_path_empty),
 CHALLENGE("color-path-trace-cons","Open traces commute with cons and the adjacent head difference; X=(head,tail)",2,color_path_cons),
 CHALLENGE("color-path-trace-cyclic","Closing an open color-word trace at its head gives its cyclic trace",1,color_path_cyclic),
 CHALLENGE("color-path-trace-xor","The XOR of an open trace is the difference of its first and terminal colors",2,color_path_trace_xor),
 CHALLENGE("color-trace-xor-zero","The XOR of a cyclic color-word trace is zero",1,color_trace_xor_zero),
 CHALLENGE("color-incoming-from-shape","An incoming trace is a list of the source length",2,color_incoming_shape),
 CHALLENGE("color-incoming-from-empty","An empty source has an empty incoming trace",1,color_incoming_empty),
 CHALLENGE("color-incoming-from-cons","The incoming trace of a cons starts with its entering difference",2,color_incoming_cons),
 CHALLENGE("color-incoming-trace-forward","One left rotation sends the incoming cycle trace to the native forward trace",1,color_incoming_forward),
 CHALLENGE("color-incoming-from-last","The incoming cyclic trace is independent of the empty-list default",2,color_incoming_last),
 CHALLENGE("color-member","A clamped color belongs to the four-color carrier",1,color_member),
 CHALLENGE("color-word-empty","The empty list is a color word",0,color_word_empty),
 CHALLENGE("color-word-cons","Prepending a clamped color preserves color words",2,color_word_cons),
 CHALLENGE("diagram-weighted-word-empty","The empty word supports every Boolean mask",1,weighted_word_empty),
 CHALLENGE("diagram-weighted-word-cons","Prepend a supported color: X=(row,rows), Y=(color,(word,support))",2,weighted_word_cons),
 CHALLENGE("diagram-scan-witness","A nonzero supported scan of a list yields a weighted color word with its open trace",2,scan_witness),
 CHALLENGE("diagram-compatibility-weights-shape","Compatibility rows form a list of the group length",2,compatibility_weights_shape),
 CHALLENGE("diagram-observation-weights-shape","Observation rows form a list of the group length",2,observation_weights_shape),
 CHALLENGE("diagram-compatibility-weights-value","Compatibility row at a group index; X=(groups,index)",2,compatibility_weights_value),
 CHALLENGE("diagram-observation-weights-value","Observation row at a group index; X=(groups,index)",2,observation_weights_value),
 CHALLENGE("diagram-compatibility-scalar","Zero-initialized compatibility is the scalar scan",2,compatibility_scalar),
 CHALLENGE("diagram-compatibility-witness","Compatibility yields a supported cyclic color word; Y=(bits,(trace,support))",2,compatibility_witness),
 CHALLENGE("diagram-observation-scalar","An arbitrary palette observer is a scalar scan starting at zero",2,observation_scalar),
 CHALLENGE("diagram-observation-witness","Observation yields a supported cyclic word; Y=((palette,(bits,guard)),(trace,support))",2,observation_witness),
 CHALLENGE("diagram-observation-guard","A nonempty observation retains its guard; Y=(palette,(bits,(guard,trace)))",2,observation_guard),
 CHALLENGE("color-palette-inverse","All 24 color permutations have the stated inverses",1,palette_inverse),
 CHALLENGE("color-palette-affine","All 24 color permutations transport XOR differences affinely",2,palette_affine),
 CHALLENGE("color-palette-valid","All 24 palette graphs permute the four colors",0,palette_valid),
 CHALLENGE("color-palette-trace","Pointwise palette relabeling transports cyclic traces",2,palette_trace),
 CHALLENGE("diagram-observation-point","Supported observation rows identify the boundary colors",2,observation_points),
 CHALLENGE("diagram-observation-trace","Supported observation words give inverse-paletted boundary traces",2,observation_traces),
 CHALLENGE("diagram-observation-exclusion","A good trace excludes every guarded palette observation",2,observation_exclusions),
 CHALLENGE("diagram-word-coloring-function","Direct boundary-word coloring is a function on the decoded vertices with four-color range",2,word_coloring_function),
 CHALLENGE("diagram-word-coloring-boundary","Direct boundary-word coloring reads the ring index; Y=(index,(support,(bits,word)))",2,word_coloring_boundary),
 CHALLENGE("diagram-word-coloring-interior-value","The direct word coloring preserves interior vertex values; Y=(input,vertex)",2,word_coloring_interior_value),
 CHALLENGE("diagram-word-coloring-interior","The direct word coloring preserves interior edge properness",2,word_coloring_interior),
 CHALLENGE("diagram-compatible-neighbor","An accepted boundary color differs from every supported neighbor; X=(neighbors,color), Y=(support,(bits,neighbor))",2,compatible_neighbor),
 CHALLENGE("diagram-word-coloring-cross","A supported compatibility word is proper on cross edges",2,word_coloring_cross),
 CHALLENGE("diagram-word-coloring-boundary-edges","A valid nonzero trace makes the direct word coloring proper on ring edges",2,word_coloring_boundary_edges),
 CHALLENGE("diagram-word-coloring-trace","Direct word coloring preserves its boundary trace",2,word_coloring_trace),
 CHALLENGE("diagram-word-coloring-proper","Interior checks and an accepted compatible word produce a proper coloring",2,word_coloring_proper),
 CHALLENGE("diagram-word-extension","The checked interior and compatible boundary word extend, hence are semantically good",2,word_extension),
 CHALLENGE("diagram-seed-row-sound","Raw interior and compatibility checks are absorbed by semantic goodness",2,seed_row_sound),
 CHALLENGE("diagram-seed-sound","The full seed fold is absorbed by semantic goodness",2,seed_sound),
 CHALLENGE("diagram-model-semantic","Compiled goodness equals guarded semantic goodness",2,model_semantic),
 CHALLENGE("diagram-empty-observation","Empty observers show why global observation exclusion must retain a guard",1,empty_observation),
 CHALLENGE("diagram-weighted-word-refine","Acceptance of a fixed weighted word survives refining the common support",2,weighted_word_refine),
 CHALLENGE("color-trace-list","Every cyclic color trace is a list",1,color_trace_list),
 CHALLENGE("color-trace-value","A cyclic color trace reads the difference of consecutive colors at each index",2,color_trace_value),
 CHALLENGE("trace-space-list","Every member of a trace space is a list",2,trace_space_list),
 CHALLENGE("trace-space-finite","Every fixed-length trace space is finite",1,trace_space_finite),
 CHALLENGE("color-nonzero-xor-third","Two distinct nonzero colors and their XOR exhaust the nonzero colors",2,color_nonzero_xor_third),
 CHALLENGE("color-palette-affine-on","An arbitrary permutation of the palette transports XOR differences affinely",2,color_palette_affine_on),
 CHALLENGE("color-word-palette-trace-on","The pointwise action of an arbitrary palette transports the trace of a color word",2,color_word_palette_trace_on),
 CHALLENGE("trace-palette-rows","A palette action preserves list length and gives its color-difference action at every index",1,trace_palette_rows),
 CHALLENGE("map-palette-coloring-values","A palette permutation gives a proper map coloring with exactly the relabeled clamped values",2,map_palette_coloring_values),
 CHALLENGE("map-trace-family-palette","Every permutation of the palette preserves membership in a perimeter trace family",2,map_trace_family_palette),
 CHALLENGE("color-word-distinct-trace","A color word with distinct cyclic neighbors gives a trace in its trace space",1,color_word_distinct_trace),
 CHALLENGE("map-boundary-trace-valid","A proper coloring realizes a trace in the trace space of a valid map's node perimeter",2,map_boundary_trace_valid),
 CHALLENGE("map-boundary-edge-trace-valid","A proper coloring realizes a trace in the trace space of a valid map's simple edge perimeter",2,map_boundary_edge_trace_valid),
 CHALLENGE("map-boundary-incoming-valid","A proper coloring realizes an incoming trace in the same trace space",2,map_boundary_incoming_valid),
 CHALLENGE("map-trace-family-finite","The semantic map trace family is a finite subset of its trace space",2,map_trace_family_finite),
 CHALLENGE("map-trace-family-member","A trace belongs to the perimeter family exactly when a proper coloring realizes it",2,map_trace_family_member),
 CHALLENGE("map-edge-trace-family-member","A trace belongs to the simple edge perimeter family exactly when a proper coloring realizes it",2,map_edge_trace_family_member),
 CHALLENGE("map-trace-family-empty","An empty perimeter has exactly the empty trace if the map is colorable and no traces otherwise",2,map_trace_family_empty),
 CHALLENGE("map-incoming-trace-family-member","An incoming trace belongs to the perimeter family exactly when a proper coloring realizes it",2,map_incoming_trace_family_member),
 CHALLENGE("map-incoming-trace-family-forward","Rotating the incoming trace family once gives the forward trace family",2,map_incoming_trace_family_forward),
 CHALLENGE("boundary-colors-rotate","Taking boundary colors commutes with left rotation",2,boundary_colors_rotate),
 CHALLENGE("boundary-colors-normalized","Boundary colors are unchanged by normalizing the ring list",2,boundary_colors_normalized),
 CHALLENGE("map-trace-family-normalized","The forward trace family is unchanged by normalizing its ring",2,map_trace_family_normalized),
 CHALLENGE("map-incoming-trace-family-normalized","The incoming trace family is unchanged by normalizing its ring",2,map_incoming_trace_family_normalized),
 CHALLENGE("map-perimeter-normalization","Normalizing a ring preserves node-perimeter and quasicubic predicates",2,map_perimeter_normalization),
 CHALLENGE("map-trace-family-rotate","Rotating the perimeter rotates the forward trace family",2,map_trace_family_rotate),
 CHALLENGE("map-incoming-trace-family-rotate","Rotating the perimeter rotates the incoming trace family",2,map_incoming_trace_family_rotate),
 CHALLENGE("trace-space-shape","Trace-space membership gives its exact length, nonzero support and normalization",2,trace_space_shape),
 CHALLENGE("trace-space-xor-zero","Every member of the trace space has zero XOR",2,trace_space_xor_zero),
 CHALLENGE("trace-active-views","Active trace indices agree with the count and mask-action selections",2,trace_active_views),
 CHALLENGE("list-active-count-rank","The active rank of a full normalized list is its active count",2,list_active_count_rank),
 CHALLENGE("list-active-rank-cons","Prepending shifts active ranks exactly when the head is active",2,list_active_rank_cons),
 CHALLENGE("list-active-rank-snoc-prefix","Appending preserves active ranks within the original list",2,list_active_rank_snoc_prefix),
 CHALLENGE("list-active-rank-bound","The active rank of an active index lies within the active count",2,list_active_rank_bound),
 CHALLENGE("list-active-count-cons","Prepending adds one active position exactly when the head is active",2,list_active_count_cons),
 CHALLENGE("list-active-count-snoc","Appending adds one active position exactly when the last entry is active",2,list_active_count_snoc),
 CHALLENGE("trace-active-list","Trace and normalized-list active indices agree on valid traces and directions",2,trace_active_list),
 CHALLENGE("trace-flip-shape","A Kempe flip is a list of the original length",2,trace_flip_shape),
 CHALLENGE("trace-flip-value","A Kempe flip reads the selection at the active rank of each index",2,trace_flip_value),
 CHALLENGE("list-port-flip-shape","Flipping ports in a normalized list gives a list of the same length",2,list_port_flip_shape),
 CHALLENGE("list-port-flip-value","The port flip of a list is determined by its letter and active rank",2,list_port_flip_value),
 CHALLENGE("list-port-flip-mask-agreement","Agreement on the active ranks gives identical list port flips",2,list_port_flip_mask_agreement),
 CHALLENGE("list-port-flip-cons","The port flip of a cons list separates its head and uniformly shifted tail mask",2,list_port_flip_cons),
 CHALLENGE("list-tail-mask-value","The mask on a one-port suffix reads the following rank",2,list_tail_mask_value),
 CHALLENGE("trace-port-flip","On a valid trace the normalized-list port flip is the semantic Kempe flip",2,trace_port_flip),
 CHALLENGE("list-active-rotate-count","Left rotation preserves the number of active list positions",2,list_active_rotate_count),
 CHALLENGE("list-active-rotate-index","Rotated active positions keep their rank or advance cyclically to their old rank",2,list_active_rotate_index),
 CHALLENGE("trace-flip-rotate","Rotating a Kempe flip transports its mask by the active rank map",2,trace_flip_rotate),
 CHALLENGE("trace-matching-rotate","One rotated matching transports every compatible mask and its flip",2,trace_matching_rotate),
 CHALLENGE("trace-switch-rotate","A rotated trace family inherits the switch witness of a trace",2,trace_switch_rotate),
 CHALLENGE("trace-matching-duplicate","Duplicating a trace difference extends one matching uniformly over all compatible masks",2,trace_matching_duplicate),
 CHALLENGE("trace-matching-merge","Merging two distinct differences transports one matching and preserves every compatible flip",2,trace_matching_merge),
 CHALLENGE("map-incoming-trace-family-rotate-point","One rotation carries an incoming trace and its switch property to the rotated perimeter",2,map_incoming_trace_family_rotate_point),
 CHALLENGE("map-incoming-trace-family-rotate-by","Iterated rotation carries incoming traces and switch witnesses along a cyclic perimeter",2,map_incoming_trace_family_rotate_by),
 CHALLENGE("map-incoming-trace-family-unrotate-point","A switch witness after one left rotation gives a witness at the original incoming cut",2,map_incoming_trace_family_unrotate_point),
 CHALLENGE("map-incoming-trace-family-reroot-switch","Incoming switch witnesses are equivalent before and after any cyclic rerooting",2,map_incoming_trace_family_reroot_switch),
 CHALLENGE("color-word-space","A color word belongs to the space at its length",1,word_space),
 CHALLENGE("color-trace-space","A color word with nonzero cyclic differences gives a valid trace",1,trace_space_intro),
 CHALLENGE("diagram-scan-cyclic-witness","A supported scan starting at zero reconstructs a cyclic color word with nonzero trace",2,scan_cyclic_witness),
 CHALLENGE("diagram-boundary-words","Decoded ring and boundary colors are lists of the group count",2,boundary_words),
 CHALLENGE("boundary-agreement-empty","The empty group list agrees with all observations",1,boundary_agreement_empty),
 CHALLENGE("boundary-agreement-cons","Boundary agreement on a cons is head agreement and tail agreement",2,boundary_agreement_cons),
 CHALLENGE("boundary-color-transport","Agreed rounded observations have the semantic boundary badness of their colors",2,boundary_color_transport),
 CHALLENGE("diagram-support-cross","The supported coloring is proper across every boundary-neighbor edge",2,support_cross),
 CHALLENGE("diagram-support-interior","The supported coloring is proper on all decoded interior edges",2,support_interior),
 CHALLENGE("diagram-support-function","Supported vertex colors form a four-valued function on the exact vertex set",2,support_function),
 CHALLENGE("diagram-support-vertex","A support decides both bit observations at each decoded vertex",2,support_vertex),
 CHALLENGE("diagram-vertices-finite","Every decoded graph has finitely many vertices",1,vertices_finite),
 CHALLENGE("diagram-support-exists","A nonzero mask has a support deciding every graph input bit",2,support_exists),
 CHALLENGE("diagram-support-boundary","Support decoding preserves rounded boundary colors",2,support_boundary),
 CHALLENGE("diagram-support-disjoint","Vanishing same-color masks force distinct supported colors across separate input data",2,support_disjoint),
 CHALLENGE("diagram-support-edge","A supported raw edge check gives distinct decoded colors",2,support_edge),
 CHALLENGE("diagram-support-codecs","A deciding support interprets all four raw color masks",2,support_codecs),
 CHALLENGE("diagram-decoded-codecs","Rounded color masks equal the decoded ordinal color predicates",2,decoded_codecs),
 CHALLENGE("diagram-rounded-codecs","Rounded input bits give exact raw color equality tests",2,rounded_codecs),
 CHALLENGE("diagram-extension-witness","A proper coloring with the requested valid trace supplies an extension",2,extension_witness),
 CHALLENGE("diagram-extension-at-good","A direct extension is good at its exact trace",2,seed_good_at),
 CHALLENGE("diagram-extension-good","Direct extension implies finite Kempe goodness",2,seed_good),
 CHALLENGE("matching-involution","A noncrossing matching is an involution on its ports",2,matching_involution),
 CHALLENGE("kempe-cover-hit","A matching cover selects a flip remaining in a Kempe-closed family",2,cover_hit),
 CHALLENGE("kempe-palette-hit","Palette changes stay in a Kempe-closed family",2,palette_hit),
 CHALLENGE("diagram-palette-good","Goodness of a renamed trace implies goodness of its source",2,palette_good),
 CHALLENGE("diagram-cover-good","Good covered flips imply goodness of their source trace",2,cover_good),
 CHALLENGE("diagram-code-cover-good","Covered flips with guarded semantic goodness imply guarded goodness of the source",2,code_cover_good),
 CHALLENGE("diagram-code-palette-good","Guarded semantic goodness travels backwards through a color permutation",2,code_palette_good),
 CHALLENGE("matching-selection-closure","Closure under a matching implies invariance of a selected set",2,matching_closure),
 CHALLENGE("matching-chord-selection","The open interior of a matching chord is a permitted selection",2,matching_chord),
 CHALLENGE("matching-selection-complement","A mask and its carrier complement select the same matchings",2,matching_complement),
 CHALLENGE("function-conjugate-value","Conjugation evaluates at relabeled points",2,conjugate_value),
 CHALLENGE("function-conjugate-domain","Conjugation has exactly the relabeling image as domain",2,conjugate_domain),
 CHALLENGE("function-conjugate-function","Conjugation always constructs a function",2,conjugate_function),
 CHALLENGE("map-relabel-valid","Relabeling by a carrier bijection gives a valid map with conjugated fields",1,relabel_map_valid),
 CHALLENGE("map-relabel-values","The three map permutations commute with a carrier relabeling",2,relabel_map_values),
 CHALLENGE("map-relabel-empty","Relabeling the empty map by the empty graph gives the valid empty map",0,relabel_map_empty),
 CHALLENGE("map-relabel-identity","Relabeling by the identity graph preserves map validity and permutation values",2,relabel_map_identity),
 CHALLENGE("orbit-relabel","A permutation orbit transports through a carrier bijection",2,relabel_orbit),
 CHALLENGE("map-relabel-component","A map component transports through a carrier bijection",2,relabel_component),
 CHALLENGE("orbit-family-relabel","Orbit families and their cardinalities transport through relabeling",1,relabel_orbit_family),
 CHALLENGE("map-relabel-component-family","Component families and their cardinalities transport through relabeling",1,relabel_component_family),
 CHALLENGE("map-coloring-clamped-value","The finite clamped coloring graph preserves every carrier value",2,clamp_map_value),
 CHALLENGE("map-coloring-clamped-finite","Every coloring object has a finite clamped coloring graph on the carrier",2,clamp_map_finite),
 CHALLENGE("map-coloring-node","Proper coloring is equivalently invariant under edge after node",2,map_coloring_node),
 CHALLENGE("map-coloring-node-nonfixed","Every dart in a properly colored map has a distinct node successor",2,map_coloring_node_nonfixed),
 CHALLENGE("map-paired-coloring-restrict","The same coloring object properly colors the paired Walkup on survivors",2,map_paired_coloring_restrict),
 CHALLENGE("map-paired-coloring-lift-fixed","Lift a coloring across a fixed-face reduction with a prescribed nonzero difference",2,map_paired_coloring_lift_fixed),
 CHALLENGE("map-paired-coloring-lift-external","Lift a coloring across an external-face reduction when its first incoming differences are distinct",2,map_paired_coloring_lift_external),
 CHALLENGE("map-paired-trace-fixed","A fixed-face lift inserts its prescribed difference twice in the incoming trace",2,map_paired_trace_fixed),
 CHALLENGE("map-paired-trace-external","An external-face lift merges the first two incoming differences by XOR",2,map_paired_trace_external),
 CHALLENGE("map-paired-trace-external-prefix","The reduced external-face perimeter exposes its first two incoming differences",2,map_paired_trace_external_prefix),
 CHALLENGE("map-perimeter-trace-shapes","A selected paired reduction realizes both incoming traces and their exact duplicate or merge shapes",2,map_perimeter_trace_shapes),
 CHALLENGE("map-perimeter-fixed-switch","Every smaller switch at a fixed-face reduction lifts to the original incoming trace",2,map_perimeter_fixed_switch),
 CHALLENGE("map-perimeter-external-switch","Every smaller switch at an external-face reduction lifts to the original incoming trace",2,map_perimeter_external_switch),
 CHALLENGE("map-perimeter-switch-step","A switch on the selected smaller perimeter lifts through its reduction and original root",2,map_perimeter_switch_step),
 CHALLENGE("map-incoming-trace-family-switch-typed","Every realized incoming trace of a typed planar plain quasicubic perimeter has a switch witness",2,map_incoming_trace_family_switch_typed),
 CHALLENGE("map-incoming-trace-family-switch","Every realized incoming trace of a planar plain quasicubic perimeter has a switch witness",2,map_incoming_trace_family_switch),
 CHALLENGE("map-perimeter-kempe-closed","The forward trace family of a planar plain quasicubic perimeter is Kempe-closed",2,map_perimeter_kempe_closed),
 CHALLENGE("map-perimeter-good-trace-hit","Semantic diagram goodness yields an actual extension at a trace of the indicated planar perimeter",2,map_perimeter_good_trace_hit),
 CHALLENGE("map-disk-seed","A boundary dart's inverse-node image seeds the node region of its disk",2,map_disk_seed),
 CHALLENGE("map-disk-step","A disk link to an ambient dart extends reachability in the node region",2,map_disk_step),
 CHALLENGE("map-disk-node-closed","The node region contains the whole ring and is closed under node in each direction",1,map_disk_node_closed),
 CHALLENGE("map-disk-node-least","The seed darts and disk links generate the least disk node region",2,map_disk_node_least),
 CHALLENGE("map-disk-node-nesting","An interior rim and exclusion at omitted outer rim darts give nested disk node regions",1,map_disk_node_nesting),
 CHALLENGE("map-disk-node-kernel-side","One side of a proper kernel rlink ring has its entire disk within the kernel",1,map_disk_node_kernel_side),
 CHALLENGE("map-disk-node-rim-invariance","The node region depends only on the set of rim darts",1,map_disk_node_rim_invariance),
 CHALLENGE("map-disk-rim-invariance","The node disk, edge interior, face band and strict interior depend only on the set of rim darts",1,map_disk_rim_invariance),
 CHALLENGE("map-disk-rlink-side","Rlinks away from a cut rim and heading to a face disjoint from it preserve the disk side",2,map_disk_rlink_side),
 CHALLENGE("map-disk-rlink-arc-outside","A cut-disjoint rlink arc with off-band destinations and an exterior point stays outside",2,map_disk_rlink_arc_outside),
 CHALLENGE("map-disk-rlink-arc-inside","A cut-disjoint rlink arc with off-band destinations and an interior point stays inside",2,map_disk_rlink_arc_inside),
 CHALLENGE("map-disk-contour-values","The contour step stays on the carrier, taking inverse node on the ring and face elsewhere",1,map_disk_contour_values),
 CHALLENGE("map-rlink-ring-face-indices","Face equality on a simple rlink ring is equality of the in-range indices",2,map_rlink_ring_face_indices),
 CHALLENGE("map-rlink-ring-face-unique","A face meets a simple rlink ring at most once",2,map_rlink_ring_face_unique),
 CHALLENGE("map-simple-node-ring-face-indices","Equal face classes on a simple node ring have the same index",2,map_simple_node_ring_face_indices),
 CHALLENGE("map-simple-node-ring-face-unique","A face meets a simple node ring at most once",2,map_simple_node_ring_face_unique),
 CHALLENGE("map-simple-node-ring-orbit","An occupied simple node ring lists the node orbit of any of its darts",2,map_simple_node_ring_orbit),
 CHALLENGE("map-rlink-ring-two-positions","A nonempty simple rlink ring in a bridgeless map has at least two positions",1,map_rlink_ring_two_positions),
 CHALLENGE("map-rlink-ring-successor","A simple rlink ring lists its darts once and its indexed successor permutes them",1,map_rlink_ring_successor),
 CHALLENGE("ring-list-cyclic-successor","Cyclic successor is a permutation of an injective word's range with its indexed successor values",1,ring_list_cyclic_successor),
 CHALLENGE("map-perimeter-complement-valid","The complement of an embedded disk has the inherited edge and the reversed perimeter node step",2,map_perimeter_complement_valid),
 CHALLENGE("map-perimeter-complement-carrier","The remainder carrier is the union of the ambient exterior and the image seam",2,map_perimeter_complement_carrier),
 CHALLENGE("map-perimeter-complement-component","A nonempty image seam of a connected map lies in the unique remainder component",2,map_perimeter_complement_component),
 CHALLENGE("map-perimeter-complement-rim","The reversed embedded seam is a node perimeter of the actual complement",2,map_perimeter_complement_rim),
 CHALLENGE("map-rlink-ring-successor-orbit","The cyclic successor orbit of any boundary dart is the whole simple rlink ring",2,map_rlink_ring_successor_orbit),
 CHALLENGE("map-disk-contour-segment","A ring step has a simple face path from inverse node that meets the ring only at its end",2,map_disk_contour_segment),
 CHALLENGE("map-disk-face-advance","A face step from the disk node region away from the boundary stays in that region",2,map_disk_face_advance),
 CHALLENGE("map-disk-face-segment-contained","A simple face segment entering the next ring dart lies in the disk node region",2,map_disk_face_segment_contained),
 CHALLENGE("map-disk-face-disjoint-contained","A face avoiding the ring and meeting the disk node region lies wholly in the disk edge interior",2,map_disk_face_disjoint_contained),
 CHALLENGE("map-disk-contour-ring-forward","A set closed under contour steps reaches the cyclic successor of each ring dart it contains",2,map_disk_contour_ring_forward),
 CHALLENGE("map-disk-contour-seed-forward","A set closed under contour steps reaches the cyclic successor from a contour seed it contains",2,map_disk_contour_seed_forward),
 CHALLENGE("map-disk-contour-ring-cover","The contour orbit from a boundary seed contains the whole simple rlink ring",2,map_disk_contour_ring_cover),
 CHALLENGE("map-disk-contour-cycle","The contour is a simple clink path from inverse node to its closing ring dart",2,map_disk_contour_cycle),
 CHALLENGE("map-disk-contour-face-interval","The contour meets a ring face only within the segment entering that face",2,map_disk_contour_face_interval),
 CHALLENGE("map-contour-exterior-seed","A dart outside the contour whose node image lies on it starts an exterior path",2,map_contour_exterior_seed),
 CHALLENGE("map-contour-exterior-step","An exterior path can extend by a clink step staying outside the contour",2,map_contour_exterior_step),
 CHALLENGE("map-disk-contour-node-exit","A disk dart outside the contour has a simple exterior path from a node neighbor of the contour",2,map_disk_contour_node_exit),
 CHALLENGE("map-contour-exterior-face-return","A face path that stays exterior until its endpoint has an exterior last predecessor",2,map_contour_exterior_face_return),
 CHALLENGE("map-disk-edge-ring-contact","An edge into a ring face stays in the edge interior or supplies an exterior return to the contour",2,map_disk_edge_ring_contact),
 CHALLENGE("map-disk-edge-contact","An edge from the interior stays there or supplies an exterior return to a boundary contour",2,map_disk_edge_contact),
 CHALLENGE("map-disk-contour-return-impossible","A planar map excludes an exterior path returning to the contour seed",2,map_disk_contour_return_impossible),
 CHALLENGE("map-disk-edge-closed","The edge interior of a simple rlink ring in a planar map is closed under edges",1,map_disk_edge_closed),
 CHALLENGE("map-snip-carrier-partitions","The disk and remainder carriers are disjoint unions of their interior blocks and the ring",1,map_snip_carrier_partitions),
 CHALLENGE("map-snip-disk-valid","The cut disk is a valid map with the boundary edge cycle and unchanged node on its carrier",1,map_snip_disk_valid),
 CHALLENGE("map-snip-remainder-valid","The cut remainder is a valid map with the reversed boundary node cycle and unchanged edge",1,map_snip_remainder_valid),
 CHALLENGE("map-snip-disk-face-transport","Each disk face step stays in its ambient face and is unchanged off the ring",2,map_snip_disk_face_transport),
 CHALLENGE("map-snip-disk-face-orbit","Every cut disk face orbit lies in its ambient face orbit",2,map_snip_disk_face_orbit),
 CHALLENGE("map-snip-disk-face-ring-hit","A disk face reaches the unique ring dart of its ambient face",2,map_snip_disk_face_ring_hit),
 CHALLENGE("map-snip-disk-face-exact","A disk face orbit is exactly its ambient face intersected with the disk",2,map_snip_disk_face_exact),
 CHALLENGE("map-rlink-ring-face-count","A simple rlink ring meets exactly one ambient face per boundary index",1,map_rlink_ring_face_count),
 CHALLENGE("map-snip-face-count","The two cut face counts sum to the ambient face count plus one for each ring dart",1,map_snip_face_count),
 CHALLENGE("map-snip-edge-node-count","Each cut edge and node count sums to the ambient count plus one seam orbit",1,map_snip_edge_node_count),
 CHALLENGE("map-snip-boundary-orbits","The disk edge orbit and remainder node orbit of a seam dart are exactly the seam",2,map_snip_boundary_orbits),
 CHALLENGE("map-snip-disk-component","A cut disk with nonempty seam has one component",1,map_snip_disk_component),
 CHALLENGE("map-snip-remainder-component","The remainder of a connected map with nonempty seam has one component",1,map_snip_remainder_component),
 CHALLENGE("map-snip-planarity","Both sides of a nonempty simple cut of a connected planar map are planar",1,map_snip_planarity),
 CHALLENGE("map-rlink-ring-reverse","Reversing the edge images of a simple rlink ring gives the opposite simple ring",1,map_rlink_ring_reverse),
 CHALLENGE("map-rlink-ring-reverse-proper","The edge-image reversal of a proper simple rlink ring is proper",1,map_rlink_ring_reverse_proper),
 CHALLENGE("map-rlink-ring-root-at-last","Rooting a simple rlink ring at its last dart preserves its rim and disk",1,map_rlink_ring_root_at_last),
 CHALLENGE("map-rlink-ring-next-face","A ring edge image lies on the face of the next ring dart",2,map_rlink_ring_next_face),
 CHALLENGE("map-rlink-ring-edge-pair","A simple rlink ring containing an edge pair consists of precisely those two darts",2,map_rlink_ring_edge_pair),
 CHALLENGE("map-rlink-ring-proper-unpaired","A nonempty simple rlink ring with a missing edge mate is proper",2,map_rlink_ring_proper_unpaired),
 CHALLENGE("map-rlink-ring-proper-rim-length","A ring with the same rim and normalized length as a proper ring is proper",1,map_rlink_ring_proper_rim_length),
 CHALLENGE("map-snip-reverse-cut","The reversed proper ring has the complementary disk node region",1,map_snip_reverse_cut),
 CHALLENGE("map-rlink-ring-reverse-band","Reversing a simple rlink ring preserves its ambient face band",1,map_rlink_ring_reverse_band),
 CHALLENGE("map-snip-reverse-strict-faces","Reversing a proper simple ring exchanges its two strict face regions",1,map_snip_reverse_strict_faces),
 CHALLENGE("map-snip-reverse-nontrivial","Reversal preserves both strict face-count thresholds for a proper simple ring",2,map_snip_reverse_nontrivial),
 CHALLENGE("map-snip-nontrivial-proper","A nontrivial simple ring in a connected planar eligible map is proper",2,map_snip_nontrivial_proper),
 CHALLENGE("map-snip-remainder-strict-face-count","The remainder faces count the seam faces and the strict exterior faces",1,map_snip_remainder_strict_face_count),
 CHALLENGE("map-plain-edge-count","A plain map has exactly twice as many darts as edge orbits",1,map_plain_edge_count),
 CHALLENGE("map-perimeter-node-count","A nonempty quasicubic perimeter adds one node orbit and its length in darts",1,map_perimeter_node_count),
 CHALLENGE("map-quasicubic-euler","A connected planar quasicubic perimeter has the degree form of Euler's equation",1,map_quasicubic_euler),
 CHALLENGE("map-snip-remainder-dart-count","The remainder has a dart count determined by the seam and strict exterior face counts",1,map_snip_remainder_dart_count),
 CHALLENGE("map-snip-remainder-lower-bound","A strict exterior threshold bounds the remainder dart count from below",2,map_snip_remainder_lower_bound),
 CHALLENGE("map-snip-reverse-boundary","The opposite remainder perimeter lists the original boundary edge images in their original order",1,map_snip_reverse_boundary),
 CHALLENGE("map-snip-reverse-carrier","The opposite remainder is the disjoint union of the disk and the reversed seam",1,map_snip_reverse_carrier),
 CHALLENGE("map-snip-reverse-representative","Each dart of the opposite remainder has a canonical disk dart in its ambient face",2,map_snip_reverse_representative),
 CHALLENGE("map-snip-reverse-pull-edge","The opposite remainder edge from a disk dart represents the disk edge",2,map_snip_reverse_pull_edge),
 CHALLENGE("map-snip-reverse-face-pull","Representatives preserve and reflect opposite remainder face membership",2,map_snip_reverse_face_pull),
 CHALLENGE("map-snip-reverse-extend-coloring","Disk colors extend to a proper coloring of the opposite remainder",2,map_snip_reverse_extend_color),
 CHALLENGE("map-snip-reverse-restrict-coloring","Colors of the opposite remainder restrict to a proper disk coloring",2,map_snip_reverse_restrict_color),
 CHALLENGE("map-snip-reverse-cotrace","Disk traces agree exactly with the right-rotated opposite remainder traces",2,map_snip_reverse_cotrace),
 CHALLENGE("map-snip-reverse-trace-family","Disk trace families agree with the right-rotated opposite perimeter families",1,map_snip_reverse_trace_family),
 CHALLENGE("map-snip-opposite-trace-glue","Reverse-compatible traces on opposite cut disks give an ambient coloring",2,map_snip_opposite_trace_glue),
 CHALLENGE("map-snip-birkhoff-two","A minimal planar counterexample has no nontrivial simple two-ring",1,map_snip_birkhoff_two),
 CHALLENGE("map-snip-birkhoff-three","A minimal planar counterexample has no nontrivial simple three-ring",1,map_snip_birkhoff_three),
 CHALLENGE("map-snip-birkhoff-four-chordless","A nontrivial four-ring in a minimal map cannot have both cut disks chordless",1,map_snip_birkhoff_four_chordless),
 CHALLENGE("map-snip-birkhoff-five-chordless","A five-ring with two strict faces on each side in a minimal map cannot have both cut disks chordless",1,map_snip_birkhoff_five_chordless),
 CHALLENGE("map-snip-birkhoff-four","A minimal planar counterexample has no nontrivial simple four-ring",1,map_snip_birkhoff_four),
 CHALLENGE("map-snip-birkhoff-five","A minimal planar counterexample has no simple five-ring with at least two strict faces on each side",1,map_snip_birkhoff_five),
 CHALLENGE("map-snip-short-ring-small-side","A proper ring of at most five darts has an empty side or a five-ring side with at most one strict face",1,map_snip_short_ring_small_side),
 CHALLENGE("map-disk-strict-face-small-count","A strict interior with zero face classes is empty and one with at most one face class is empty or exactly a face orbit",1,map_disk_strict_face_small_count),
 CHALLENGE("map-snip-pentagon-spoke-cycle","A proper pentagon enclosing one face has that face's spoke rim and cyclic face-face-edge step",2,map_snip_pentagon_spoke_cycle),
 CHALLENGE("map-snip-pentagon-center-band","A nontrivial pentagon with a small strict side has the band of an actual center's spoke ring",1,map_snip_pentagon_center_band),
 CHALLENGE("map-snip-edge-region","A disk node-region dart is on the rim or has its edge mate in the edge interior",2,map_snip_edge_region),
 CHALLENGE("map-snip-chord-region-partition","The two cut disks separated by an internal chord partition the parent node region",2,map_snip_chord_region_partition),
 CHALLENGE("map-snip-chord-cut","An internal chord through specified boundary arcs gives two proper simple rings whose disks partition the parent",2,map_snip_chord_cut),
 CHALLENGE("map-snip-chord-cut-strict","Each strict child interior is the intersection of its node disk and the strict parent interior",2,map_snip_chord_cut_strict),
 CHALLENGE("map-snip-chord-cut-bands","Each chord child has its face band contained in the parent face band",2,map_snip_chord_cut_bands),
 CHALLENGE("map-snip-chord-band-contained","Replacing a boundary dart by one in the same face gives a sub-band",2,map_snip_chord_band_contained),
 CHALLENGE("map-snip-chord-face-transfer","A partition with contained face bands transfers a nontrivial ring to at least one child at threshold zero",2,map_snip_chord_face_transfer),
 CHALLENGE("map-snip-chord-witness","A chord on the cut disk comes from an ambient internal edge between nonconsecutive boundary faces",1,map_snip_chord_witness),
 CHALLENGE("map-rlink-ring-from-face-match","A matching edge-mate face gives an rlink between actual carrier darts",2,map_rlink_ring_from_face_match),
 CHALLENGE("map-rlink-path-retarget-start","An rlink path can start at a carrier dart with the same edge-mate face",2,map_rlink_path_retarget_start),
 CHALLENGE("map-rlink-retarget-end","An rlink can change its destination within the same face",2,map_rlink_retarget_end),
 CHALLENGE("map-rlink-list-path-snoc","A terminal rlink appends a dart to an ordinary rlink path",2,map_rlink_list_path_snoc),
 CHALLENGE("map-rlink-path-linear","Prepending the starting dart gives the ordinary list path presentation of rlinks",2,map_rlink_path_linear),
 CHALLENGE("map-rlink-path-empty-tail","A live dart is an rlink path with empty tail",2,map_rlink_path_empty_tail),
 CHALLENGE("map-rlink-path-prepend-link","An rlink into the head prepends that head to the tail",2,map_rlink_path_prepend_link),
 CHALLENGE("map-rlink-path-extend-terminal","A link from the actual terminal dart extends an rlink path",2,map_rlink_path_extend_terminal),
 CHALLENGE("map-rlink-single-face","Any restriction of a single map face is rlink connected",2,map_rlink_single_face),
 CHALLENGE("map-rlink-face-attachment","A face joined by a supported edge preserves restricted rlink connectivity",2,map_rlink_face_attachment),
 CHALLENGE("map-rlink-path-simplify","An rlink path has a face-simple tail with the same end and range contained in the original tail",2,map_rlink_path_simplify),
 CHALLENGE("map-rlink-path-close","A face-simple path returning to the start face closes to a simple rlink ring",2,map_rlink_path_close),
 CHALLENGE("map-rlink-ring-list-cycle","A simple rlink ring gives the ordinary list cycle and an injective face-class list",2,map_rlink_ring_list_cycle),
 CHALLENGE("map-rlink-ring-from-list-cycle","A carrier list that cycles through distinct faces is a simple rlink ring",2,map_rlink_ring_from_list_cycle),
 CHALLENGE("map-rlink-cycle-from-tail","A path through a face-simple tail closes to a ring when its start face is fresh",2,map_rlink_cycle_from_tail),
 CHALLENGE("map-edge-face-distinct","The two darts of an edge in a bridgeless finite map have distinct faces",2,map_edge_face_distinct),
 CHALLENGE("map-minimal-node-third-face","At a cubic minimal-map node the next dart has a face distinct from both edge faces",2,map_minimal_node_third_face),
 CHALLENGE("map-double-dart","On a single face of a minimal planar counterexample the edge-neighbor face identifies the dart",2,map_double_dart),
 CHALLENGE("map-spoke-inverse","The face after the edge is the inverse node rotation on the dart carrier",2,map_spoke_inverse),
 CHALLENGE("map-minimal-spoke-node","On a cubic node, the spoke step equals the square of the node step and vice versa",2,map_minimal_spoke_node),
 CHALLENGE("map-spoke-ring-shape","The spoke word enumerates the inverse node image of the anchor face",2,map_spoke_ring_shape),
 CHALLENGE("map-spoke-ring-range","A dart belongs to the spoke rim exactly when its node successor belongs to the center face",2,map_spoke_ring_range),
 CHALLENGE("map-spoke-ring-next","The cyclic successor in the spoke word is the face after the inverse node step",2,map_spoke_ring_next),
 CHALLENGE("map-spoke-ring-simple","The spoke word of a face in a minimal counterexample is a simple rlink ring",2,map_spoke_ring_simple),
 CHALLENGE("map-spoke-ring-band","The spoke band is the union of faces adjacent to the center face",2,map_spoke_ring_band),
 CHALLENGE("map-spoke-disk-interior","The strict face interior bounded by the spoke ring is exactly the center face",2,map_spoke_disk_interior),
 CHALLENGE("map-spoke-ring-chordless","Adjacent faces of the spoke ring are cyclic neighbors in the ambient map",2,map_spoke_ring_chordless),
 CHALLENGE("map-spoke-face-arity","Every face of a minimal counterexample has at least five darts",2,map_spoke_face_arity),
 CHALLENGE("map-spoke-adjacent-common-count","Adjacent faces in a minimal counterexample have exactly two common neighbor face classes",2,map_spoke_adjacent_common_count),
 CHALLENGE("map-spoke-adjacent-edge-rim","An edge between two neighbors of the center face has one dart on the spoke rim",2,map_spoke_adjacent_edge_rim),
 CHALLENGE("map-minimal-node-third-adjacent","The third face at a cubic node is adjacent to both faces of the departing edge",2,map_minimal_node_third_adjacent),
 CHALLENGE("map-minimal-four-cycle-chord","A four-cycle of distinct faces in a minimal counterexample has an ambient chord",2,map_minimal_four_cycle_chord),
 CHALLENGE("map-spoke-ring-no-face-triangle","Three spoke faces in a minimal counterexample cannot be pairwise adjacent",2,map_spoke_ring_no_face_triangle),
 CHALLENGE("map-spoke-common-count-max","Distinct faces in a minimal counterexample have at most two common neighbor face classes",2,map_spoke_common_count_max),
 CHALLENGE("map-snip-strict-points-nontrivial","One strict dart on each side makes a ring nontrivial at threshold zero",2,map_snip_strict_points_nontrivial),
 CHALLENGE("map-snip-nontrivial-sides","A nontrivial ring has nonempty strict dart sets on both sides",2,map_snip_nontrivial_sides),
 CHALLENGE("map-independent-face-classes-colorable","Four independent sets covering the face classes give a proper four-coloring",2,map_independent_face_classes_colorable),
 CHALLENGE("map-snip-remainder-node-orbit","A remainder node orbit away from its perimeter is the original node orbit",2,map_snip_remainder_node_orbit),
 CHALLENGE("map-snip-remainder-quasicubic","The remainder of a minimal counterexample is cubic outside its perimeter",1,map_snip_remainder_quasicubic),
 CHALLENGE("map-sew-carrier-partitions","The sewn carrier has the exact disjoint edge and node blocks",2,map_sew_carrier_partitions),
 CHALLENGE("map-sew-patch-valid","Sewing the two cycles constructs an M4 patch with the original side maps",2,map_sew_patch_valid),
 CHALLENGE("map-sew-field-laws","Sewing gives a valid map with its exact carrier and the four patch field laws",2,map_sew_field_laws),
 CHALLENGE("map-sew-injections","The tagged sew injections are injective, with exact boundary and interior values",2,map_sew_injections),
 CHALLENGE("map-sew-disk-boundary","A simple disk edge boundary is injective and closed under the disk edge",2,map_sew_disk_boundary),
 CHALLENGE("map-sew-remainder-boundary","A remainder node perimeter is injective and closed under the remainder node",2,map_sew_remainder_boundary),
 CHALLENGE("map-snip-disk-kempe-closed","The disk side of a proper simple ring in a minimal counterexample is Kempe-closed",1,map_snip_disk_kempe_closed),
 CHALLENGE("map-snip-remainder-kempe-closed","The remainder of a nonempty simple ring in a minimal counterexample is Kempe-closed",1,map_snip_remainder_kempe_closed),
 CHALLENGE("map-coloring-face-orbit","A proper coloring has one clamped color throughout each face orbit",2,map_coloring_face_orbit),
 CHALLENGE("map-contract-coloring-face-orbit","A contract coloring has one clamped color throughout each face orbit",2,map_contract_coloring_face_orbit),
 CHALLENGE("map-closed-edge-node","A carrier subset closed under edge and node is closed under all fields",2,map_closed_edge_node),
 CHALLENGE("map-connected-component","Each dart of a connected map reaches its entire carrier",2,map_connected_component),
 CHALLENGE("map-connected-from-singleton","A map whose component family consists of its carrier is connected",1,map_connected_from_singleton),
 CHALLENGE("map-snip-disk-edge-cycle","The original boundary order is a face-simple edge cycle in the cut disk",1,map_snip_disk_edge_cycle),
 CHALLENGE("map-snip-remainder-perimeter","The reversed boundary order is a node perimeter in the cut remainder",1,map_snip_remainder_perimeter),
 CHALLENGE("map-snip-patch-valid","The canonical cut of a simple ring is an instance of the patch relation",1,map_snip_patch_valid),
 CHALLENGE("map-snip-replacement-colorable","A smaller replacement sewn to a chordless cut disk of a minimal counterexample is colorable",2,map_snip_replacement_colorable),
 CHALLENGE("map-snip-replacement-trace-hit","A smaller replacement supplies compatible traces for the cut disk and the replacement",2,map_snip_replacement_trace_hit),
 CHALLENGE("map-snip-remainder-face-value","The remainder follows the ambient face or skips a boundary excursion",2,map_snip_remainder_face_value),
 CHALLENGE("map-snip-remainder-first-return","A skipped ambient face path meets the remainder only at its endpoint",2,map_snip_remainder_first_return),
 CHALLENGE("map-snip-remainder-face-orbit","A remainder face orbit is exactly its ambient face intersected with the remainder",2,map_snip_remainder_face_orbit),
 CHALLENGE("map-snip-remainder-plain","Cutting the remainder preserves plainness",1,map_snip_remainder_plain),
 CHALLENGE("map-snip-disk-precubic","Cutting the disk preserves precubicity",1,map_snip_disk_precubic),
 CHALLENGE("map-snip-disk-plain-off-seam","The cut disk inherits the plain edge law off the seam",1,map_snip_disk_plain_off_seam),
 CHALLENGE("map-xor-coloring-value","XOR translation reads a shifted clamped color at each carrier dart",2,map_xor_coloring_value),
 CHALLENGE("map-xor-coloring","A uniform XOR translation preserves a map coloring",2,map_xor_coloring_preserves),
 CHALLENGE("map-relabel-colorable","A carrier relabeling preserves and reflects colorability",1,relabel_map_colorable),
 CHALLENGE("map-relabel-euler","A relabeling preserves dart cardinality and Euler planarity",1,relabel_map_euler),
 CHALLENGE("orbit-relabel-cardinality","A relabeling preserves the size of each orbit",2,relabel_orbit_cardinality),
 CHALLENGE("map-relabel-plain","A carrier relabeling preserves plainness",1,relabel_map_plain),
 CHALLENGE("map-relabel-bridgeless","A carrier relabeling preserves bridgelessness",1,relabel_map_bridgeless),
 CHALLENGE("map-relabel-precubic","A carrier relabeling preserves precubicity",1,relabel_map_precubic),
 CHALLENGE("map-relabel-eligible","A carrier relabeling preserves eligibility",1,relabel_map_eligible),
 CHALLENGE("map-relabel-minimal","A carrier relabeling preserves minimal counterexamples",1,relabel_map_minimal),
 CHALLENGE("map-relabel-normal","Relabeling a normalized map preserves validity, eligibility, colorability and minimality",1,relabel_map_normal),
 CHALLENGE("map-inverse-values","The map product determines inverse node and face values",2,map_inverse_values),
 CHALLENGE("map-mirror-node-value","The raw reflected node acts as edge after face",2,mirror_node_value),
 CHALLENGE("map-mirror-valid","Native reflection gives a valid plain map with its four prescribed fields",1,mirror_valid),
 CHALLENGE("map-mirror-involution","Double native reflection restores the constructed record of the original map fields",1,mirror_involution),
 CHALLENGE("map-mirror-coloring","The same clamped coloring object colors a map and its mirror",2,mirror_coloring),
 CHALLENGE("map-mirror-colorable","Native reflection preserves and reflects colorability",1,mirror_colorable),
 CHALLENGE("map-mirror-closed","The mirror has the same closed subsets of its carrier",2,mirror_closed),
 CHALLENGE("map-mirror-component","Native reflection preserves the component at each dart",2,mirror_component),
 CHALLENGE("map-mirror-components","Native reflection preserves the family of components",1,mirror_components),
 CHALLENGE("map-mirror-planar","Native reflection preserves Euler planarity",1,mirror_planar),
 CHALLENGE("map-mirror-connected","Native reflection preserves connectedness",1,mirror_connected),
 CHALLENGE("map-mirror-node-cardinality","Reflected node size at the edge image equals the original size",2,mirror_node_cardinality),
 CHALLENGE("map-node-face-edge","The node after the face is the edge on every dart of a valid plain map",2,map_node_face_edge),
 CHALLENGE("map-node-face-inverse-edge","The node after the face is the inverse edge on every dart",2,map_node_face_inverse_edge),
 CHALLENGE("map-mirror-face-back","Reflected face steps are inverse to original face steps on darts",2,mirror_face_back),
 CHALLENGE("map-mirror-bridgeless","Native reflection preserves bridgelessness",1,mirror_bridgeless),
 CHALLENGE("map-mirror-precubic","Native reflection preserves precubicity",1,mirror_precubic),
 CHALLENGE("map-mirror-eligible","Native reflection preserves eligibility",1,mirror_eligible),
 CHALLENGE("map-mirror-minimal","Native reflection preserves minimal counterexamples",1,mirror_minimal),
 CHALLENGE("ring-reverse-index-involution","Reversing a bounded natural index twice restores it",2,ring_reverse_involution),
 CHALLENGE("ring-reverse-cyclic-index","Reversal turns cyclic successor into cyclic predecessor",2,ring_reverse_cyclic),
 CHALLENGE("ring-reverse-adjacent-index","Reversal exchanges two adjacent positions in a bounded list",2,ring_reverse_adjacent),
 CHALLENGE("map-rlink-mirror-path","Reversing the edge images of a live rlink path gives an rlink path",1,map_rlink_mirror_path),
 CHALLENGE("ring-mirror-snoc","Mirroring a snoc moves its appended edge mate to the head",2,ring_mirror_snoc),
 CHALLENGE("ring-mirror-shape","The mirrored ring is a list of the original length",2,mirror_ring_shape),
 CHALLENGE("ring-mirror-at","A mirrored ring entry applies the edge at the reversed index",2,mirror_ring_at),
 CHALLENGE("ring-mirror-range","The mirror ring range is the edge image of the original ring range",2,mirror_ring_range),
 CHALLENGE("ring-mirror-last","The last mirror dart is the edge mate of the original first dart",2,mirror_ring_last),
 CHALLENGE("ring-mirror-steps","A mirrored node step and the source face step meet the reversed predecessor",2,mirror_ring_steps),
 CHALLENGE("ring-mirror-node-cycle","Reflection preserves the carrier bound and cyclic node steps",2,mirror_node_ring),
 CHALLENGE("ring-mirror-perimeter","Reflection preserves unique node perimeters",2,mirror_perimeter),
 CHALLENGE("map-face-orbit-step","Applying the face permutation leaves a dart in its original face orbit",2,map_face_step),
 CHALLENGE("map-mirror-face-orbit","Reflection preserves the face orbit at every dart",2,mirror_face_orbit),
 CHALLENGE("ring-mirror-face-orbit","A mirrored boundary face equals the face at the reversed predecessor",2,mirror_ring_face_orbit),
 CHALLENGE("ring-mirror-simple","Reflection preserves the face-simple ring predicate",2,mirror_ring_simple),
 CHALLENGE("ring-mirror-arities","Reflection preserves the face arities along the ring",2,mirror_ring_arities),
 CHALLENGE("ring-mirror-quasicubic","Reflection preserves cubicity outside the reflected ring",2,mirror_quasicubic),
 CHALLENGE("ring-mirror-kernel","Reflection preserves the boundary face band and its complement kernel",2,mirror_ring_kernel),
 CHALLENGE("ring-cyclic-inverse","The reverse-conjugated cyclic successor is its bounded inverse",2,ring_cyclic_inverse),
 CHALLENGE("ring-rotate-shape","A cyclic rotation is a list of the original length",1,ring_rotate_shape),
 CHALLENGE("ring-rotate-at","A rotated entry reads the original cyclic successor",2,ring_rotate_at),
 CHALLENGE("ring-rotate-range","Rotation preserves the normalized list range",1,ring_rotate_range),
 CHALLENGE("ring-rotate-cons","Rotating a cons list moves its head after the normalized tail",2,ring_rotate_cons),
 CHALLENGE("ring-rotate-concat","Rotating through the length of the prefix exchanges the two concatenated blocks",2,ring_rotate_concat),
 CHALLENGE("ring-rotate-period","Rotating a list through its full length returns the original list",1,ring_rotate_period),
 CHALLENGE("ring-rotate-back-shape","Right rotation is a list of the original length",1,ring_rotate_back_shape),
 CHALLENGE("ring-rotate-back-at","Right rotation enumerates a list at the bounded cyclic predecessor",2,ring_rotate_back_at),
 CHALLENGE("ring-rotate-back-inverses","The two cyclic rotations are inverse operations on lists",1,ring_rotate_back_inverses),
 CHALLENGE("natural-cyclic-indices","Cyclic successor and predecessor are inverse bounded indices on a finite ordinal",2,natural_cyclic_indices),
 CHALLENGE("cyclic-index-graph-value","The cyclic index graph reads the successor with wraparound",2,cyclic_index_graph_value),
 CHALLENGE("cyclic-index-graph-permutation","Cyclic successor permutes every finite ordinal",1,cyclic_index_graph_permutation),
 CHALLENGE("color-incoming-trace-space","The incoming trace of a proper closed color word belongs to the same trace space",1,color_incoming_trace_space),
 CHALLENGE("ring-rotate-by-head-value","Rotation by a bounded index brings that entry to the head",2,ring_rotate_by_head_value),
 CHALLENGE("ring-rotate-by-properties","Any number of rotations preserves length, range, perimeter and off-perimeter cubicity",2,ring_rotate_by_properties),
 CHALLENGE("ring-rotate-by-rlink","Any number of rotations preserves rlink simplicity, length and range",2,ring_rotate_by_rlink),
 CHALLENGE("map-rlink-ring-reroot-at","An oriented simple rlink ring can start at any one of its listed darts",2,map_rlink_ring_reroot_at),
 CHALLENGE("ring-reroot-at","Rotate a perimeter to start at the selected dart and its distinct node successor",2,ring_reroot_at),
 CHALLENGE("map-node-perimeter-orbit","The range of a nonempty node perimeter equals the node orbit of its head",2,map_node_perimeter_orbit),
 CHALLENGE("map-clink-extend","A simple clink path can retain its initial prefix and finish at a linked dart outside that prefix",2,map_clink_extend),
 CHALLENGE("map-clink-extension-singleton","A singleton path is an extension from its own point in the carrier",2,map_clink_extension_singleton),
 CHALLENGE("map-face-pair-seed-exists","An injective edge path containing a face pair has a last suffix containing a face pair",2,map_face_pair_seed_exists),
 CHALLENGE("map-face-pair-segment-exists","Expand a pairless edge segment to a simple clink path ending at the terminal dart's face mate",2,map_face_pair_segment_exists),
 CHALLENGE("map-perimeter-select","A nonempty perimeter of a plain planar map contains a face-fixed dart or one whose face leaves it",2,map_perimeter_select),
 CHALLENGE("map-perimeter-selected-reduction","An empty perimeter or a selected, rerooted, strictly smaller colored planar perimeter reduction",2,map_perimeter_selected_reduction),
 CHALLENGE("map-perimeter-reduce-trace","An incoming family member yields an empty boundary or a strictly smaller paired reduction and a realized incoming trace",2,map_perimeter_reduce_trace),
 CHALLENGE("map-node-perimeter-cycle","A node perimeter is an injective node cycle inside the map carrier",2,map_node_perimeter_cycle),
 CHALLENGE("permutation-orbit-two","An orbit of size two is a cycle of two distinct successive darts",2,permutation_orbit_two),
 CHALLENGE("orbit-period-two-count","A nonfixed point that returns after two steps has an orbit of cardinality two",2,orbit_period_two_count),
 CHALLENGE("permutation-orbit-three","An orbit of size three is a cycle of three distinct successive darts",2,permutation_orbit_three),
 CHALLENGE("map-bridgeless-node-nonfixed","A bridgeless finite map has no fixed node dart",2,map_bridgeless_node_nonfixed),
 CHALLENGE("map-suppress-two-valid","Two WalkupE deletions at a two-dart node preserve validity and planarity and remove precisely those darts",2,map_suppress_two_valid),
 CHALLENGE("map-suppress-two-node","Suppressing a two-dart node preserves all survivor node values",2,map_suppress_two_node),
 CHALLENGE("map-suppress-two-face","Suppressing a two-dart node skips exactly the deleted face targets",2,map_suppress_two_face),
 CHALLENGE("map-suppress-two-edge","Suppressing a two-dart node pairs its surviving edge neighbors and preserves all other edge values",2,map_suppress_two_edge),
 CHALLENGE("map-suppress-two-orbits","Suppression preserves survivor node orbits and trims survivor face orbits by the deleted darts",2,map_suppress_two_orbits),
 CHALLENGE("map-suppress-two-eligible","Suppressing a two-dart node of an eligible map gives a smaller eligible map",2,map_suppress_two_eligible),
 CHALLENGE("map-suppress-two-colorable","A coloring after suppressing a two-dart node extends to a coloring of the original map",2,map_suppress_two_colorable),
 CHALLENGE("map-node-order-two-or-three","Bridgeless precubic maps have node order two or three at every dart",2,map_node_order_two_or_three),
 CHALLENGE("map-minimal-cubic","Every node orbit in a minimal counterexample is a three-dart cycle",2,map_minimal_cubic),
 CHALLENGE("ring-rotate-perimeter","Rotation preserves the unique node perimeter predicate",2,ring_rotate_perimeter),
 CHALLENGE("ring-rotate-simple","Rotation preserves the face-simple ring predicate",2,ring_rotate_simple),
 CHALLENGE("ring-rotate-rlink","Rotation preserves a face-simple rlink cycle",2,ring_rotate_rlink),
 CHALLENGE("ring-rotate-quasicubic","Rotation preserves cubicity outside the perimeter",2,ring_rotate_quasicubic),
 CHALLENGE("ring-rotate-trace","Cyclic color trace commutes with list rotation",1,ring_rotate_trace),
 CHALLENGE("color-reverse-trace","Reversing a color word rotates its reversed cyclic trace once",1,color_reverse_trace),
 CHALLENGE("color-reverse-word","Reversing a color word preserves its palette and list validity",1,color_reverse_word),
 CHALLENGE("color-trace-shift-at","Equal traces give equality up to one palette XOR translation at every index",2,color_trace_shift_at),
 CHALLENGE("matching-selection-transport","Conjugation transports invariant masks by inverse image",2,matching_selection_transport),
 CHALLENGE("matching-inverse-transport","An order isomorphism transports matchings back to its domain",2,matching_inverse_transport),
 CHALLENGE("matching-shift-transport","A matching on a translated natural interval relabels to its initial segment",2,matching_shift_transport),
 CHALLENGE("matching-shift-forward","A matching on an initial segment shifts to the translated natural interval",2,matching_shift_forward),
 CHALLENGE("matching-transport","Order isomorphisms transport noncrossing matchings",2,matching_transport),
 CHALLENGE("matching-cyclic-conjugation","Cyclic conjugation transports noncrossing matchings on a finite ordinal",2,matching_cyclic_conjugation),
 CHALLENGE("matching-carrier","Natural-port matchings agree with the carrier-level predicate",2,matching_carrier),
 CHALLENGE("matching-set-finite","The set of matchings on a naturalized carrier is finite",1,matching_set_finite),
 CHALLENGE("matching-set-membership","Membership in the matching index set is exactly the matching predicate",2,matching_set_membership),
 CHALLENGE("matching-empty","The empty graph matches the empty carrier",0,matching_empty),
 CHALLENGE("matching-set-empty","The empty carrier has exactly the empty matching",0,matching_set_empty),
 CHALLENGE("color-matching-factor-empty","The empty matching polynomial is one",0,matching_factor_empty),
 CHALLENGE("color-matching-product-fold","The chord product is its raw bounded conjunction",2,matching_product_fold),
 CHALLENGE("color-matching-factor-upper-bound","A factor has exactly the common raw Boolean upper bounds of its matching products",2,factor_bound),
 CHALLENGE("color-matching-factor-cons-bound","Every weighted matching is bounded by its semantic first-chord alternatives",1,factor_cons_bound),
 CHALLENGE("color-matching-factor-cons","Raw weighted matchings split directly into semantic first-chord alternatives",1,factor_cons),
 CHALLENGE("color-matching-factor-weighted-bound","Weighted raw matching factors have the pointwise semantic upper bounds",2,factor_weighted_bound),
 CHALLENGE("color-matching-product-round","Rounded chord product is universal chord compatibility",2,matching_product_round),
 CHALLENGE("color-matching-factor-round","Rounded factor is existence of a compatible noncrossing matching",1,matching_factor_round),
 CHALLENGE("color-move-coverage-round","Rounded coverage is existence of a move with a compatible matching",2,move_coverage_round),
 CHALLENGE("color-mask-selection-member","Selection membership is the rounded in-range mask bit",2,mask_selection_member),
 CHALLENGE("color-mask-bit-member","Rounding a zero-padded mask bit is exactly selection membership",2,mask_bit_member),
 CHALLENGE("color-mask-valid-selection","Binary mask selection is exactly in-range equality of the entry to true",2,mask_valid_selection),
 CHALLENGE("color-mask-trace","The eighteen binary mask actions are semantic flips followed by palette transport",2,mask_trace),
 CHALLENGE("color-chord-round","A rounded chord weight means agreement of selected endpoints and an allowed edge",2,matching_chord_round),
 CHALLENGE("color-row-realization","Every finite list has nested-pair row data with the same entries",1,chord_rows_realize),
 CHALLENGE("color-matrix-realization","A finite list of finite rows has nested-pair data for every table entry",1,chord_matrix_realize),
 CHALLENGE("color-chord-valuation","Finite chord rows can isolate exactly the forward edges of any given graph",2,chord_valuation),
 CHALLENGE("color-matching-factor-selected","An isolating chord valuation expresses matching-compatible mask selection",2,matching_factor_selected),
 CHALLENGE("color-matching-coverage-reflection","Universal weighted move coverage gives semantic matching coverage",2,matching_coverage_reflection),
 CHALLENGE("matching-oriented-selection","Checking each chord from its smaller endpoint suffices for a matching selection",2,matching_oriented_selection),
 CHALLENGE("matching-oriented-equality","Matching mates agree everywhere if they agree at each smaller endpoint",2,matching_oriented_equality),
 CHALLENGE("color-matching-product-interval","Split a raw chord product into two adjacent intervals",2,matching_product_interval),
 CHALLENGE("color-matching-chord-restrict","Restricting a matching preserves retained chord weights",2,matching_chord_restrict),
 CHALLENGE("color-matching-chord-zero-mate","A returning chord has neutral weight",2,matching_chord_zero_mate),
 CHALLENGE("color-matching-chord-shift","Translation of a word slice and its matching preserves each chord weight",2,matching_chord_shift),
 CHALLENGE("color-matching-product-shift","Translate a raw matching product onto an interval of the original word",2,matching_product_shift),
 CHALLENGE("color-matching-product-cut","Separate the first chord and its inside/outside raw weights",2,matching_product_cut),
 CHALLENGE("color-matching-product-subgraph","Translate a local product into any functional supergraph",2,matching_product_subgraph),
 CHALLENGE("color-matching-product-join","A reconstructed matching multiplies the first chord and the two local products",2,matching_product_join),
 CHALLENGE("color-matching-product-decomposition","Every nonempty matching splits into two smaller weighted matching products",1,matching_product_decomposition),
 CHALLENGE("color-matching-choices-empty","No remaining port gives no possible first chord",2,matching_choices_empty),
 CHALLENGE("color-matching-choices-last","A single remaining port determines the first chord",2,matching_choices_last),
 CHALLENGE("color-matching-suffix-cons","Adding a head shifts a chosen suffix by one index",2,matching_suffix_cons),
 CHALLENGE("color-matching-first-weight","The first chord of a cons word has the native head/tail weight",2,matching_first_weight),
 CHALLENGE("color-matching-first-offset","The first mate determines a bounded even offset in the tail",2,matching_first_offset),
 CHALLENGE("color-matching-cons-slices","Weighted matching slices are the native prefix and suffix of the tail",2,matching_cons_slices),
 CHALLENGE("color-matching-cons-join","A pair of tail matchings reconstructs a matching with the native weighted product",2,matching_cons_join),
 CHALLENGE("color-matching-choices-shift","Skipping two ports preserves each remaining first-chord contribution",2,matching_choices_shift),
 CHALLENGE("color-matching-choices-next","The first possible chord separates from the remaining choices",2,matching_choices_next),
 CHALLENGE("color-matching-chord-normalized","Chord weights depend only on normalized ports",2,matching_chord_normalized),
 CHALLENGE("color-matching-product-normalized","Matching products depend only on normalized ports",2,matching_product_normalized),
 CHALLENGE("color-matching-factor-normalized","Matching factors depend only on normalized ports",1,matching_factor_normalized),
 CHALLENGE("matching-restriction","An invariant restriction remains a noncrossing matching",2,matching_restriction),
 CHALLENGE("matching-chord-restriction","Restrict a matching to the interior of a chord without relabeling",2,matching_chord_restriction),
 CHALLENGE("matching-even","A noncrossing matching on a finite carrier has even cardinality",2,matching_even),
 CHALLENGE("matching-selection-union","Unions of invariant masks are invariant",2,matching_selection_union),
 CHALLENGE("matching-selection-edges","A selection on a functional graph agrees on the two endpoints of every edge",2,matching_selection_edges),
 CHALLENGE("matching-edge-selection","The two endpoints of a matching edge are an invariant mask",2,matching_edge_selection),
 CHALLENGE("matching-first-split","The first chord has an odd partner and separates two restricted matchings",1,matching_first_split),
 CHALLENGE("matching-first-decomposition","The first chord yields two matchings on natural initial segments",1,matching_first_decomposition),
 CHALLENGE("matching-first-round-trip","Relabeled first-chord pieces reconstruct exactly the original matching",1,matching_first_round_trip),
 CHALLENGE("matching-disjoint-union","Disjoint matchings combine when chords from different blocks do not cross",2,matching_disjoint_union),
 CHALLENGE("matching-separated-union","Matchings on ordered separated carriers combine without crossing",2,matching_separated_union),
 CHALLENGE("matching-single-chord","Two distinct endpoints form a noncrossing matching",2,matching_single_chord),
 CHALLENGE("matching-enclosed-union","A new outer chord encloses a matching on strictly intermediate vertices",2,matching_enclosed_union),
 CHALLENGE("matching-first-reconstruction","Glue the inside and outside intervals with their first chord",2,matching_first_reconstruction),
 CHALLENGE("matching-prepend-pair","Prepending a chord at the first two ports preserves noncrossing matching validity",2,matching_prepend_pair),
 CHALLENGE("matching-prepend-pair-selection","An invariant mask on a matching with a leading chord agrees on its endpoints and restricts to the suffix",2,matching_prepend_pair_selection),
 CHALLENGE("matching-leading-mates","The mates of two leading ports are paired to each other or strictly nested",2,matching_leading_mates),
 CHALLENGE("matching-smooth-interval","Smoothing the leading ports leaves a noncrossing matching on the survivor interval",2,matching_smooth_interval),
 CHALLENGE("matching-smooth-interval-selection","Selections on a smoothed interval lift uniformly with equal bits at the deleted ports",2,matching_smooth_interval_selection),
 CHALLENGE("matching-smooth-leading","Smoothing the leading pair of ports and shifting down yields a noncrossing matching",2,matching_smooth_leading),
 CHALLENGE("matching-smooth-leading-selection","Every selection on the relabeled smoothed matching lifts with agreeing leading bits and surviving ranks",2,matching_smooth_leading_selection),
 CHALLENGE("matching-first-recovery","The two restrictions and first chord recover the original graph",1,matching_first_recovery),
 CHALLENGE("matching-pair-reconstruction","Two initial-segment matchings reconstruct a matching with a new first chord",2,matching_pair_reconstruction),
 CHALLENGE("color-program-identity-emit","The identity program preserves arbitrary letters",1,program_identity_emit),
 CHALLENGE("color-program-identity-advance","The identity program keeps its state on arbitrary letters",1,program_identity_advance),
 CHALLENGE("color-program-identity","The identity program normalizes arbitrary lists",1,program_identity_run),
 CHALLENGE("color-program-state-cons","Cons shifts the state over a valid prefix; X=(head,tail), Y=(program,n)",2,program_state_cons),
 CHALLENGE("color-program-cons","Program execution commutes with cons and state advancement",2,program_cons),
 CHALLENGE("diagram-fold-empty","Empty neighbor and collision folds",2,interpreter_bases0),
 CHALLENGE("diagram-weighted-empty","Empty four-state weighted scan",2,interpreter_bases1),
 CHALLENGE("diagram-compatibility-empty","All four compatibility initial states on no groups",2,interpreter_bases2),
 CHALLENGE("diagram-observation-empty","All palettes and initial states on no groups",2,interpreter_bases3),
 CHALLENGE("diagram-fold-singleton","A Boolean fold of a singleton equals its row",2,interpreter_singletons),
 CHALLENGE("diagram-check-cons","Interior checking commutes with cons",2,interpreter_cons),
 CHALLENGE("diagram-model-definition","Model goodness is seeds or semantic goodness",2,model_definition),
 CHALLENGE("diagram-path-cons","A bit-path consumes its first projection",2,path_cons),
 CHALLENGE("diagram-observation-cons","All palette and basis observation constructor equations",2,observation_conses),
 CHALLENGE("diagram-compatibility-cons","Compatibility trace constructor equations",2,compatibility_conses),
 CHALLENGE("diagram-weighted-recurrences","Four basis recurrences from selector masks and homogeneity",2,weighted_recurrences),
 CHALLENGE("diagram-trace-selectors","The three trace selectors are mutually exclusive",1,trace_selectors),
 CHALLENGE("diagram-weighted-bases","Transitions on the four color basis vectors",2,weighted_bases),
 CHALLENGE("diagram-scan-cons","A Boolean scan consumes the first weighted row",2,scan_cons),
 CHALLENGE("diagram-scan-scale","A Boolean scan is homogeneous in its vector",2,scan_scale),
 CHALLENGE("diagram-weighted-scale","A weighted state fold is homogeneous in its vector",2,weighted_scale),
 CHALLENGE("diagram-weighted-step-scale","A weighted transition is homogeneous in its vector",2,weighted_step_scale),
 CHALLENGE("diagram-weighted-trace","Remaining trace is independent of the initial vector",2,weighted_trace),
 CHALLENGE("diagram-weighted-cons","A weighted state fold consumes its first row",2,weighted_cons),
 CHALLENGE("diagram-fold-concat","Boolean interpreter folds distribute over concatenation",2,interpreter_concats),
 CHALLENGE("diagram-fold-cons","Boolean interpreter folds commute with cons",2,interpreter_cons_group)
#undef CHALLENGE
};
const DefinitionChallenge *four_color_finitary_challenges(size_t *n){*n=sizeof(catalogue)/sizeof(*catalogue);return catalogue;}
const DefinitionChallenge *four_color_finitary_challenge(const char *name){size_t n;const DefinitionChallenge *c=four_color_finitary_challenges(&n);for(size_t i=0;i<n;i++)if(!strcmp(name,c[i].name))return c+i;return NULL;}
