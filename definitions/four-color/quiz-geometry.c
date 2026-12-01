#include "internal.h"
#include "contracts.h"
#include "spoke.h"
#include "quiz-geometry.h"
#include "quiz-support.h"
#include "replacements.h"
#include "embedding.h"

Symbol four_color_map_quiz_kind(DefinitionState *s,unsigned k){
 Symbol n=definition_symbol(s,"bool.False"),succ=require_natural_successor(s);
 while(k--)n=definition_unary(s,succ,n);
 return n;
}
Symbol four_color_map_quiz_move_value(DefinitionState *s,unsigned k,Symbol map,Symbol x){
 definitions_require(k<20,"quiz move index");
 Symbol at=require_graph_apply(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s);
 Symbol e=definition_unary(s,edge,map),n=definition_unary(s,node,map),f=definition_unary(s,face,map);
 if(k<2)return x;
 Symbol nx=definition_term(s,at,n,x);if(k==2)return nx;
 Symbol nnx=definition_term(s,at,n,nx);if(k==3)return nnx;
 if(k==6)return definition_term(s,at,f,nnx);
 if(k==4||k==5){Symbol v=definition_term(s,at,e,nnx);return k==5?v:definition_term(s,at,n,v);}
 Symbol v=nx;
 if(k<=10){for(unsigned i=0;i<k-5;++i){v=definition_term(s,at,n,v);v=definition_term(s,at,e,v);}
  v=definition_term(s,at,e,v);return definition_term(s,at,f,v);}
 unsigned count=k<=14?k-9:k-13;
 for(unsigned i=0;i<count;++i)v=definition_term(s,at,f,v);
 return k<=14?definition_term(s,at,e,v):v;
}

static Symbol move(DefinitionState *s){
 Operations o=operations(s);
 Symbol at=require_graph_apply(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),
   succ=require_natural_successor(s),p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1"),
   eq=o.eq;
 Symbol e=definition_unary(s,edge,X),n=definition_unary(s,node,X),f=definition_unary(s,face,X),
   k=definition_unary(s,p0,Y),x=definition_unary(s,p1,Y),v[20],num[20];
 num[0]=o.zero;for(unsigned i=1;i<20;++i)num[i]=definition_unary(s,succ,num[i-1]);
 v[0]=v[1]=x;v[2]=definition_term(s,at,n,x);v[3]=definition_term(s,at,n,v[2]);
 v[5]=definition_term(s,at,e,v[3]);v[4]=definition_term(s,at,n,v[5]);v[6]=definition_term(s,at,f,v[3]);
 Symbol left=v[2],right=v[2];
 for(unsigned j=1;j<=6;++j){
  if(j<=5){left=definition_term(s,at,n,left);left=definition_term(s,at,e,left);}
  right=definition_term(s,at,f,right);
  if(j>=2){
   v[13+j]=right;
   if(j<=5){Symbol tip=definition_term(s,at,e,left);
    v[5+j]=definition_term(s,at,f,tip);v[9+j]=definition_term(s,at,e,right);}
  }
 }
 Symbol result=x;
 for(unsigned kind=20;kind-->2;){Symbol condition=definition_term(s,eq,k,num[kind]);
  result=E(ITE(R(condition),R(v[kind]),R(result)));}
 return result;
}
GET(require_map_quiz_move,"mapQuizMove",2,move)

static Symbol location(DefinitionState *s){
 Operations o=operations(s);Symbol cycle=require_map_face_cycle(s),at=require_graph_apply(s),
   normal=require_to_list(s),nat=require_to_nat(s),move=require_map_quiz_move(s);
 const DefinitionExpr *anchor=P0(R(Y)),*loc=P1(R(Y)),*sector=U(nat,P1(loc)),
   *word=A(cycle,R(X),anchor),*dart=A(at,U(normal,word),sector);
 return E(A(move,R(X),PAIR(P0(loc),dart)));
}
GET(require_map_quiz_location,"mapQuizLocation",2,location)

Symbol four_color_map_quiz_move_live_body(DefinitionState *s){
 Operations o=operations(s);Symbol darts=require_map_darts(s),move=require_map_quiz_move(s);
 return E(IMP(IN(P1(R(Y)),U(darts,R(X))),IN(A(move,R(X),R(Y)),U(darts,R(X)))));
}
Symbol four_color_map_quiz_location_live_body(DefinitionState *s){
 Operations o=operations(s);Symbol darts=require_map_darts(s),orbit=require_map_face_orbit(s),
   card=require_nat_cardinality(s),nat=require_to_nat(s),location=require_map_quiz_location(s);
 const DefinitionExpr *anchor=P0(R(Y)),*index=U(nat,P1(P1(R(Y)))),
   *size=U(card,A(orbit,R(X),anchor)),*carrier=U(darts,R(X));
 return E(IMP(AND(IN(anchor,carrier),IN(index,size)),IN(A(location,R(X),R(Y)),carrier)));
}
Symbol four_color_map_face_cycle_value_body(DefinitionState *s){
 Operations o=operations(s);Symbol darts=require_map_darts(s),orbit=require_map_face_orbit(s),
   card=require_nat_cardinality(s),nat=require_to_nat(s),cycle=require_map_face_cycle(s),
   normal=require_to_list(s),at=require_graph_apply(s);
 const DefinitionExpr *anchor=P0(R(Y)),*index=U(nat,P1(R(Y))),
   *face=A(orbit,R(X),anchor),*size=U(card,face),*carrier=U(darts,R(X)),
   *value=A(at,U(normal,A(cycle,R(X),anchor)),index);
 return E(IMP(AND(IN(anchor,carrier),IN(index,size)),
  AND(IN(value,face),EQ(U(card,A(orbit,R(X),value)),size))));
}
Symbol four_color_map_face_cycle_start_body(DefinitionState *s){
 Operations o=operations(s);Symbol darts=require_map_darts(s),cycle=require_map_face_cycle(s),
   normal=require_to_list(s),at=require_graph_apply(s);
 return E(IMP(IN(R(Y),U(darts,R(X))),EQ(A(at,U(normal,A(cycle,R(X),R(Y))),ZERO),R(Y))));
}
static Symbol face_cycle_coordinate(DefinitionState *s,bool from_dart){
 Operations o=operations(s);Symbol darts=require_map_darts(s),orbit=require_map_face_orbit(s),
   card=require_nat_cardinality(s),cycle=require_map_face_cycle(s),normal=require_to_list(s),
   inverse=require_inverse(s),at=require_graph_apply(s);
 const DefinitionExpr *anchor=P0(R(Y)),*point=P1(R(Y)),*face=A(orbit,R(X),anchor),
   *word=U(normal,A(cycle,R(X),anchor)),*back=U(inverse,word),*size=U(card,face);
 const DefinitionExpr *live=IN(anchor,U(darts,R(X)));
 if(from_dart){
  const DefinitionExpr *index=A(at,back,point);
  return E(IMP(AND(live,IN(point,face)),AND(IN(index,size),EQ(A(at,word,index),point))));
 }
 return E(IMP(AND(live,IN(point,size)),EQ(A(at,back,A(at,word,point)),point)));
}
Symbol four_color_map_face_cycle_coordinate_body(DefinitionState *s){return face_cycle_coordinate(s,true);}
Symbol four_color_map_face_cycle_index_readback_body(DefinitionState *s){return face_cycle_coordinate(s,false);}

/* X=((source map,source anchor),(ambient map,ambient anchor)), Y is a
 * source dart. The source and ambient face cycles use the same offset. */
static Symbol face_cycle_transport(DefinitionState *s){
 Operations o=operations(s);Symbol cycle=require_map_face_cycle(s),normal=require_to_list(s),
   inverse=require_inverse(s),at=require_graph_apply(s);
 const DefinitionExpr *a=U(normal,A(cycle,P0(V0),P1(V0))),*b=U(normal,A(cycle,P0(V1),P1(V1)));
 return E(A(at,b,A(at,U(inverse,a),R(Y))));
}
GET(require_map_face_cycle_transport,"mapFaceCycleTransport",2,face_cycle_transport)
Symbol four_color_map_face_cycle_transport_anchor_body(DefinitionState *s){
 Operations o=operations(s);Symbol transport=require_map_face_cycle_transport(s),darts=require_map_darts(s);
 const DefinitionExpr *live=AND(IN(P1(V0),U(darts,P0(V0))),IN(P1(V1),U(darts,P0(V1))));
 return E(IMP(live,EQ(A(transport,R(X),P1(V0)),P1(V1))));
}
Symbol four_color_map_face_cycle_transport_point_body(DefinitionState *s){
 Operations o=operations(s);Symbol transport=require_map_face_cycle_transport(s),darts=require_map_darts(s),
   orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),face=require_map_face(s),at=require_graph_apply(s);
 const DefinitionExpr *m=P0(V0),*h=P0(V1),*a=P1(V0),*b=P1(V1),*x=R(Y);
 const DefinitionExpr *left=A(orbit,m,a),*right=A(orbit,h,b),*come=A(transport,R(X),x);
 const DefinitionExpr *live=AND(IN(a,U(darts,m)),IN(b,U(darts,h)));
 const DefinitionExpr *sizes=EQ(U(card,left),U(card,right));
 const DefinitionExpr *next=A(transport,R(X),A(at,U(face,m),x));
 return E(IMP(AND(live,AND(sizes,IN(x,left))),AND(IN(come,right),
   AND(EQ(next,A(at,U(face,h),come)),EQ(U(card,A(orbit,m,x)),U(card,A(orbit,h,come)))))));
}
/* These corner equations apply to the source as well as to the ambient map. */
Symbol four_color_map_quiz_corner_moves_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),
  at=require_graph_apply(s),f=require_map_face(s),e=require_map_edge(s),n=require_map_node(s);
 const DefinitionExpr *m=R(X),*y=R(Y),*E=U(e,m),*N=U(n,m),*F=U(f,m);
 const DefinitionExpr *ey=A(at,E,y),*ny=A(at,N,y),*eny=A(at,E,ny),*corner=A(at,F,ey);
 const DefinitionExpr *left=A(at,N,eny),*right=A(at,N,ey),*bent=A(at,E,A(at,N,left));
 const DefinitionExpr *lc=A(at,F,A(at,E,left)),*rc=A(at,F,A(at,E,right)),*L=A(at,F,bent);
 return E(IMP(AND(U(valid,m),IN(y,U(darts,m))),AND(EQ(A(at,N,corner),y),AND(EQ(lc,eny),
  AND(EQ(rc,ey),AND(EQ(A(at,F,eny),y),EQ(L,left)))))));
}
Symbol four_color_map_quiz_corner_cubic_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),
  at=require_graph_apply(s),f=require_map_face(s),e=require_map_edge(s),n=require_map_node(s);
 const DefinitionExpr *m=R(X),*y=R(Y),*edge=U(e,m),*node=U(n,m),*face=U(f,m);
 const DefinitionExpr *x=A(at,face,A(at,edge,y)),*cube=A(at,node,A(at,node,A(at,node,x)));
 return E(IMP(AND(U(valid,m),AND(IN(y,U(darts,m)),EQ(cube,x))),EQ(A(at,face,A(at,edge,x)),A(at,node,y))));
}
Symbol four_color_map_quiz_face_cubic_rotation_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),darts=require_map_darts(s),
  at=require_graph_apply(s),f=require_map_face(s),e=require_map_edge(s),n=require_map_node(s);
 const DefinitionExpr *m=R(X),*y=R(Y),*edge=U(e,m),*node=U(n,m),*face=U(f,m);
 const DefinitionExpr *x=A(at,face,y),*cube=A(at,node,A(at,node,A(at,node,x)));
 const DefinitionExpr *guard=AND(AND(U(valid,m),U(plain,m)),AND(IN(y,U(darts,m)),EQ(cube,x)));
 return E(IMP(guard,EQ(x,A(at,node,A(at,node,A(at,edge,y))))));
}
Symbol four_color_map_face_cycle_step_body(DefinitionState *s){
 Operations o=operations(s);Symbol darts=require_map_darts(s),orbit=require_map_face_orbit(s),
   face=require_map_face(s),card=require_nat_cardinality(s),nat=require_to_nat(s),
   cycle=require_map_face_cycle(s),normal=require_to_list(s),at=require_graph_apply(s),
   succ=require_natural_successor(s);
 const DefinitionExpr *anchor=P0(R(Y)),*index=U(nat,P1(R(Y))),
   *size=U(card,A(orbit,R(X),anchor)),*word=U(normal,A(cycle,R(X),anchor)),
   *next=U(succ,index),*wrapped=ITE(EQ(next,size),ZERO,next);
 return E(IMP(AND(IN(anchor,U(darts,R(X))),IN(index,size)),
  EQ(A(at,U(face,R(X)),A(at,word,index)),A(at,word,wrapped))));
}

Symbol four_color_map_quiz_permutation_laws_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),at=require_graph_apply(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s);
 const DefinitionExpr *e=U(edge,R(X)),*n=U(node,R(X)),*f=U(face,R(X)),*x=R(Y);
 return E(IMP(AND(U(valid,R(X)),AND(U(minimal,R(X)),IN(x,U(darts,R(X))))),
  AND(EQ(A(at,e,A(at,e,x)),x),AND(EQ(A(at,n,A(at,n,A(at,n,x))),x),
   EQ(A(at,f,x),A(at,n,A(at,n,A(at,e,x))))))));
}

/* No degree-specific fan wrap is asserted here. These are exactly the moves
 * forced by E^2=N^3=1 and NFE=1, independently of face sizes. Sector shifts
 * are written using F(x), so no predecessor index is hidden in the statement. */
Symbol four_color_map_quiz_basic_transitions_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),at=require_graph_apply(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),
  move=require_map_quiz_move(s),e=definition_unary(s,edge,X),n=definition_unary(s,node,X),f=definition_unary(s,face,X);
 const unsigned rows[][5]={
  /* left?, source kind, source shifted by F?, target kind, target shifted? */
  {1,1,1,2,0},{0,1,0,3,1},{1,2,0,4,0},{0,2,1,2,0},
  {1,3,0,3,1},{0,3,0,4,0},{0,5,0,1,0},{1,6,0,1,0},
  {1,7,0,6,0},{1,8,0,7,0},{1,9,0,8,0},{1,10,0,9,0},
  {0,11,1,5,0},{0,12,0,11,0},{0,13,0,12,0},{0,14,0,13,0}};
 Symbol result=o.one,fx=definition_term(s,at,f,Y);
 for(unsigned i=sizeof rows/sizeof *rows;i--;){
  Symbol source=definition_term(s,move,X,E(PAIR(R(four_color_map_quiz_kind(s,rows[i][1])),R(rows[i][2]?fx:Y)))),
   target=definition_term(s,move,X,E(PAIR(R(four_color_map_quiz_kind(s,rows[i][3])),R(rows[i][4]?fx:Y))));
  if(rows[i][0])source=definition_term(s,at,n,source);
  source=definition_term(s,at,e,source);source=definition_term(s,at,n,source);
  Symbol equal=definition_term(s,o.eq,source,target);
  result=i==sizeof rows/sizeof *rows-1?equal:definition_term(s,o.and,equal,result);
 }
 return E(IMP(AND(U(valid,R(X)),AND(U(minimal,R(X)),IN(R(Y),U(darts,R(X))))),R(result)));
}

Symbol four_color_map_quiz_fan_inputs_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
   at=require_graph_apply(s),node=require_map_node(s),move=require_map_quiz_move(s);
 Symbol four=four_color_map_quiz_kind(s,4),five=four_color_map_quiz_kind(s,5),six=four_color_map_quiz_kind(s,6);
 const DefinitionExpr *m=R(X),*x=R(Y),*n=U(node,m);
 const DefinitionExpr *a=A(move,m,PAIR(R(four),x)),*b=A(move,m,PAIR(R(five),x)),*c=A(move,m,PAIR(R(six),x));
 return E(IMP(AND(U(valid,m),AND(U(minimal,m),IN(x,U(darts,m)))),
   AND(EQ(A(at,n,b),a),EQ(A(at,n,a),c))));
}

/* These locations lie on the spoke/hat faces recorded in a degree sector.
 * Inner-spoke roots remain on that same spoke face, regardless of its size.
 * The other fan faces need their explicit small-degree hypotheses. */
Symbol four_color_map_quiz_basic_faces_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),at=require_graph_apply(s),edge=require_map_edge(s),face=require_map_face(s),
  orbit=require_map_face_orbit(s),move=require_map_quiz_move(s);
 Symbol e=definition_unary(s,edge,X),f=definition_unary(s,face,X),fx=definition_term(s,at,f,Y),
  ex=definition_term(s,at,e,Y),fex=definition_term(s,at,f,ex),ffex=definition_term(s,at,f,fex),
  hat=definition_term(s,at,e,ffex);
 const unsigned rows[][3]={{2,1,0},{3,0,0},{5,1,0},{6,0,0},{4,0,1},{7,0,1},{11,1,1},
  {15,1,0},{16,1,0},{17,1,0},{18,1,0},{19,1,0}};
 Symbol result=o.one;
 for(unsigned i=sizeof rows/sizeof *rows;i--;){
  Symbol kind=four_color_map_quiz_kind(s,rows[i][0]),args=E(PAIR(R(kind),R(rows[i][1]?fx:Y))),
   source=definition_term(s,move,X,args),target=rows[i][2]?hat:ex;
  Symbol a=definition_term(s,orbit,X,source),b=definition_term(s,orbit,X,target),equal=definition_term(s,o.eq,a,b);
  result=i==sizeof rows/sizeof *rows-1?equal:definition_term(s,o.and,equal,result);
 }
 return E(IMP(AND(U(valid,R(X)),AND(U(minimal,R(X)),IN(R(Y),U(darts,R(X))))),R(result)));
}

static Symbol face_period(DefinitionState *s,unsigned size){
 Operations o=operations(s);Symbol darts=require_map_darts(s),face=require_map_face(s),
  orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),at=require_graph_apply(s);
 Symbol f=definition_unary(s,face,X),end=Y,n=four_color_replacement_ordinal(s,size);
 for(unsigned i=0;i<size;++i)end=definition_term(s,at,f,end);
 return E(IMP(AND(IN(R(Y),U(darts,R(X))),EQ(U(card,A(orbit,R(X),R(Y))),R(n))),EQ(R(end),R(Y))));
}
#define PERIOD(k) Symbol four_color_map_quiz_face_period_##k##_body(DefinitionState *s){return face_period(s,k);}
PERIOD(5) PERIOD(6) PERIOD(7) PERIOD(8)
#undef PERIOD

static Symbol fan_wrap(DefinitionState *s,unsigned size){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),face=require_map_face(s),edge=require_map_edge(s),node=require_map_node(s),
  orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),at=require_graph_apply(s),move=require_map_quiz_move(s);
 Symbol f=definition_unary(s,face,X),e=definition_unary(s,edge,X),n=definition_unary(s,node,X),
  ex=definition_term(s,at,e,Y),fx=definition_term(s,at,f,Y),arity=four_color_replacement_ordinal(s,size),
  hat=four_color_map_quiz_kind(s,4),left=four_color_map_quiz_kind(s,size+2),right=four_color_map_quiz_kind(s,size+6);
 Symbol a=definition_term(s,move,X,E(PAIR(R(hat),R(Y)))),b=definition_term(s,move,X,E(PAIR(R(hat),R(fx))));
 a=definition_term(s,at,n,a);a=definition_term(s,at,e,a);a=definition_term(s,at,n,a);
 b=definition_term(s,at,e,b);b=definition_term(s,at,n,b);
 Symbol l=definition_term(s,move,X,E(PAIR(R(left),R(fx)))),r=definition_term(s,move,X,E(PAIR(R(right),R(fx))));
 return E(IMP(AND(AND(U(valid,R(X)),AND(U(minimal,R(X)),IN(R(Y),U(darts,R(X))))),
  EQ(U(card,A(orbit,R(X),R(ex))),R(arity))),AND(EQ(R(a),R(l)),EQ(R(b),R(r)))));
}
#define FAN_WRAP(k) Symbol four_color_map_quiz_fan_wrap_##k##_body(DefinitionState *s){return fan_wrap(s,k);}
FAN_WRAP(5) FAN_WRAP(6) FAN_WRAP(7) FAN_WRAP(8)
#undef FAN_WRAP

static Symbol fan_faces(DefinitionState *s,unsigned size){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),face=require_map_face(s),edge=require_map_edge(s),
  orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),at=require_graph_apply(s),move=require_map_quiz_move(s);
 Symbol f=definition_unary(s,face,X),e=definition_unary(s,edge,X),fx=definition_term(s,at,f,Y),
  ex=definition_term(s,at,e,Y),result=o.one;
 unsigned first=size?8:12,last=size?size+2:14;
 for(unsigned k=last+1;k-->first;){
  Symbol kind=four_color_map_quiz_kind(s,k),source=definition_term(s,move,X,E(PAIR(R(kind),R(fx)))),target=ex;
  unsigned power=size?size-k+5:k-9;
  for(unsigned j=0;j<power;++j)target=definition_term(s,at,f,target);
  target=definition_term(s,at,e,target);
  Symbol a=definition_term(s,orbit,X,source),b=definition_term(s,orbit,X,target),equal=definition_term(s,o.eq,a,b);
  result=k==last?equal:definition_term(s,o.and,equal,result);
 }
 Symbol guard=E(AND(U(valid,R(X)),AND(U(minimal,R(X)),IN(R(Y),U(darts,R(X))))));
 if(size){Symbol arity=four_color_replacement_ordinal(s,size),degree=E(EQ(U(card,A(orbit,R(X),R(ex))),R(arity)));
  guard=definition_term(s,o.and,guard,degree);}
 return E(IMP(R(guard),R(result)));
}
Symbol four_color_map_quiz_right_fan_faces_body(DefinitionState *s){return fan_faces(s,0);}
#define FAN_FACES(k) Symbol four_color_map_quiz_left_fan_faces_##k##_body(DefinitionState *s){return fan_faces(s,k);}
FAN_FACES(6) FAN_FACES(7) FAN_FACES(8)
#undef FAN_FACES

static Symbol inner_roots(DefinitionState *s,unsigned size){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),face=require_map_face(s),edge=require_map_edge(s),node=require_map_node(s),
  orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),at=require_graph_apply(s),move=require_map_quiz_move(s);
 Symbol f=definition_unary(s,face,X),e=definition_unary(s,edge,X),n=definition_unary(s,node,X),
  fx=definition_term(s,at,f,Y),ex=definition_term(s,at,e,Y),arity=four_color_replacement_ordinal(s,size),result=o.one;
 for(unsigned j=size-1;j-->2;){
  Symbol source=four_color_map_quiz_kind(s,j+13),mate=four_color_map_quiz_kind(s,j==size-2?4:j+9),
   right=four_color_map_quiz_kind(s,size+4-j);
  Symbol dart=definition_term(s,move,X,E(PAIR(R(source),R(fx)))),ed=definition_term(s,at,e,dart),rd=definition_term(s,at,n,ed),
   mate_dart=definition_term(s,move,X,E(PAIR(R(mate),R(fx)))),right_dart=definition_term(s,move,X,E(PAIR(R(right),R(fx))));
  Symbol row=E(AND(EQ(R(ed),R(mate_dart)),EQ(R(rd),R(right_dart))));
  result=j==size-2?row:definition_term(s,o.and,row,result);
 }
 return E(IMP(AND(AND(U(valid,R(X)),AND(U(minimal,R(X)),IN(R(Y),U(darts,R(X))))),
  EQ(U(card,A(orbit,R(X),R(ex))),R(arity))),R(result)));
}
#define INNER_ROOTS(k) Symbol four_color_map_quiz_inner_roots_##k##_body(DefinitionState *s){return inner_roots(s,k);}
INNER_ROOTS(5) INNER_ROOTS(6) INNER_ROOTS(7) INNER_ROOTS(8)
#undef INNER_ROOTS

Symbol four_color_map_quiz_root_edges_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),face=require_map_face(s),edge=require_map_edge(s),at=require_graph_apply(s),move=require_map_quiz_move(s);
 Symbol f=definition_unary(s,face,X),e=definition_unary(s,edge,X),fx=definition_term(s,at,f,Y),
  k1=four_color_map_quiz_kind(s,1),k2=four_color_map_quiz_kind(s,2),
  k3=four_color_map_quiz_kind(s,3),k5=four_color_map_quiz_kind(s,5);
 const DefinitionExpr *a=A(move,R(X),PAIR(R(k1),R(Y))),*b=A(move,R(X),PAIR(R(k2),R(fx))),
  *c=A(move,R(X),PAIR(R(k3),R(Y))),*d=A(move,R(X),PAIR(R(k5),R(Y)));
 return E(IMP(AND(U(valid,R(X)),AND(U(minimal,R(X)),IN(R(Y),U(darts,R(X))))),
  AND(EQ(A(at,R(e),a),b),EQ(A(at,R(e),c),d))));
}

/* X=((source,ring),(ambient,h)), Y=(source start,ambient start). */
static Symbol map_quiz_corner(DefinitionState *s){
 Operations o=operations(s);Symbol kernel=require_map_ring_kernel(s),edge=require_map_edge(s),face=require_map_face(s),at=require_graph_apply(s);
 const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*K=A(kernel,m,r),*y=P0(R(Y)),*b=P1(R(Y));
 const DefinitionExpr *x=A(at,U(face,m),A(at,U(edge,m),y)),*u=A(at,U(face,a),A(at,U(edge,a),b));
 const DefinitionExpr *ex=A(at,U(edge,m),x),*eu=A(at,U(edge,a),u);
 return E(AND(IN(x,K),AND(IN(ex,K),AND(EQ(A(at,h,x),u),EQ(A(at,h,ex),eu)))));
}
GET(require_map_quiz_corner,"mapQuizCorner",2,map_quiz_corner)

static Symbol map_corner_advance(DefinitionState *s,Symbol map,Symbol start,bool left,unsigned steps){
 Symbol e=require_map_edge(s),n=require_map_node(s),at=require_graph_apply(s);
 Symbol edge=definition_unary(s,e,map),node=definition_unary(s,n,map);
 for(unsigned i=0;i<steps;++i){
  if(left)start=definition_term(s,at,node,start);
  start=definition_term(s,at,edge,start);
  start=definition_term(s,at,node,start);
 }
 return start;
}

static Symbol corner_extension_contract(DefinitionState *s,bool result_only){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),darts=require_map_darts(s),
  minimal=require_map_minimal_counterexample(s),quasi=require_map_quasicubic(s),kernel=require_map_ring_kernel(s),
  typed=require_map_preembedding_typed(s),faces=require_map_preembedding_faces(s),
  move=require_map_quiz_source_visit(s),corner=require_map_quiz_corner(s),orbit=require_map_face_orbit(s),
  central=require_map_edge_central(s),edge=require_map_edge(s),face=require_map_face(s),at=require_graph_apply(s);
 Symbol m=E(P0(V0)),r=E(P1(V0)),a=E(P0(V1)),h=E(P1(V1)),start=E(P0(P1(R(Y)))),base=E(P1(P1(R(Y))));
 const DefinitionExpr *tag=P0(R(Y)),*K=A(kernel,R(m),R(r)),*pair=PAIR(R(start),R(base));
 const DefinitionExpr *pre=PAIR(R(m),PAIR(R(a),K)),*C=A(central,PAIR(R(m),R(a)),R(h));
 const DefinitionExpr *source=AND(U(valid,R(m)),AND(U(plain,R(m)),A(quasi,R(m),R(r))));
 const DefinitionExpr *ambient=AND(U(valid,R(a)),AND(U(plain,R(a)),U(minimal,R(a))));
 const DefinitionExpr *morphism=AND(A(typed,pre,R(h)),A(faces,pre,R(h)));
 const DefinitionExpr *live=AND(IN(R(start),U(darts,R(m))),IN(R(base),U(darts,R(a))));
 const DefinitionExpr *z=A(move,R(m),PAIR(tag,R(start))),*w=A(move,R(a),PAIR(tag,R(base)));
 const DefinitionExpr *known=AND(IN(z,K),EQ(A(at,R(h),z),w));
 const DefinitionExpr *guard=AND(source,AND(ambient,AND(morphism,AND(live,AND(known,A(corner,R(X),pair))))));
 const DefinitionExpr *e=U(edge,R(m)),*f=U(face,R(m)),*x=A(at,f,A(at,e,R(start))),*mate=A(at,e,x);
 const DefinitionExpr *new_edge=A(orbit,R(m),A(at,e,z));
 const DefinitionExpr *attached=OR(EQ(new_edge,A(orbit,R(m),x)),EQ(new_edge,A(orbit,R(m),mate)));
 Symbol union_op=definition_symbol(s,"set.Union2"),upair=definition_symbol(s,"set.Upair"),single=definition_symbol(s,"set.Singleton");
 const DefinitionExpr *old=A(upair,A(orbit,R(m),x),A(orbit,R(m),mate));
 const DefinitionExpr *support=A(union_op,old,U(single,A(orbit,R(m),z)));
 Symbol child[2][2];
 for(unsigned j=0;j<2;++j)for(unsigned k=0;k<2;++k){
  Symbol begin=map_corner_advance(s,m,start,j==0,k+1),finish=map_corner_advance(s,a,base,j==0,k+1);
  const DefinitionExpr *u=A(at,f,A(at,e,R(begin))),*eu=A(at,e,u);
  child[j][k]=E(AND(A(corner,R(X),PAIR(R(begin),R(finish))),AND(IN(A(orbit,R(m),u),support),IN(A(orbit,R(m),eu),support))));
 }
 const DefinitionExpr *next=ITE(EQ(tag,R(four_color_map_quiz_kind(s,5))),R(child[0][1]),
  ITE(EQ(tag,R(four_color_map_quiz_kind(s,6))),R(child[1][1]),AND(R(child[0][0]),R(child[1][0]))));
 const DefinitionExpr *result=AND(IN(z,C),AND(attached,next));
 return result_only?E(result):E(IMP(guard,result));
}
static Symbol corner_extension_result(DefinitionState *s){return corner_extension_contract(s,true);}
GET(require_map_quiz_corner_result,"mapQuizCornerResult",2,corner_extension_result)
/* The row's visits are the actual source and ambient motions. */
Symbol four_color_map_quiz_corner_extension_body(DefinitionState *s){return corner_extension_contract(s,false);}

Symbol four_color_map_quiz_root_seed_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),darts=require_map_darts(s),
  kernel=require_map_ring_kernel(s),edge=require_map_edge(s),node=require_map_node(s),at=require_graph_apply(s),
  corner=require_map_quiz_corner(s);
 const DefinitionExpr *m=P0(V0),*r=P1(V0),*a=P0(V1),*h=P1(V1),*y=P0(R(Y)),*b=P1(R(Y));
 const DefinitionExpr *e=A(at,U(edge,m),y),*E=A(at,U(edge,a),b),*K=A(kernel,m,r);
 const DefinitionExpr *maps=AND(AND(U(valid,m),U(plain,m)),AND(U(valid,a),U(plain,a)));
 const DefinitionExpr *live=AND(IN(y,U(darts,m)),IN(b,U(darts,a)));
 const DefinitionExpr *points=AND(IN(y,K),AND(IN(e,K),AND(EQ(A(at,h,y),b),EQ(A(at,h,e),E))));
 const DefinitionExpr *next=PAIR(A(at,U(node,m),e),A(at,U(node,a),E));
 return E(IMP(AND(maps,AND(live,points)),A(corner,R(X),next)));
}
