#include "internal.h"
#include "embeddings.h"
#include "collars.h"
#include "metric-family.h"

static Symbol half(DefinitionState *s) {
  Symbol one=definition_symbol(s,"bool.True");
  Symbol two=definition_term(s,require_real_add(s),one,one);
  return definition_unary(s,require_real_inv(s),two);
}
static void vertices(DefinitionState *s,Symbol out[6]) {
  Operations o=operations(s);Symbol at=require_graph_apply(s),ids[]={o.zero,o.one,definition_symbol(s,"set.Two")};
  for(unsigned i=0;i<6;++i)out[i]=E(A(at,i<3?V0:V1,R(ids[i%3])));
}
static Symbol combine(DefinitionState *s,Symbol op,Symbol *values,unsigned n) {
  if(n==1)return values[0];
  Symbol a=combine(s,op,values,n/2),b=combine(s,op,values+n/2,n-n/2);
  return definition_term(s,op,a,b);
}
static Symbol k33_vertex_obstacles(DefinitionState *s) {
  Operations o=operations(s);Symbol points[6],obstacles[6],at=require_graph_apply(s),on=require_curve_image_on(s),image=require_curve_image(s),interval=require_real_interval(s),single=definition_symbol(s,"set.Singleton"),join=definition_symbol(s,"set.Union2");
  vertices(s,points);Symbol ids[]={o.zero,o.one,definition_symbol(s,"set.Two")},curves[9],traces[9],halves[2][9],h=half(s);
  for(unsigned i=0;i<9;++i){
    curves[i]=E(A(at,R(Y),PAIR(R(ids[i/3]),R(ids[i%3]))));traces[i]=E(U(image,R(curves[i])));
    halves[0][i]=E(A(on,R(curves[i]),A(interval,R(h),ONE)));
    halves[1][i]=E(A(on,R(curves[i]),A(interval,ZERO,R(h))));
  }
  for(unsigned v=0;v<6;++v){Symbol parts[14];unsigned n=0;
    for(unsigned e=0;e<9;++e)parts[n++]=(v==e/3)?halves[0][e]:(v==3+e%3?halves[1][e]:traces[e]);
    for(unsigned w=0;w<6;++w)if(w!=v)parts[n++]=E(U(single,R(points[w])));
    obstacles[v]=combine(s,join,parts,n);
  }
  Symbol tuple=obstacles[5];for(int i=4;i>=0;--i)tuple=E(PAIR(R(obstacles[i]),R(tuple)));return tuple;
}
GET(require_k33_vertex_obstacles,"k33VertexObstaclesC",2,k33_vertex_obstacles)
static Symbol arc_remote_halves(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),at=require_graph_apply(s),on=require_curve_image_on(s),interval=require_real_interval(s),compact=require_plane_compact(s),h=half(s);
  const DefinitionExpr *tail=A(on,R(X),A(interval,R(h),ONE)),*head=A(on,R(X),A(interval,ZERO,R(h)));
  return E(IMP(U(arc,R(X)),AND(AND(U(compact,tail),NOT(IN(A(at,R(X),ZERO),tail))),AND(U(compact,head),NOT(IN(A(at,R(X),ONE),head))))));
}
JORDAN_LAW("arc-remote-halves","The two remote closed half-arcs are compact and omit the opposite endpoint",arc_remote_halves);
static Symbol k33_vertex_avoidance(DefinitionState *s) {
  Operations o=operations(s);Symbol points[6],facts[6],compact=require_plane_compact(s),obs=require_k33_vertex_obstacles(s);vertices(s,points);
  Symbol rest=obs;
  for(unsigned i=0;i<6;++i){Symbol set=i==5?rest:definition_unary(s,o.p0,rest);if(i!=5)rest=definition_unary(s,o.p1,rest);
    Symbol others[5];unsigned n=0;for(unsigned j=0;j<6;++j)if(i!=j)others[n++]=E(IN(R(points[j]),R(set)));
    Symbol members=combine(s,o.and,others,5);
    facts[i]=E(AND(U(compact,R(set)),AND(NOT(IN(R(points[i]),R(set))),R(members))));
  }
  Symbol all=combine(s,o.and,facts,6);return E(IMP(A(require_k33_embedding(s),R(X),R(Y)),R(all)));
}
JORDAN_LAW("k33-vertex-avoidance","Each vertex has a compact obstacle containing all remote edges and other vertices, but not itself",k33_vertex_avoidance);
static Symbol k33_vertex_collars(DefinitionState *s) {
  Operations o=operations(s);Symbol points[6],sets[6],square=require_closed_square(s),comp=require_plane_complement(s),disjoint=definition_symbol(s,"set.Disjoint"),obs=require_k33_vertex_obstacles(s);vertices(s,points);
  Symbol rest=E(A(obs,R(X),P0(R(Y)))),facts[22];unsigned n=0;
  facts[n++]=E(AND(U(require_real(s),P1(R(Y))),A(require_real_less(s),ZERO,P1(R(Y)))));
  for(unsigned i=0;i<6;++i){Symbol set=i==5?rest:definition_unary(s,o.p0,rest);if(i!=5)rest=definition_unary(s,o.p1,rest);
    sets[i]=E(A(square,R(points[i]),P1(R(Y))));facts[n++]=E(SUBSET(R(sets[i]),U(comp,R(set))));
  }
  for(unsigned i=0;i<6;++i)for(unsigned j=0;j<i;++j)facts[n++]=E(A(disjoint,R(sets[j]),R(sets[i])));
  return combine(s,o.and,facts,n);
}
GET(require_k33_vertex_collars,"k33VertexCollarsC",2,k33_vertex_collars)
static Symbol k33_vertex_collars_exist(DefinitionState *s) {
  Operations o=operations(s);return E(IMP(A(require_k33_embedding(s),R(X),R(Y)),EX(A(require_k33_vertex_collars(s),L(R(X)),PAIR(L(R(Y)),B)))));
}
JORDAN_LAW("k33-vertex-collars","Every continuous K3,3 embedding admits pairwise disjoint positive vertex squares avoiding all remote arcs",k33_vertex_collars_exist);
