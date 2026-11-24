#include "internal.h"
#include "embeddings.h"
#include "definitions/lists.h"

/* The six vertex names remain list evaluations, also in the grid consumer.
 * The fixed conjunction here avoids a second layer of index quantification. */
static Symbol k33_vertices(DefinitionState *s) {
  Operations o=operations(s);
  Symbol list=require_is_list(s),domain=require_function_domain(s),at=require_graph_apply(s);
  Symbol three=definition_unary(s,require_successor(s),definition_symbol(s,"set.Two"));
  Symbol indices[]={o.zero,o.one,definition_symbol(s,"set.Two")},points[6];
  for(unsigned i=0;i<6;++i)points[i]=E(A(at,i<3?V0:V1,R(indices[i%3])));
  Symbol facts=E(AND(AND(U(list,V0),EQ(U(domain,V0),R(three))),AND(U(list,V1),EQ(U(domain,V1),R(three)))));
  for(unsigned i=0;i<6;++i) {
    facts=E(AND(R(facts),IN(R(points[i]),R(require_complex_set(s)))));
    for(unsigned j=0;j<i;++j)facts=E(AND(R(facts),NOT(EQ(R(points[j]),R(points[i])))));
  }
  return facts;
}
GET(require_k33_vertices,"k33VerticesC",1,k33_vertices)

/* Shared incidence contract. All same-kind quantifiers use paired indices.
 * Each curve is globally continuous and simple on [0,1]; a walk need only be
 * rectilinear in the intermediate predicate. Contacts concern entire traces. */
static Symbol embedding(DefinitionState *s,unsigned mode) {
  Operations o=operations(s);
  Symbol vertices=require_k33_vertices(s),at=require_graph_apply(s),fn=require_function(s),domain=require_function_domain(s);
  Symbol three=definition_unary(s,require_successor(s),definition_symbol(s,"set.Two"));
  Symbol product=definition_symbol(s,"set.CartProd"),meet=require_intersection(s),upair=definition_symbol(s,"set.Upair");
  Symbol trace=mode?require_walk_trace(s):require_curve_image(s);
  Symbol valid=mode==2?require_vertex_simple_walk(s):(mode?require_rectilinear_walk(s):require_plane_arc(s));
  const DefinitionExpr *family=mode==2?P1(R(Y)):R(Y),*grid=P0(R(Y));
  const DefinitionExpr *a=V0,*b=V1,*w=A(at,L(family),PAIR(P0(B),P1(B)));
  const DefinitionExpr *start=mode?U(require_walk_start(s),w):A(at,w,ZERO);
  const DefinitionExpr *end=mode?U(require_walk_end(s),w):A(at,w,ONE);
  Symbol shape=E(AND(U(valid,w),AND(EQ(start,A(at,L(a),P0(B))),EQ(end,A(at,L(b),P1(B))))));
  if(mode==2)shape=E(AND(R(shape),A(require_walk_edges(s),w,A(require_grid_edge(s),B,L(L(grid))))));
  Symbol all=E(AI(AND(IN(P0(B),R(three)),IN(P1(B),R(three))),R(shape)));
  const DefinitionExpr *e=P0(B),*d=P1(B),*i=P0(e),*j=P1(e),*k=P0(d),*l=P1(d);
  const DefinitionExpr *bounds=AND(AND(IN(i,R(three)),IN(j,R(three))),AND(IN(k,R(three)),IN(l,R(three))));
  const DefinitionExpr *different=NOT(AND(EQ(i,k),EQ(j,l)));
  const DefinitionExpr *ends0=A(upair,A(at,L(a),i),A(at,L(b),j));
  const DefinitionExpr *ends1=A(upair,A(at,L(a),k),A(at,L(b),l));
  Symbol contacts=E(AI(AND(bounds,different),SUBSET(A(meet,U(trace,A(at,L(family),PAIR(i,j))),U(trace,A(at,L(family),PAIR(k,l)))),A(meet,ends0,ends1))));
  Symbol data=E(AND(U(fn,family),EQ(U(domain,family),A(product,R(three),R(three)))));
  if(mode==2) {
    Symbol finite=require_finite(s),reals=require_real_set(s);
    data=E(AND(R(data),AND(AND(U(finite,P0(grid)),U(finite,P1(grid))),AND(SUBSET(P0(grid),R(reals)),SUBSET(P1(grid),R(reals))))));
  }
  return E(AND(U(vertices,R(X)),AND(R(data),AND(R(all),R(contacts)))));
}
static Symbol k33_embedding(DefinitionState *s){return embedding(s,0);}
static Symbol rectilinear_k33(DefinitionState *s){return embedding(s,1);}
static Symbol grid_k33(DefinitionState *s){return embedding(s,2);}
GET(require_k33_embedding,"k33EmbeddingC",2,k33_embedding)
GET(require_rectilinear_k33,"rectilinearK33C",2,rectilinear_k33)
GET(require_grid_k33,"gridK33C",2,grid_k33)
static Symbol grid_k33_family_obstruction(DefinitionState *s) {
  Operations o=operations(s);return E(IMP(A(require_grid_k33(s),R(X),R(Y)),ZERO));
}
static Symbol k33_rectilinear_realization(DefinitionState *s) {
  Operations o=operations(s);return E(IMP(A(require_k33_embedding(s),R(X),R(Y)),EX(A(require_rectilinear_k33(s),L(R(X)),B))));
}
static Symbol k33_grid_realization(DefinitionState *s) {
  Operations o=operations(s);return E(IMP(A(require_k33_embedding(s),R(X),R(Y)),EX(A(require_grid_k33(s),L(R(X)),B))));
}
static Symbol continuous_k33_obstruction(DefinitionState *s) {
  Operations o=operations(s);return E(IMP(A(require_k33_embedding(s),R(X),R(Y)),ZERO));
}
JORDAN_LAW("grid-k33-family-obstruction","Nine labelled simple grid walks cannot embed K3,3",grid_k33_family_obstruction);
JORDAN_LAW("k33-grid-realization","A continuous labelled K3,3 embedding supplies a simple common-grid realization",k33_grid_realization);
JORDAN_LAW("continuous-k33-obstruction","No continuous labelled K3,3 embedding exists in the plane",continuous_k33_obstruction);

JORDAN_LAW("k33-rectilinear-realization","A continuous labelled K3,3 embedding supplies rectilinear walks with the same incidence",k33_rectilinear_realization);
