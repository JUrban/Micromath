#include <string.h>
#include "four-color.h"
#include "definitions/auxiliary.h"
#include "definitions/complex.h"
#include "definitions/functions.h"
#include "definitions/plane-topology.h"
#include "definitions/set-theory.h"
#include "definitions/universes.h"
#include "definitions/number-expressions.h"
#define GET(fn,name,arity,body) \
Symbol fn(DefinitionState *s) { \
  definition_require_universe(s); \
  static const DefinitionRecipe r={"definition.fourcolor." name ".v1",name,arity,0,body,NULL}; \
  return definition_require(s,&r); \
}

static Symbol plane_embedding(DefinitionState *s) {
  Operations o=operations(s);
  Symbol simple=require_simple_graph(s),inj=require_injective_function(s),fn=require_function(s),
         domain=require_function_domain(s),range=require_function_image(s),
         at=require_graph_apply(s),restriction=require_graph_restrict(s),
         complexes=require_complex_set(s),arc=require_plane_arc(s),trace=require_curve_image(s),
         meet=require_intersection(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *pos=P0(R(Y)),*curves=P1(R(Y));
  Symbol positions=E(AND(U(inj,pos),AND(EQ(U(domain,pos),V0),SUBSET(U(range,pos),R(complexes)))));
  Symbol family=E(AND(U(fn,curves),EQ(U(domain,curves),V1)));
  const DefinitionExpr *c=A(at,L(curves),B);
  Symbol arcs=E(AI(IN(B,L(V1)),AND(U(arc,c),
    EQ(A(upair,A(at,c,ZERO),A(at,c,ONE)),U(range,A(restriction,L(pos),B))))));
  /* A trace may not run through any unrelated vertex, including an isolated
   * vertex. Endpoint conditions alone do not enforce this. */
  const DefinitionExpr *e=P0(B),*v=P1(B);
  Symbol vertices=E(AI(AND(IN(e,L(V1)),IN(v,L(V0))),
    IMP(IN(A(at,L(pos),v),U(trace,A(at,L(curves),e))),IN(v,e))));
  const DefinitionExpr *d=P1(B),*left=U(trace,A(at,L(curves),e)),*right=U(trace,A(at,L(curves),d));
  Symbol contacts=E(AI(AND(AND(IN(e,L(V1)),IN(d,L(V1))),NOT(EQ(e,d))),
    SUBSET(A(meet,left,right),U(range,A(restriction,L(pos),A(meet,e,d))))));
  return E(AND(U(simple,R(X)),AND(R(positions),AND(R(family),
               AND(R(arcs),AND(R(vertices),R(contacts)))))));
}
GET(require_plane_graph_embedding,"planeGraphEmbeddingC",2,plane_embedding)
static Symbol planar_graph(DefinitionState *s) {
  Operations o=operations(s);Symbol embedding=require_plane_graph_embedding(s);
  return E(EX(A(embedding,L(R(X)),B)));
}
GET(require_planar_graph,"planarGraphC",1,planar_graph)
static Symbol finite_planar_graph(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite_graph(s),planar=require_planar_graph(s);
  return E(AND(U(finite,R(X)),U(planar,R(X))));
}
GET(require_finite_planar_graph,"finitePlanarGraphC",1,finite_planar_graph)
static Symbol four_color(DefinitionState *s) {
  Operations o=operations(s);Symbol planar=require_finite_planar_graph(s),color=require_four_coloring(s);
  return E(IMP(U(planar,R(X)),EX(A(color,L(R(X)),B))));
}
static Symbol four_color_embedded(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite_graph(s),embedding=require_plane_graph_embedding(s),color=require_four_coloring(s);
  return E(IMP(AND(U(finite,R(X)),A(embedding,R(X),R(Y))),EX(A(color,L(R(X)),B))));
}
static const DefinitionChallenge catalogue[]={
  {"four-color","Every finite simple planar graph has a proper coloring with four colors",
   {"challenge.fourcolor.four-color.v1",NULL,1,0,four_color,NULL}},
  {"four-color-embedded","Four-color a finite simple graph with a supplied plane embedding",
   {"challenge.fourcolor.four-color-embedded.v1",NULL,2,0,four_color_embedded,NULL}}
};
const DefinitionChallenge *four_color_challenges(size_t *n) {
  *n=sizeof(catalogue)/sizeof(*catalogue);return catalogue;
}
const DefinitionChallenge *four_color_challenge(const char *name) {
  size_t n;const DefinitionChallenge *c=four_color_challenges(&n);
  for(size_t i=0;i<n;++i)if(!strcmp(name,c[i].name))return c+i;
  return NULL;
}
