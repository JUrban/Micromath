#include "graphs.h"
#include "cardinals.h"
#include "functions.h"
#include "set-theory.h"
#include "number-expressions.h"
#define GET(fn,name,arity,body) \
Symbol fn(DefinitionState *s) { \
  static const DefinitionRecipe r={"definition.graph." name ".v1",name,arity,0,body,NULL}; \
  return definition_require(s,&r); \
}

static Symbol edge_on(DefinitionState *s) {
  Operations o=operations(s);Symbol upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *u=P0(B),*v=P1(B);
  return E(EA(AND(IN(u,L(R(Y))),IN(v,L(R(Y)))),
              AND(NOT(EQ(u,v)),EQ(L(R(X)),A(upair,u,v)))));
}
GET(require_graph_edge_on,"graphEdgeOn",2,edge_on)
static Symbol simple_graph(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_graph_edge_on(s);
  return E(AI(IN(B,L(V1)),A(edge,B,L(V0))));
}
GET(require_simple_graph,"simpleGraph",1,simple_graph)
static Symbol finite_graph(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_simple_graph(s),finite=require_finite(s);
  return E(AND(U(simple,R(X)),U(finite,V0)));
}
GET(require_finite_graph,"finiteGraph",1,finite_graph)
static Symbol relabel(DefinitionState *s) {
  Operations o=operations(s);Symbol image=definition_symbol(s,"set.Image"),at=require_graph_apply(s);
  return E(PAIR(A(image,V0,A(at,L(R(Y)),B)),
                A(image,V1,A(image,B,A(at,L(L(R(Y))),B)))));
}
GET(require_graph_relabel,"graphRelabel",2,relabel)
static Symbol four_colors(DefinitionState *s) {
  Symbol successor=require_successor(s),two=definition_symbol(s,"set.Two");
  return E(U(successor,U(successor,R(two))));
}
Symbol require_four_colors(DefinitionState *s) {
  /* Keep the established ordinal term used by the finite color certificates. */
  static const DefinitionRecipe r={
    "definition.graph.fourColors.v1",NULL,0,0,four_colors,NULL
  };
  return definition_require(s,&r);
}
static Symbol coloring(DefinitionState *s, const DefinitionExpr *colors,
                       const DefinitionExpr *assignment) {
  Operations o=operations(s);
  Symbol simple=require_simple_graph(s),fn=require_function(s),domain=require_function_domain(s),
         range=require_function_image(s),at=require_graph_apply(s),
         upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *u=P0(B),*v=P1(B),*c=L(assignment);
  Symbol proper=E(AI(IN(A(upair,u,v),L(V1)),NOT(EQ(A(at,c,u),A(at,c,v)))));
  return E(AND(U(simple,R(X)),AND(U(fn,assignment),
    AND(EQ(U(domain,assignment),V0),AND(SUBSET(U(range,assignment),colors),R(proper))))));
}
static Symbol four_coloring(DefinitionState *s) {
  Symbol colors=require_four_colors(s);
  return coloring(s,R(colors),R(Y));
}
GET(require_four_coloring,"fourColoring",2,four_coloring)
static Symbol graph_coloring(DefinitionState *s) {
  Operations o=operations(s);
  return coloring(s,P0(R(Y)),P1(R(Y)));
}
GET(require_graph_coloring,"graphColoring",2,graph_coloring)
static Symbol chromatic_number(DefinitionState *s) {
  Operations o=operations(s);
  Symbol ordinal=require_ordinal(s),minimum=require_membership_minimum(s),
         color=require_graph_coloring(s);
  return E(U(minimum,AND(U(ordinal,B),EX(A(color,L(L(R(X))),PAIR(L(B),B))))));
}
GET(require_chromatic_number,"chromaticNumber",1,chromatic_number)
