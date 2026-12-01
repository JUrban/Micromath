#include "internal.h"
#include "decoded.h"
#include "interpreters.h"

static Symbol ring(DefinitionState*s) {
  Operations o=operations(s);Symbol list=require_to_list(s),len=require_list_length(s),
    at=require_graph_apply(s),graph=require_function_graph(s);
  const DefinitionExpr *groups=U(list,P0(V1));
  return E(A(graph,U(len,groups),PAIR(ONE,P0(A(at,L(groups),B)))));
}
GET(require_diagram_code_ring,"diagramCodeRing",1,ring)
static Symbol vertices(DefinitionState*s) {
  Operations o=operations(s);Symbol list=require_to_list(s),range=require_function_image(s),
    image=definition_symbol(s,"set.Image"),un=definition_symbol(s,"set.Union2"),ring=require_diagram_code_ring(s);
  const DefinitionExpr *inside=U(range,U(list,P1(V1)));
  return E(A(un,A(image,inside,PAIR(ZERO,B)),U(range,U(ring,R(X)))));
}
GET(require_diagram_code_vertices,"diagramCodeVertices",1,vertices)
static Symbol interior_edges(DefinitionState*s) {
  Operations o=operations(s);Symbol list=require_to_list(s),range=require_function_image(s),
    image=definition_symbol(s,"set.Image"),upair=definition_symbol(s,"set.Upair");
  return E(A(image,U(range,U(list,V0)),A(upair,PAIR(ZERO,P0(B)),PAIR(ZERO,P1(B)))));
}
GET(require_diagram_code_interior_edges,"diagramCodeInteriorEdges",1,interior_edges)
static Symbol cross_edges(DefinitionState*s) {
  Operations o=operations(s);Symbol list=require_to_list(s),range=require_function_image(s),
    image=definition_symbol(s,"set.Image"),un=definition_symbol(s,"set.Iunion"),upair=definition_symbol(s,"set.Upair");
  return E(A(un,U(range,U(list,P0(V1))),
    A(image,U(range,U(list,P1(B))),A(upair,PAIR(ONE,P0(L(B))),PAIR(ZERO,B)))));
}
GET(require_diagram_code_cross_edges,"diagramCodeCrossEdges",1,cross_edges)
static Symbol boundary_edges(DefinitionState*s) {
  Operations o=operations(s);Symbol ring=require_diagram_code_ring(s),len=require_list_length(s),
    at=require_graph_apply(s),image=definition_symbol(s,"set.Image"),succ=require_natural_successor(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *r=U(ring,R(X)),*n=U(len,r),*j=ITE(EQ(U(succ,B),L(n)),ZERO,U(succ,B));
  return E(A(image,n,A(upair,A(at,L(r),B),A(at,L(r),j))));
}
GET(require_diagram_code_boundary_edges,"diagramCodeBoundaryEdges",1,boundary_edges)
static Symbol graph(DefinitionState*s) {
  Operations o=operations(s);Symbol vertices=require_diagram_code_vertices(s),inside=require_diagram_code_interior_edges(s),
    cross=require_diagram_code_cross_edges(s),boundary=require_diagram_code_boundary_edges(s),un=definition_symbol(s,"set.Union2");
  return E(PAIR(U(vertices,R(X)),A(un,U(inside,R(X)),A(un,U(cross,R(X)),U(boundary,R(X))))));
}
GET(require_diagram_code_graph,"diagramCodeGraph",1,graph)
static Symbol decode(DefinitionState*s) {
  Operations o=operations(s);Symbol graph=require_diagram_code_graph(s),ring=require_diagram_code_ring(s);
  return E(PAIR(U(graph,R(X)),U(ring,R(X))));
}
GET(require_diagram_decode,"diagramDecode",1,decode)
static Symbol valid(DefinitionState*s) {
  Operations o=operations(s);Symbol graph=require_diagram_code_graph(s),simple=require_simple_graph(s),
    ring=require_diagram_code_ring(s),inj=require_injective_function(s),len=require_list_length(s),two=definition_symbol(s,"set.Two");
  const DefinitionExpr *r=U(ring,R(X));
  /* Finiteness is structural: only images/unions of finite lists occur. */
  return E(AND(U(simple,U(graph,R(X))),AND(U(inj,r),IN(R(two),U(len,r)))));
}
GET(require_diagram_code_valid,"diagramCodeValid",1,valid)
static Symbol color(DefinitionState*s) {
  Operations o=operations(s);Symbol bit=require_diagram_bit_at(s),two=definition_symbol(s,"set.Two"),succ=require_successor(s);
  Symbol three=E(U(succ,R(two)));
  const DefinitionExpr *lo=A(bit,V0,R(Y)),*hi=A(bit,V1,R(Y));
  return E(ITE(hi,ITE(lo,R(three),R(two)),ITE(lo,ONE,ZERO)));
}
GET(require_diagram_code_color,"diagramCodeColor",2,color)
static Symbol boundary(DefinitionState*s) {
  Operations o=operations(s);Symbol list=require_to_list(s),len=require_list_length(s),at=require_graph_apply(s),
    graph=require_function_graph(s),color=require_diagram_code_color(s);
  const DefinitionExpr *groups=U(list,P0(V1));
  return E(A(graph,U(len,groups),A(color,P0(A(at,L(groups),B)),L(R(Y)))));
}
GET(require_diagram_code_boundary,"diagramCodeBoundary",2,boundary)
static Symbol coloring(DefinitionState*s) {
  Operations o=operations(s);Symbol vertices=require_diagram_code_vertices(s),graph=require_function_graph(s),color=require_diagram_code_color(s);
  return E(A(graph,U(vertices,R(X)),A(color,P1(B),ITE(P0(B),L(P1(R(Y))),L(P0(R(Y)))))));
}
GET(require_diagram_code_coloring,"diagramCodeColoring",2,coloring)
/* Use a boundary word directly. Ring injectivity supplies its inverse index;
 * this never tries to realize independent colors through overlapping bit paths.
 * X=code, Y=(support,(interior bits,boundary word)). */
static Symbol word_coloring(DefinitionState*s){
 Operations o=operations(s);Symbol vertices=require_diagram_code_vertices(s),ring=require_diagram_code_ring(s),inverse=require_inverse(s),
  graph=require_function_graph(s),at=require_graph_apply(s),color=require_to_four_color(s),supported=require_diagram_support_color(s);
 const DefinitionExpr*index=A(at,U(inverse,L(U(ring,R(X)))),B),
  *boundary=A(at,L(P1(P1(R(Y)))),index),
  *inside=A(supported,P1(B),PAIR(L(P0(R(Y))),L(P0(P1(R(Y))))));
 return E(A(graph,U(vertices,R(X)),U(color,ITE(P0(B),boundary,inside))));
}
GET(require_diagram_word_coloring,"diagramWordColoring",2,word_coloring)
static Symbol good(DefinitionState*s) {
  Operations o=operations(s);Symbol valid=require_diagram_code_valid(s),decode=require_diagram_decode(s),
    ring=require_diagram_code_ring(s),len=require_list_length(s),space=require_trace_space(s),good=require_diagram_good_at_trace(s);
  return E(IMP(AND(U(valid,R(X)),IN(R(Y),U(space,U(len,U(ring,R(X)))))),A(good,U(decode,R(X)),R(Y))));
}
GET(require_diagram_code_good,"diagramCodeGood",2,good)
static Symbol model_good(DefinitionState*s) {
  Operations o=operations(s);Symbol seed=require_diagram_seed_evaluation(s),good=require_diagram_code_good(s);
  return E(OR(A(seed,V1,PAIR(V0,PAIR(ZERO,R(Y)))),A(good,V0,R(Y))));
}
GET(require_diagram_model_good,"diagramModelGood",2,model_good)
static Symbol boundary_rounded(DefinitionState*s) {
  Operations o=operations(s);Symbol list=require_to_list(s),range=require_function_image(s),bit=require_diagram_bit_at(s),round=definition_symbol(s,"ite.RoundBool");
  const DefinitionExpr *vertex=P0(B),*lo=A(bit,P0(vertex),L(R(Y))),*hi=A(bit,P1(vertex),L(R(Y)));
  return E(AI(IN(B,L(U(range,U(list,P0(V1))))),AND(EQ(lo,U(round,lo)),EQ(hi,U(round,hi)))));
}
GET(require_diagram_boundary_rounded,"diagramBoundaryRounded",2,boundary_rounded)
static Symbol bad(DefinitionState*s) {
  Operations o=operations(s);Symbol valid=require_diagram_code_valid(s),rounded=require_diagram_boundary_rounded(s),
    boundary=require_diagram_code_boundary(s),trace=require_color_trace(s),len=require_list_length(s),
    space=require_trace_space(s),good=require_diagram_code_good(s);
  const DefinitionExpr *word=A(boundary,R(X),R(Y)),*t=U(trace,word);
  return E(AND(U(valid,R(X)),AND(A(rounded,R(X),R(Y)),
    AND(IN(t,U(space,U(len,word))),NOT(A(good,R(X),t))))));
}
GET(require_diagram_code_bad,"diagramCodeBad",2,bad)

/* Read the two Boolean observations on a deciding support. No reconstruction
 * of path data is assumed: descriptors may overlap or contain one another. */
static Symbol support_color(DefinitionState*s) {
 Operations o=operations(s);Symbol bit=require_diagram_bit_at(s),two=definition_symbol(s,"set.Two"),succ=require_successor(s);
 Symbol three=E(U(succ,R(two)));
 const DefinitionExpr *mask=P0(R(Y)),*bits=P1(R(Y)),
   *lo=EQ(AND(mask,A(bit,V0,bits)),mask),*hi=EQ(AND(mask,A(bit,V1,bits)),mask);
 return E(ITE(hi,ITE(lo,R(three),R(two)),ITE(lo,ONE,ZERO)));
}
GET(require_diagram_support_color,"diagramSupportColor",2,support_color)

/* All input bit values read by actual vertices of the decoded graph. */
static Symbol support_values(DefinitionState*s){
 Operations o=operations(s);Symbol vertices=require_diagram_code_vertices(s),bit=require_diagram_bit_at(s),image=definition_symbol(s,"set.Image"),un=definition_symbol(s,"set.Union2");
 const DefinitionExpr *data=ITE(P0(B),L(P1(R(Y))),L(P0(R(Y))));
 return E(A(un,A(image,U(vertices,R(X)),A(bit,P0(P1(B)),data)),A(image,U(vertices,R(X)),A(bit,P1(P1(B)),data))));
}
GET(require_diagram_support_values,"diagramSupportValues",2,support_values)

/* Actual graph function, not a tuple realizing independent path assignments.
 * X is code and Y=(support,(interior bits,boundary bits)). */
static Symbol supported_coloring(DefinitionState*s){
 Operations o=operations(s);Symbol vertices=require_diagram_code_vertices(s),graph=require_function_graph(s),color=require_diagram_support_color(s);
 const DefinitionExpr *mask=P0(R(Y)),*inside=P0(P1(R(Y))),*boundary=P1(P1(R(Y))),*data=ITE(P0(B),L(boundary),L(inside));
 return E(A(graph,U(vertices,R(X)),A(color,P1(B),PAIR(L(mask),data))));
}
GET(require_diagram_support_coloring,"diagramSupportColoring",2,supported_coloring)
