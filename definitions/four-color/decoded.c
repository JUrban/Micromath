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
static GET(require_code_vertices,"diagramCodeVertices",1,vertices)
static Symbol interior_edges(DefinitionState*s) {
  Operations o=operations(s);Symbol list=require_to_list(s),range=require_function_image(s),
    image=definition_symbol(s,"set.Image"),upair=definition_symbol(s,"set.Upair");
  return E(A(image,U(range,U(list,V0)),A(upair,PAIR(ZERO,P0(B)),PAIR(ZERO,P1(B)))));
}
static GET(require_code_interior_edges,"diagramCodeInteriorEdges",1,interior_edges)
static Symbol cross_edges(DefinitionState*s) {
  Operations o=operations(s);Symbol list=require_to_list(s),range=require_function_image(s),
    image=definition_symbol(s,"set.Image"),un=definition_symbol(s,"set.Iunion"),upair=definition_symbol(s,"set.Upair");
  return E(A(un,U(range,U(list,P0(V1))),
    A(image,U(range,U(list,P1(B))),A(upair,PAIR(ONE,P0(L(B))),PAIR(ZERO,B)))));
}
static GET(require_code_cross_edges,"diagramCodeCrossEdges",1,cross_edges)
static Symbol boundary_edges(DefinitionState*s) {
  Operations o=operations(s);Symbol ring=require_diagram_code_ring(s),len=require_list_length(s),
    at=require_graph_apply(s),image=definition_symbol(s,"set.Image"),succ=require_natural_successor(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *r=U(ring,R(X)),*n=U(len,r),*j=ITE(EQ(U(succ,B),L(n)),ZERO,U(succ,B));
  return E(A(image,n,A(upair,A(at,L(r),B),A(at,L(r),j))));
}
static GET(require_code_boundary_edges,"diagramCodeBoundaryEdges",1,boundary_edges)
static Symbol graph(DefinitionState*s) {
  Operations o=operations(s);Symbol vertices=require_code_vertices(s),inside=require_code_interior_edges(s),
    cross=require_code_cross_edges(s),boundary=require_code_boundary_edges(s),un=definition_symbol(s,"set.Union2");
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
  Operations o=operations(s);Symbol vertices=require_code_vertices(s),graph=require_function_graph(s),color=require_diagram_code_color(s);
  return E(A(graph,U(vertices,R(X)),A(color,P1(B),ITE(P0(B),L(P1(R(Y))),L(P0(R(Y)))))));
}
GET(require_diagram_code_coloring,"diagramCodeColoring",2,coloring)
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
static GET(require_boundary_rounded,"diagramBoundaryRounded",2,boundary_rounded)
static Symbol bad(DefinitionState*s) {
  Operations o=operations(s);Symbol valid=require_diagram_code_valid(s),rounded=require_boundary_rounded(s),
    boundary=require_diagram_code_boundary(s),trace=require_color_trace(s),len=require_list_length(s),
    space=require_trace_space(s),good=require_diagram_code_good(s);
  const DefinitionExpr *word=A(boundary,R(X),R(Y)),*t=U(trace,word);
  return E(AND(U(valid,R(X)),AND(A(rounded,R(X),R(Y)),
    AND(IN(t,U(space,U(len,word))),NOT(A(good,R(X),t))))));
}
GET(require_diagram_code_bad,"diagramCodeBad",2,bad)
