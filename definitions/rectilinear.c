#include "rectilinear.h"
#include "arithmetic.h"
#include "plane-topology.h"
#include "complex.h"
#include "functions.h"
#include "lists.h"
#include "set-theory.h"
#include "auxiliary.h"
#include "universes.h"
#include "number-expressions.h"
#define GET(fn,name,arity,body) \
Symbol fn(DefinitionState *s) { \
  definition_require_universe(s); \
  static const DefinitionRecipe r={"definition.rectilinear." name ".v2",name,arity,0,body,NULL}; \
  return definition_require(s,&r); \
}
static Symbol axis_aligned(DefinitionState *s) {
  Operations o=operations(s);Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s);
  return E(OR(EQ(R(re),U(re,R(Y))),EQ(R(im),U(im,R(Y)))));
}
GET(require_axis_aligned,"axisAlignedC",2,axis_aligned)
static Symbol axis_curve(DefinitionState *s) {
  Operations o=operations(s);Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),vertical=require_vertical_segment(s),horizontal=require_horizontal_segment(s);
  return E(ITE(EQ(R(re),U(re,R(Y))),A(vertical,PAIR(R(im),U(im,R(Y))),R(re)),A(horizontal,PAIR(R(re),U(re,R(Y))),R(im))));
}
GET(require_axis_curve,"axisCurveC",2,axis_curve)
static Symbol axis_trace(DefinitionState *s) {
  Symbol curve=require_axis_curve(s),image=require_curve_image(s);
  return E(U(image,A(curve,R(X),R(Y))));
}
GET(require_axis_trace,"axisTraceC",2,axis_trace)
/* The walk is the vertex list itself. Union is natural predecessor, so this
 * count is zero both for a singleton and for the invalid empty vertex list. */
static Symbol walk_count(DefinitionState *s) {
  Symbol len=require_list_length(s),join=definition_symbol(s,"set.Bigunion");
  return E(U(join,U(len,R(X))));
}
GET(require_walk_count,"walkLength",1,walk_count)
static Symbol rectilinear_walk(DefinitionState *s) {
  Operations o=operations(s);Symbol list=require_is_list(s),len=require_list_length(s),count=require_walk_count(s),next=require_natural_successor(s),range=require_function_image(s),complexes=require_complex_set(s),apply=require_graph_apply(s),aligned=require_axis_aligned(s);
  const DefinitionExpr *edge=AI(IN(B,L(U(count,R(X)))),A(aligned,A(apply,L(R(X)),B),A(apply,L(R(X)),U(next,B))));
  return E(AND(U(list,R(X)),AND(NOT(EQ(U(len,R(X)),ZERO)),AND(SUBSET(U(range,R(X)),R(complexes)),edge))));
}
GET(require_rectilinear_walk,"rectilinearWalkC",1,rectilinear_walk)
static Symbol walk_start(DefinitionState *s) {
  Symbol apply=require_graph_apply(s);
  Operations o=operations(s);
  return E(A(apply,R(X),ZERO));
}
GET(require_walk_start,"walkStartC",1,walk_start)
static Symbol walk_end(DefinitionState *s) {
  Symbol apply=require_graph_apply(s),count=require_walk_count(s),to=require_to_nat(s);
  return E(A(apply,R(X),U(to,U(count,R(X)))));
}
GET(require_walk_end,"walkEndC",1,walk_end)
static Symbol walk_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol start=require_walk_start(s),to=require_to_nat(s),next=require_natural_successor(s),apply=require_graph_apply(s),trace=require_axis_trace(s),join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton"),iunion=definition_symbol(s,"set.Iunion");
  const DefinitionExpr *n=U(to,U(require_walk_count(s),R(X))),*f=R(X),*edges=A(iunion,n,A(trace,A(apply,L(f),B),A(apply,L(f),U(next,B))));
  return E(A(join,U(single,R(start)),edges));
}
GET(require_walk_trace,"walkTraceC",1,walk_trace)
static Symbol walk_arc(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),apply=require_graph_apply(s),start=require_walk_start(s),end=require_walk_end(s),trace=require_walk_trace(s),image=require_curve_image(s);
  return E(AND(U(arc,R(X)),AND(AND(EQ(A(apply,R(X),ZERO),U(start,R(Y))),EQ(A(apply,R(X),ONE),U(end,R(Y)))),EQ(U(image,R(X)),U(trace,R(Y))))));
}
GET(require_walk_arc,"walkArcC",2,walk_arc)
static Symbol walk_in(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_rectilinear_walk(s),trace=require_walk_trace(s);
  return E(AND(U(walk,R(X)),SUBSET(U(trace,R(X)),R(Y))));
}
GET(require_walk_in,"walkInC",2,walk_in)
static Symbol rectilinear_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_walk_in(s),start=require_walk_start(s),end=require_walk_end(s);
  return E(EA(A(walk,B,L(R(Y))),AND(EQ(U(start,B),L(P0(R(X)))),EQ(U(end,B),L(P1(R(X)))))));
}
GET(require_rectilinear_joined,"rectilinearJoinedC",2,rectilinear_joined)
static Symbol zero_walk(DefinitionState *s) {
  Symbol single=require_list_singleton(s),to=require_to_cpx(s);
  return E(U(single,U(to,R(X))));
}
GET(require_zero_walk,"zeroWalkC",1,zero_walk)
static Symbol edge_walk(DefinitionState *s) {
  Symbol zero=require_zero_walk(s),append=require_append_walk(s);
  return E(A(append,U(zero,R(X)),R(Y)));
}
GET(require_edge_walk,"edgeWalkC",2,edge_walk)
static Symbol append_walk(DefinitionState *s) {
  Symbol to=require_to_cpx(s),snoc=require_list_snoc(s);
  return E(A(snoc,R(X),U(to,R(Y))));
}
GET(require_append_walk,"appendWalkC",2,append_walk)
static Symbol rectilinear_component(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),joined=require_rectilinear_joined(s);
  return E(SELECT(R(Y),A(joined,PAIR(L(R(X)),B),L(R(Y)))));
}
GET(require_rectilinear_component,"rectilinearComponentC",2,rectilinear_component)

/* Y binds a pair of successive vertices. Preserve that pair slot while
   crossing the index binder; it is not an ordinary lifted value. */
static Symbol walk_edges(DefinitionState *s) {
  Operations o=operations(s);Symbol apply=require_graph_apply(s),next=require_natural_successor(s),keep=require_ctx_keep(s);
  Symbol let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *f=L(R(X)),*pair=PAIR(A(apply,f,B),A(apply,f,U(next,B)));
  return E(AI(IN(B,L(U(require_walk_count(s),R(X)))),A(let,pair,A(comp,R(Y),U(keep,R(tail))))));
}
Symbol require_walk_edges(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.rectilinear.walkEdges.v2","walkEdges",2,2,walk_edges,NULL};
  return definition_require(s,&r);
}

/* Map the vertex values; the mapping body keeps its own bound value while
   crossing the vertex-index binder. No geometric property is asserted here. */
static Symbol map_walk(DefinitionState *s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),next=require_natural_successor(s),apply=require_graph_apply(s),keep=require_ctx_keep(s);
  Symbol let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *body=A(let,A(apply,L(R(X)),B),A(comp,R(Y),U(keep,R(tail))));
  return E(A(graph,U(next,U(require_walk_count(s),R(X))),body));
}
Symbol require_map_walk(DefinitionState *s) {
  definition_require_universe(s);
  static const DefinitionRecipe r={"definition.rectilinear.mapWalk.v2","mapWalk",2,2,map_walk,NULL};
  return definition_require(s,&r);
}

static Symbol coordinate_walk_embedding(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol map=require_map_walk(s),pair=require_complex_pair(s);
  return E(A(map,R(X),A(pair,vertical?L(R(Y)):B,vertical?B:L(R(Y)))));
}
static Symbol horizontal_walk(DefinitionState *s){return coordinate_walk_embedding(s,false);}
static Symbol vertical_walk(DefinitionState *s){return coordinate_walk_embedding(s,true);}
GET(require_horizontal_walk,"horizontalWalkC",2,horizontal_walk)
GET(require_vertical_walk,"verticalWalkC",2,vertical_walk)

/* Reverse the finite vertex index. Validity is proved separately. */
static Symbol reverse_walk(DefinitionState *s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),next=require_natural_successor(s),apply=require_graph_apply(s),sub=require_integer_sub(s);
  return E(A(graph,U(next,U(require_walk_count(s),R(X))),A(apply,L(R(X)),A(sub,L(U(require_walk_count(s),R(X))),B))));
}
GET(require_reverse_walk,"reverseWalk",1,reverse_walk)

/* The right graph supplies the shared vertex at the join. */
static Symbol concat_walk(DefinitionState *s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),next=require_natural_successor(s),to=require_to_nat(s),apply=require_graph_apply(s),add=require_integer_add(s),sub=require_integer_sub(s);
  const DefinitionExpr *n=U(to,U(require_walk_count(s),R(X))),*m=U(to,U(require_walk_count(s),R(Y))),*total=A(add,n,m);
  const DefinitionExpr *body=ITE(IN(B,L(n)),A(apply,L(R(X)),B),A(apply,L(R(Y)),A(sub,B,L(n))));
  return E(A(graph,U(next,total),body));
}
GET(require_concat_walk,"concatWalk",2,concat_walk)

/* Y=(offset,count); validity requires the selected interval to fit X. */
static Symbol slice_walk(DefinitionState *s) {
  Operations o=operations(s);Symbol to=require_to_nat(s),next=require_natural_successor(s),graph=require_function_graph(s),apply=require_graph_apply(s),add=require_integer_add(s);
  const DefinitionExpr *offset=U(to,P0(R(Y))),*count=U(to,P1(R(Y)));
  return E(A(graph,U(next,count),A(apply,L(R(X)),A(add,L(offset),B))));
}
GET(require_slice_walk,"sliceWalk",2,slice_walk)

/* Delete the vertex interval between indices Y0 and Y1. */
static Symbol erase_walk_loop(DefinitionState *s) {
  Operations o=operations(s);Symbol slice=require_slice_walk(s),concat=require_concat_walk(s),sub=require_integer_sub(s);
  const DefinitionExpr *i=P0(R(Y)),*j=P1(R(Y)),*n=U(require_walk_count(s),R(X));
  return E(A(concat,A(slice,R(X),PAIR(ZERO,i)),A(slice,R(X),PAIR(j,A(sub,n,j)))));
}
GET(require_erase_walk_loop,"eraseWalkLoop",2,erase_walk_loop)

/* Ordered index pairs avoid a separate symmetry case in the loop argument. */
static Symbol vertex_simple_walk(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),succ=require_successor(s),apply=require_graph_apply(s);
  const DefinitionExpr *i=P0(B),*j=P1(B),*graph=L(R(X));
  return E(AND(U(valid,R(X)),AI(AND(IN(j,L(U(succ,U(require_walk_count(s),R(X))))),IN(i,j)),NOT(EQ(A(apply,graph,i),A(apply,graph,j))))));
}
GET(require_vertex_simple_walk,"vertexSimpleWalkC",1,vertex_simple_walk)
