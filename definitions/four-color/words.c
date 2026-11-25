#include "internal.h"
static Symbol color(DefinitionState *s) {
  Operations o=operations(s);Symbol four=require_four_colors(s);
  return E(ITE(IN(R(X),R(four)),R(X),ZERO));
}
GET(require_to_four_color,"toColor",1,color)
static Symbol color_xor(DefinitionState *s) {
  Operations o=operations(s);Symbol color=require_to_four_color(s),succ=require_successor(s),two=definition_symbol(s,"set.Two"),bx=require_xor(s);
  Symbol three=E(U(succ,R(two)));
  const DefinitionExpr *a=U(color,R(X)),*b=U(color,R(Y));
  const DefinitionExpr *lo=A(bx,OR(EQ(a,ONE),EQ(a,R(three))),OR(EQ(b,ONE),EQ(b,R(three))));
  const DefinitionExpr *hi=A(bx,OR(EQ(a,R(two)),EQ(a,R(three))),OR(EQ(b,R(two)),EQ(b,R(three))));
  return E(ITE(hi,ITE(lo,R(three),R(two)),ITE(lo,ONE,ZERO)));
}
GET(require_four_color_xor,"colorXor",2,color_xor)
static Symbol word(DefinitionState *s) {
  Operations o=operations(s);Symbol list=require_is_list(s),image=require_function_image(s),four=require_four_colors(s);
  return E(AND(U(list,R(X)),SUBSET(U(image,R(X)),R(four))));
}
GET(require_is_color_word,"isColorWord",1,word)
static Symbol to_word(DefinitionState *s) {
  Operations o=operations(s);Symbol w=require_is_color_word(s);
  return E(ITE(U(w,R(X)),R(X),ZERO));
}
GET(require_to_color_word,"toColorWord",1,to_word)
static Symbol words(DefinitionState *s) {
  Operations o=operations(s);Symbol n=require_to_nat(s),four=require_four_colors(s),product=definition_symbol(s,"set.CartProd"),power=definition_symbol(s,"set.Powerset"),select=require_select(s),fn=require_function(s),dom=require_function_domain(s);
  return E(A(select,U(power,A(product,U(n,R(X)),R(four))),AND(U(fn,B),EQ(U(dom,B),L(U(n,R(X)))))));
}
GET(require_color_words,"colorWords",1,words)
static Symbol trace(DefinitionState *s) {
  Operations o=operations(s);Symbol w=require_to_color_word(s),len=require_list_length(s),graph=require_function_graph(s),at=require_graph_apply(s),succ=require_natural_successor(s),xor=require_four_color_xor(s);
  const DefinitionExpr *v=U(w,R(X)),*n=U(len,v),*j=ITE(EQ(U(succ,B),L(n)),ZERO,U(succ,B));
  return E(A(graph,n,A(xor,A(at,L(v),B),A(at,L(v),j))));
}
GET(require_color_trace,"colorTrace",1,trace)
static Symbol nonzero(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),four=require_four_colors(s);
  return E(A(select,R(four),NOT(EQ(B,ZERO))));
}
GET(require_nonzero_colors,"nonzeroColors",0,nonzero)
static Symbol trace_space(DefinitionState *s) {
  Operations o=operations(s);Symbol ws=require_color_words(s),image=definition_symbol(s,"set.Image"),trace=require_color_trace(s),select=require_select(s),range=require_function_image(s),nz=require_nonzero_colors(s);
  return E(A(select,A(image,U(ws,R(X)),U(trace,B)),SUBSET(U(range,B),R(nz))));
}
GET(require_trace_space,"traceSpace",1,trace_space)
static Symbol to_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol space=require_trace_space(s),len=require_list_length(s);
  return E(ITE(IN(R(X),U(space,U(len,R(X)))),R(X),ZERO));
}
GET(require_to_trace,"toTrace",1,to_trace)
static Symbol direction(DefinitionState *s) {
  Operations o=operations(s);Symbol nz=require_nonzero_colors(s);
  return E(ITE(IN(R(X),R(nz)),R(X),ONE));
}
static GET(require_kempe_direction_private,"toKempeDirection",1,direction)
static Symbol active(DefinitionState *s) {
  Operations o=operations(s);Symbol trace=require_to_trace(s),dir=require_kempe_direction_private(s),len=require_list_length(s),at=require_graph_apply(s),select=require_select(s);
  return E(A(select,U(len,U(trace,R(X))),NOT(EQ(A(at,L(U(trace,R(X))),B),L(U(dir,R(Y)))))));
}
GET(require_trace_active,"traceActive",2,active)
static Symbol flip(DefinitionState *s) {
  Operations o=operations(s);Symbol trace=require_to_trace(s),dir=require_kempe_direction_private(s),active=require_trace_active(s),len=require_list_length(s),at=require_graph_apply(s),graph=require_function_graph(s),meet=require_intersection(s),card=require_nat_cardinality(s),xor=require_four_color_xor(s);
  const DefinitionExpr *t=U(trace,R(X)),*d=U(dir,P0(R(Y))),*ports=A(active,t,d),*v=A(at,L(t),B);
  const DefinitionExpr *rank=U(card,A(meet,L(ports),B));
  return E(A(graph,U(len,t),ITE(AND(IN(B,L(ports)),IN(rank,L(P1(R(Y))))),A(xor,v,L(d)),v)));
}
GET(require_trace_flip,"traceFlip",2,flip)
static Symbol palette(DefinitionState *s) {
  Operations o=operations(s);Symbol perm=require_permutation_on(s),four=require_four_colors(s),graph=require_function_graph(s);
  return E(ITE(A(perm,R(four),R(X)),R(X),A(graph,R(four),B)));
}
static GET(require_color_palette_private,"toColorPalette",1,palette)
static Symbol trace_palette(DefinitionState *s) {
  Operations o=operations(s);Symbol trace=require_to_trace(s),pal=require_color_palette_private(s),len=require_list_length(s),graph=require_function_graph(s),at=require_graph_apply(s),xor=require_four_color_xor(s);
  const DefinitionExpr *t=U(trace,R(X)),*p=U(pal,R(Y));
  return E(A(graph,U(len,t),A(xor,A(at,L(p),ZERO),A(at,L(p),A(at,L(t),B)))));
}
GET(require_trace_palette,"tracePalette",2,trace_palette)
/* Carrier-level form keeps original port labels for recursive intervals.
 * Finiteness and linear order are supplied by consumers when needed. */
static Symbol matching_body(DefinitionState *s,const DefinitionExpr *carrier) {
  Operations o=operations(s);Symbol perm=require_permutation_on(s),at=require_graph_apply(s);
  const DefinitionExpr *i=P0(B),*j=P1(B),*mi=A(at,L(R(Y)),i),*mj=A(at,L(R(Y)),j);
  Symbol involution=E(AI(IN(B,L(carrier)),AND(NOT(EQ(A(at,L(R(Y)),B),B)),EQ(A(at,L(R(Y)),A(at,L(R(Y)),B)),B))));
  Symbol noncross=E(AI(AND(IN(i,L(carrier)),IN(j,L(carrier))),NOT(AND(IN(i,j),AND(IN(j,mi),IN(mi,mj))))));
  return E(AND(A(perm,carrier,R(Y)),AND(R(involution),R(noncross))));
}
static Symbol matching(DefinitionState *s) {
  Symbol n=require_to_nat(s);return matching_body(s,U(n,R(X)));
}
GET(require_noncrossing_matching,"noncrossingMatching",2,matching)
static Symbol matching_on(DefinitionState *s) {return matching_body(s,R(X));}
GET(require_noncrossing_matching_on,"noncrossingMatchingOn",2,matching_on)
static Symbol selection(DefinitionState *s) {
  Operations o=operations(s);Symbol dom=require_function_domain(s),at=require_graph_apply(s);
  return E(AI(IN(B,L(U(dom,R(X)))),EQ(IN(B,L(R(Y))),IN(A(at,L(R(X)),B),L(R(Y))))));
}
GET(require_matching_selection,"matchingSelection",2,selection)
static Symbol cover(DefinitionState *s) {
  Operations o=operations(s);Symbol matching=require_noncrossing_matching(s),selection=require_matching_selection(s);
  /* noncrossingMatching already normalizes the port count. */
  return E(AI(A(matching,L(R(X)),B),EA(IN(B,L(L(R(Y)))),A(selection,L(B),B))));
}
GET(require_matching_cover,"matchingCover",2,cover)
static Symbol kempe_closed(DefinitionState *s) {
  Operations o=operations(s);Symbol space=require_trace_space(s),four=require_four_colors(s),pal=require_permutation_on(s),rename=require_trace_palette(s),nz=require_nonzero_colors(s),active=require_trace_active(s),card=require_nat_cardinality(s),matching=require_noncrossing_matching(s),selection=require_matching_selection(s),flip=require_trace_flip(s);
  /* All same-kind blocks use a single paired quantifier. */
  const DefinitionExpr *word=P0(B),*p=P1(B);
  Symbol palettes=E(AI(AND(IN(word,L(R(Y))),A(pal,R(four),p)),IN(A(rename,word,p),L(R(Y)))));
  const DefinitionExpr *count=U(card,A(active,word,p));
  Symbol switches=E(AI(AND(IN(word,L(R(Y))),IN(p,R(nz))),
    EA(A(matching,L(count),B),
       AI(A(selection,L(B),B),IN(A(flip,L(L(word)),PAIR(L(L(p)),B)),L(L(L(R(Y)))))))));
  return E(AND(SUBSET(R(Y),U(space,R(X))),AND(R(palettes),R(switches))));
}
GET(require_kempe_closed,"kempeClosed",2,kempe_closed)
