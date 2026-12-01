#include "internal.h"
#include "color-bits.h"
#include "masks.h"
#include "patch.h"
static Symbol color(DefinitionState *s) {
  Operations o=operations(s);Symbol four=require_four_colors(s);
  return E(ITE(IN(R(X),R(four)),R(X),ZERO));
}
GET(require_to_four_color,"toColor",1,color)
/* Fixed four-entry tables used by the palette proof compiler. The private
 * selector is exposed for proving its equations; callers use the clamped
 * relabeling operation or its set-function graph. */
Symbol define_four_color_lookup(DefinitionState*s,unsigned palette){
 definitions_require(palette<256,"four-color table range");
 Operations o=operations(s);Symbol result=four_color_digit(s,(palette>>6)&3);
 for(unsigned i=3;i-->0;){Symbol d=four_color_digit(s,i),v=four_color_digit(s,(palette>>(2*i))&3);result=E(ITE(EQ(R(X),R(d)),R(v),R(result)));}
 return result;
}
Symbol define_four_color_relabel(DefinitionState*s,unsigned palette){
 Symbol table=define_four_color_lookup(s,palette),normal=require_to_four_color(s);
 return definition_unary(s,table,normal);
}
Symbol define_four_color_palette(DefinitionState*s,unsigned palette){
 definitions_require(palette<256,"four-color palette range");unsigned seen=0;
 for(unsigned i=0;i<4;++i)seen|=1u<<((palette>>(2*i))&3);
 definitions_require(seen==15,"four-color palette permutation");
 Operations o=operations(s);Symbol op=define_four_color_relabel(s,palette),graph=require_function_graph(s),four=require_four_colors(s);
 return E(A(graph,R(four),U(op,B)));
}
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
static Symbol path_trace(DefinitionState*s){
  Operations o=operations(s);Symbol normal=require_to_list(s),len=require_list_length(s),graph=require_function_graph(s),at=require_graph_apply(s),succ=require_natural_successor(s),xor=require_four_color_xor(s);
  const DefinitionExpr*w=U(normal,R(X)),*n=U(len,R(X)),*k=U(succ,B),
    *next=ITE(EQ(k,L(n)),L(R(Y)),A(at,L(w),k));
  return E(A(graph,n,A(xor,A(at,L(w),B),next)));
}
GET(require_color_path_trace,"colorPathTrace",2,path_trace)
static Symbol incoming_from(DefinitionState *s){
  Operations o=operations(s);Symbol cons=require_list_cons(s),len=require_list_length(s),
    graph=require_function_graph(s),at=require_graph_apply(s),path=require_color_path_trace(s);
  const DefinitionExpr *w=R(X),*prefixed=A(path,A(cons,R(Y),w),ZERO);
  return E(A(graph,U(len,w),A(at,L(prefixed),B)));
}
GET(require_color_incoming_from,"colorIncomingFrom",2,incoming_from)
static Symbol incoming_trace(DefinitionState *s){
  Operations o=operations(s);Symbol incoming=require_color_incoming_from(s),last=require_list_last_or(s);
  return E(A(incoming,R(X),A(last,R(X),ZERO)));
}
GET(require_color_incoming_trace,"colorIncomingTrace",1,incoming_trace)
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
static Symbol trace_realization(DefinitionState *s,Symbol trace){
  Operations o=operations(s);Symbol color=require_map_coloring(s);
  Symbol word=four_color_patch_require(s,PATCH_BOUNDARY_COLORS);
  return E(EX(AND(A(color,L(V0),B),EQ(L(R(Y)),U(trace,A(word,L(V1),B))))));
}
static Symbol map_trace_realized(DefinitionState *s){return trace_realization(s,require_color_trace(s));}
static Symbol map_incoming_trace_realized(DefinitionState *s){return trace_realization(s,require_color_incoming_trace(s));}
GET(require_map_trace_realized,"mapTraceRealized",2,map_trace_realized)
GET(require_map_incoming_trace_realized,"mapIncomingTraceRealized",2,map_incoming_trace_realized)
static Symbol trace_family(DefinitionState *s,Symbol realized){
  Operations o=operations(s);Symbol select=require_select(s),space=require_trace_space(s);
  Symbol len=require_list_length(s);
  return E(A(select,U(space,U(len,R(Y))),A(realized,PAIR(L(R(X)),L(R(Y))),B)));
}
static Symbol map_trace_family(DefinitionState *s){return trace_family(s,require_map_trace_realized(s));}
static Symbol map_incoming_trace_family(DefinitionState *s){return trace_family(s,require_map_incoming_trace_realized(s));}
GET(require_map_trace_family,"mapTraceFamily",2,map_trace_family)
GET(require_map_incoming_trace_family,"mapIncomingTraceFamily",2,map_incoming_trace_family)
static Symbol ring_rotate_back(DefinitionState *s){
  Operations o=operations(s);Symbol len=require_list_length(s),normal=require_to_list(s),
    graph=require_function_graph(s),at=require_graph_apply(s),succ=require_natural_successor(s),
    reverse=require_color_reverse_index(s);
  const DefinitionExpr *n=U(len,R(X)),*i=A(reverse,L(n),B),*j=U(succ,i);
  const DefinitionExpr *previous=A(reverse,L(n),ITE(EQ(j,L(n)),ZERO,j));
  return E(A(graph,n,A(at,L(U(normal,R(X))),previous)));
}
GET(require_ring_rotate_back,"ringRotateBack",1,ring_rotate_back)
static Symbol cyclic_index_graph(DefinitionState *s){
  Operations o=operations(s);Symbol graph=require_function_graph(s),succ=require_natural_successor(s);
  const DefinitionExpr *j=U(succ,B);
  return E(A(graph,R(X),ITE(EQ(j,L(R(X))),ZERO,j)));
}
GET(require_cyclic_index_graph,"cyclicIndexGraph",1,cyclic_index_graph)
static Symbol list_active_indices(DefinitionState *s){
  Operations o=operations(s);Symbol len=require_list_length(s),normal=require_to_list(s),at=require_graph_apply(s);
  const DefinitionExpr *v=A(at,L(U(normal,R(X))),B);
  return E(A(require_select(s),U(len,R(X)),NOT(EQ(v,L(R(Y))))));
}
GET(require_list_active_indices,"listActiveIndices",2,list_active_indices)
static Symbol list_active_rank(DefinitionState *s){
  Operations o=operations(s);Symbol active=require_list_active_indices(s),meet=require_intersection(s);
  return E(U(require_nat_cardinality(s),A(meet,A(active,R(X),P0(R(Y))),P1(R(Y)))));
}
GET(require_list_active_rank,"listActiveRank",2,list_active_rank)
static Symbol active_rotation_transport(DefinitionState *s,bool matching){
  Operations o=operations(s);Symbol count=require_nat_cardinality(s),active=require_list_active_indices(s),
    normal=require_to_list(s),at=require_graph_apply(s),inverse=require_inverse(s),cycle=require_cyclic_index_graph(s);
  const DefinitionExpr *d=P0(R(Y)),*value=P1(R(Y)),*head=A(at,U(normal,R(X)),ZERO),
    *n=U(count,A(active,R(X),d)),*h=U(inverse,U(cycle,n));
  if(matching)return E(ITE(EQ(head,d),value,A(require_graph_conjugate(s),h,value)));
  return E(ITE(EQ(head,d),value,A(require_select(s),n,IN(A(at,L(h),B),L(value)))));
}
static Symbol trace_rotate_mask(DefinitionState *s){return active_rotation_transport(s,false);}
static Symbol trace_rotate_matching(DefinitionState *s){return active_rotation_transport(s,true);}
GET(require_trace_rotate_mask,"traceRotateMask",2,trace_rotate_mask)
GET(require_trace_rotate_matching,"traceRotateMatching",2,trace_rotate_matching)
static Symbol list_port_flip(DefinitionState *s){
  Operations o=operations(s);Symbol len=require_list_length(s),normal=require_to_list(s),at=require_graph_apply(s),
    active=require_list_active_indices(s),rank=require_list_active_rank(s),xor=require_four_color_xor(s);
  const DefinitionExpr *w=R(X),*d=P0(R(Y)),*sel=P1(R(Y)),*value=A(at,L(U(normal,w)),B);
  const DefinitionExpr *pos=A(rank,L(w),PAIR(L(d),B));
  const DefinitionExpr *change=AND(IN(B,L(A(active,w,d))),IN(pos,L(sel)));
  return E(A(require_function_graph(s),U(len,w),ITE(change,A(xor,value,L(d)),value)));
}
GET(require_list_port_flip,"listPortFlip",2,list_port_flip)
static Symbol list_tail_mask(DefinitionState *s){
  Operations o=operations(s);Symbol next=require_natural_successor(s);
  return E(A(require_select(s),R(X),IN(U(next,B),L(R(Y)))));
}
GET(require_list_tail_mask,"listTailMask",2,list_tail_mask)
static Symbol to_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol space=require_trace_space(s),len=require_list_length(s);
  return E(ITE(IN(R(X),U(space,U(len,R(X)))),R(X),ZERO));
}
GET(require_to_trace,"toTrace",1,to_trace)
static Symbol direction(DefinitionState *s) {
  Operations o=operations(s);Symbol nz=require_nonzero_colors(s);
  return E(ITE(IN(R(X),R(nz)),R(X),ONE));
}
GET(require_kempe_direction_private,"toKempeDirection",1,direction)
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
GET(require_color_palette_private,"toColorPalette",1,palette)
static Symbol trace_palette(DefinitionState *s) {
  Operations o=operations(s);Symbol trace=require_to_trace(s),pal=require_color_palette_private(s),len=require_list_length(s),graph=require_function_graph(s),at=require_graph_apply(s),xor=require_four_color_xor(s);
  const DefinitionExpr *t=U(trace,R(X)),*p=U(pal,R(Y));
  return E(A(graph,U(len,t),A(xor,A(at,L(p),ZERO),A(at,L(p),A(at,L(t),B)))));
}
GET(require_trace_palette,"tracePalette",2,trace_palette)
Symbol define_color_palette_trace_claim(DefinitionState*s,unsigned palette){
 Operations o=operations(s);Symbol word=require_is_color_word(s),len=require_list_length(s),at=require_graph_apply(s),trace=require_color_trace(s),space=require_trace_space(s),rename=require_trace_palette(s),op=define_four_color_relabel(s,palette),p=define_four_color_palette(s,palette);
 const DefinitionExpr *n=U(len,R(X)),*t=U(trace,R(X));
 Symbol points=E(AI(IN(B,L(n)),EQ(A(at,L(R(Y)),B),U(op,A(at,L(R(X)),B)))));
 return E(IMP(AND(U(word,R(X)),AND(U(word,R(Y)),AND(EQ(n,U(len,R(Y))),AND(IN(t,U(space,n)),R(points))))),EQ(A(rename,t,R(p)),U(trace,R(Y)))));
}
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
static Symbol matching_prepend_pair(DefinitionState *s){
  Operations o=operations(s);Symbol shift=require_natural_shift(s),conj=require_graph_conjugate(s),
    join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton"),two=definition_symbol(s,"set.Two");
  const DefinitionExpr *chord=A(join,U(single,PAIR(ZERO,ONE)),U(single,PAIR(ONE,ZERO)));
  return E(A(join,chord,A(conj,A(shift,R(X),R(two)),R(Y))));
}
GET(require_matching_prepend_pair,"matchingPrependPair",2,matching_prepend_pair)
static Symbol matching_smooth_interval(DefinitionState *s){
  Operations o=operations(s);Symbol at=require_graph_apply(s),restrictGraph=require_graph_restrict(s),
    select=require_select(s),join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton"),
    upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *m=R(Y),*a=A(at,m,ZERO),*b=A(at,m,ONE);
  const DefinitionExpr *deleted=A(join,A(upair,ZERO,a),A(upair,ONE,b));
  const DefinitionExpr *kept=A(select,R(X),NOT(IN(B,L(deleted)))),*rest=A(restrictGraph,m,kept);
  const DefinitionExpr *chord=A(join,U(single,PAIR(a,b)),U(single,PAIR(b,a)));
  return E(ITE(EQ(a,ONE),rest,A(join,chord,rest)));
}
GET(require_matching_smooth_interval,"matchingSmoothInterval",2,matching_smooth_interval)
static Symbol matching_smooth_leading(DefinitionState *s){
  Operations o=operations(s);Symbol shift=require_natural_shift(s),inverse=require_inverse(s),conj=require_graph_conjugate(s),
    two=definition_symbol(s,"set.Two"),add=require_integer_add(s),smooth=require_matching_smooth_interval(s);
  const DefinitionExpr *n=R(X),*f=A(shift,n,R(two)),*interval=A(smooth,A(add,R(two),n),R(Y));
  return E(A(conj,U(inverse,f),interval));
}
GET(require_matching_smooth_leading,"matchingSmoothLeading",2,matching_smooth_leading)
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
static Symbol trace_switch_witness(DefinitionState *s){
  Operations o=operations(s);Symbol active=require_trace_active(s),card=require_nat_cardinality(s),
    match=require_noncrossing_matching(s),selected=require_matching_selection(s),flip=require_trace_flip(s);
  const DefinitionExpr *t=P0(R(Y)),*d=P1(R(Y)),*n=U(card,A(active,t,d));
  const DefinitionExpr *output=A(flip,L(L(t)),PAIR(L(L(d)),B));
  return E(EA(A(match,L(n),B),AI(A(selected,L(B),B),IN(output,L(L(R(X)))))));
}
GET(require_trace_switch_witness,"traceSwitchWitness",2,trace_switch_witness)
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
