#include "internal.h"
#include "masks.h"
static Symbol valid(DefinitionState*s) {
  Operations o=operations(s);Symbol norm=require_to_list(s),image=require_function_image(s);
  Symbol two=definition_symbol(s,"set.Two");
  return E(SUBSET(U(image,U(norm,R(X))),R(two)));
}
GET(require_color_mask_valid,"colorMaskValid",1,valid)
static Symbol head(DefinitionState*s) {
  Operations o=operations(s);Symbol norm=require_to_list(s),at=require_graph_apply(s),len=require_list_length(s);
  return E(ITE(EQ(U(len,R(X)),ZERO),ZERO,A(at,U(norm,R(X)),ZERO)));
}
GET(require_color_code_head,"colorCodeHead",1,head)
/* The legacy code recurrence deliberately keeps an arbitrary right tail at
 * empty input. Ordinary listConcat would normalize that tail instead. */
static Symbol append(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),cat=require_list_concat(s);
  return E(ITE(EQ(U(len,R(X)),ZERO),R(Y),A(cat,R(X),R(Y))));
}
GET(require_color_code_append,"colorCodeAppend",2,append)
static Symbol row_tail(DefinitionState*s) {
  Operations o=operations(s);Symbol rec=require_natural_recursion(s),nat=require_to_nat(s);
  return E(A(rec,PAIR(R(X),U(nat,R(Y))),P1(P1(B))));
}
GET(require_color_chord_rows_tail,"colorChordRowsTail",2,row_tail)
static Symbol ports(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),graph=require_function_graph(s),
    norm=require_to_list(s),at=require_graph_apply(s),rows=require_color_chord_rows_tail(s);
  const DefinitionExpr *mask=P0(R(Y));
  return E(A(graph,U(len,R(X)),PAIR(
    ITE(IN(B,L(U(len,mask))),A(at,L(U(norm,mask)),B),ZERO),
    P0(A(rows,L(P1(R(Y))),B)))));
}
GET(require_color_mask_ports,"colorMaskPorts",2,ports)
static Symbol reverse_index(DefinitionState*s) {
  Operations o=operations(s);Symbol select=require_select(s),card=require_nat_cardinality(s),succ=require_natural_successor(s),nat=require_to_nat(s);
  return E(U(card,A(select,U(nat,R(X)),NOT(IN(B,L(U(succ,R(Y))))))));
}
GET(require_color_reverse_index,"colorMaskReverseIndex",2,reverse_index)
static Symbol entry(Symbol v,unsigned c,DefinitionState*s) {
  Operations o=operations(s);Symbol half=definition_unary(s,c<2?o.p0:o.p1,v);
  return definition_unary(s,c&1?o.p1:o.p0,half);
}
static Symbol assemble(DefinitionState*s) {
  Operations o=operations(s);Symbol row[4];
  for(unsigned c=0;c<4;++c){Symbol e=entry(X,c,s);
    row[c]=E(PAIR(P0(R(e)),PAIR(P1(R(e)),ITE(P1(R(e)),ZERO,R(Y)))));}
  return E(PAIR(PAIR(R(row[0]),R(row[1])),PAIR(R(row[2]),R(row[3]))));
}
GET(require_color_mask_program_step,"colorMaskProgramStep",2,assemble)
static Symbol program(DefinitionState*s) {
  Operations o=operations(s);Symbol rec=require_natural_recursion(s),len=require_list_length(s),
    norm=require_to_list(s),at=require_graph_apply(s),rev=require_color_reverse_index(s),step=require_color_mask_program_step(s);
  /* Y=(base,(zero-bit template,one-bit template)). Build from the last bit
   * backwards. Templates contain (output,self) rows; only non-self rows
   * receive the recursively constructed continuation. */
  const DefinitionExpr *bit=EQ(A(at,L(U(norm,R(X))),A(rev,L(U(len,R(X))),P0(B))),ONE);
  return E(A(rec,PAIR(P0(R(Y)),U(len,R(X))),
    A(step,ITE(bit,L(P1(P1(R(Y)))),L(P0(P1(R(Y))))),P1(B))));
}
GET(require_color_mask_program_core,"colorMaskProgram",2,program)
Symbol define_color_palette_program(DefinitionState*s,unsigned pal) {
  definitions_require(pal<256&&(pal&3)==0,"edge palette fixes zero");
  unsigned seen=0;for(unsigned c=0;c<4;++c)seen|=1u<<((pal>>(2*c))&3);
  definitions_require(seen==15,"mask program permutation");
  Operations o=operations(s);Symbol succ=require_successor(s),colors[4]={o.zero,o.one,0,0};
  colors[2]=definition_unary(s,succ,o.one);colors[3]=definition_unary(s,succ,colors[2]);
  Symbol base[4];
  for(unsigned c=0;c<4;++c){unsigned e=c==3?0:c+1;
    base[c]=E(PAIR(R(colors[(pal>>(2*e))&3]),PAIR(ONE,ZERO)));}
  return E(PAIR(PAIR(R(base[0]),R(base[1])),PAIR(R(base[2]),R(base[3]))));
}
Symbol require_color_mask_program(DefinitionState*s,unsigned d,unsigned pal) {
  definitions_require(d>=1&&d<=3,"mask program direction");
  Symbol initial=define_color_palette_program(s,pal);
  Operations o=operations(s);Symbol succ=require_successor(s),colors[4]={o.zero,o.one,0,0};
  colors[2]=definition_unary(s,succ,o.one);colors[3]=definition_unary(s,succ,colors[2]);
  Symbol rows[2][4],templates[2];
  for(unsigned c=0;c<4;++c){unsigned e=c==3?0:c+1;
    for(unsigned b=0;b<2;++b){bool active=e&&e!=d;unsigned output=e^(active&&b?d:0);
      rows[b][c]=E(PAIR(R(colors[(pal>>(2*output))&3]),active?ZERO:ONE));}}
  for(unsigned b=0;b<2;++b)templates[b]=E(PAIR(PAIR(R(rows[b][0]),R(rows[b][1])),PAIR(R(rows[b][2]),R(rows[b][3]))));
  Symbol op=require_color_mask_program_core(s);
  return E(A(op,R(X),PAIR(R(initial),PAIR(R(templates[0]),R(templates[1])))));
}
static Symbol trace_xor(DefinitionState*s) {
  Operations o=operations(s);Symbol rec=require_natural_recursion(s),len=require_list_length(s),
    norm=require_to_list(s),at=require_graph_apply(s),xor=require_four_color_xor(s);
  return E(A(rec,PAIR(ZERO,U(len,R(X))),A(xor,P1(B),A(at,L(U(norm,R(X))),P0(B)))));
}
GET(require_color_trace_xor,"colorTraceXor",1,trace_xor)
static Symbol xor_prefix(DefinitionState*s) {
  Operations o=operations(s);Symbol rec=require_natural_recursion(s),nat=require_to_nat(s),xor=require_four_color_xor(s),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),keep=require_ctx_keep(s),tail=definition_symbol(s,"context.Tail");
  return E(A(rec,PAIR(ZERO,U(nat,R(X))),A(xor,P1(B),A(let,P0(B),A(comp,R(Y),U(keep,R(tail)))))));
}
Symbol require_color_xor_prefix(DefinitionState*s) {
  static const DefinitionRecipe r={"definition.fourcolor.finite.colorXorPrefix.v1","colorXorPrefix",2,2,xor_prefix,NULL};
  return definition_require(s,&r);
}
static Symbol active_count(DefinitionState*s) {
  Operations o=operations(s);Symbol norm=require_to_list(s),len=require_list_length(s),at=require_graph_apply(s),select=require_select(s),card=require_nat_cardinality(s);
  return E(U(card,A(select,U(len,R(X)),NOT(EQ(A(at,L(U(norm,R(X))),B),L(R(Y)))))));
}
GET(require_color_active_count,"colorActiveCount",2,active_count)
static Symbol counted_trace(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),norm=require_to_list(s),
    at=require_graph_apply(s),select=require_select(s),card=require_nat_cardinality(s),
    image=require_function_image(s),nz=require_nonzero_colors(s),xor=require_color_trace_xor(s);
  /* Y=(direction,(xor,(length ticks,active-port ticks))). */
  const DefinitionExpr *trace=U(norm,R(X)),*direction=P0(R(Y)),*counts=P1(P1(R(Y)));
  Symbol active=E(U(card,A(select,U(len,trace),NOT(EQ(A(at,L(trace),B),L(direction))))));
  return E(AND(SUBSET(U(image,trace),R(nz)),
    AND(EQ(U(len,trace),U(len,P0(counts))),
      AND(EQ(R(active),U(len,P1(counts))),EQ(U(xor,trace),P0(P1(R(Y))))))));
}
GET(require_color_counted_trace,"colorCountedTrace",2,counted_trace)
Symbol require_color_parameterized_count(DefinitionState*s,unsigned d,unsigned x) {
  definitions_require(d>=1&&d<=3&&x<4,"parameterized counter direction/XOR");
  Operations o=operations(s);Symbol succ=require_successor(s),values[4]={o.zero,o.one,0,0};
  values[2]=definition_unary(s,succ,o.one);values[3]=definition_unary(s,succ,values[2]);
  Symbol op=require_color_counted_trace(s);
  return E(A(op,R(X),PAIR(R(values[d]),PAIR(R(values[x]),R(Y)))));
}
