#include "internal.h"
#include "masks.h"
#include "matching-code.h"
#include "flips.h"
#include "color-bits.h"

static Symbol matchings(DefinitionState*s) {
  Operations o=operations(s);Symbol n=require_to_nat(s),product=definition_symbol(s,"set.CartProd"),
    power=definition_symbol(s,"set.Powerset"),select=require_select(s),matching=require_noncrossing_matching(s);
  return E(A(select,U(power,A(product,U(n,R(X)),U(n,R(X)))),A(matching,L(U(n,R(X))),B)));
}
GET(require_color_matching_set,"colorMatchingSet",1,matchings)
/* X=(port list,matching), Y=port index. Take exactly one factor per chord. */
static Symbol chord(DefinitionState*s) {
  Operations o=operations(s);Symbol at=require_graph_apply(s),norm=require_to_list(s),shift=require_color_chord_rows_tail(s),distance=require_color_reverse_index(s);
  const DefinitionExpr *i=R(Y),*j=A(at,V1,i),*ports=U(norm,V0),
    *v=A(at,ports,i),*w=A(at,ports,j),*b=P0(v),*c=P0(w);
  const DefinitionExpr *same=OR(AND(b,c),AND(NOT(b),NOT(c)));
  return E(ITE(IN(i,j),AND(same,P0(A(shift,P1(v),A(distance,j,i)))),ONE));
}
GET(require_color_matching_chord,"colorMatchingChord",2,chord)
/* X=port list, Y=matching. */
static Symbol matching_product(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),rec=require_natural_recursion(s),weight=require_color_matching_chord(s);
  return E(A(rec,PAIR(ONE,U(len,R(X))),AND(P1(B),A(weight,L(PAIR(R(X),R(Y))),P0(B)))));
}
GET(require_color_matching_product,"colorMatchingProduct",2,matching_product)
static Symbol factor(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),matches=require_color_matching_set(s),
    rec=require_natural_recursion(s),card=require_nat_cardinality(s),enumerate=require_choice_enumeration(s),product=require_color_matching_product(s);
  const DefinitionExpr *set=U(matches,U(len,R(X)));
  return E(A(rec,PAIR(ZERO,U(card,set)),OR(P1(B),A(product,L(R(X)),A(enumerate,L(set),P0(B))))));
}
GET(require_color_matching_factor,"colorMatchingFactor",1,factor)
/* Semantic first-chord alternatives: a raw disjunction over even offsets.
 * Prefix/suffix graphs are the actual intervals, not states of a scan. */
static Symbol choices(DefinitionState*s) {
  Operations o=operations(s);Symbol fold=require_natural_or_fold(s),len=require_list_length(s),
    norm=require_to_list(s),at=require_graph_apply(s),graph=require_function_graph(s),
    parity=require_natural_parity(s),succ=require_natural_successor(s),add=require_integer_add(s),
    distance=require_color_reverse_index(s),rows=require_color_chord_rows_tail(s),
    cat=require_list_concat(s),factor=require_color_matching_factor(s);
  const DefinitionExpr *r=U(norm,P0(R(Y))),*v=L(R(X)),*w=A(at,L(r),B),
    *prefix=A(graph,B,A(at,L(L(r)),B)),
    *suffix=A(graph,A(distance,L(U(len,r)),B),A(at,L(L(r)),A(add,L(U(succ,B)),B))),
    *same=OR(AND(P0(v),P0(w)),AND(NOT(P0(v)),NOT(P0(w)))),
    *weight=P0(A(rows,P1(v),B)),
    *inside=A(cat,L(P1(R(Y))),prefix),
    *branch=AND(same,AND(weight,AND(U(factor,inside),U(factor,suffix))));
  return E(A(fold,U(len,r),AND(NOT(U(parity,B)),branch)));
}
GET(require_color_matching_choices,"colorMatchingChoices",2,choices)
static Symbol coverage(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),
    rec=require_natural_recursion(s),factor=require_color_matching_factor(s),ports=require_color_mask_ports(s);
  const DefinitionExpr *move=A(at,L(U(norm,P0(R(Y)))),P0(B));
  return E(A(rec,PAIR(ZERO,U(len,P0(R(Y)))),
    OR(P1(B),U(factor,A(ports,L(R(X)),PAIR(P0(move),L(P1(R(Y)))))))));
}
GET(require_color_move_coverage,"colorMoveCoverage",2,coverage)
static Symbol cover(DefinitionState*s) {
  Operations o=operations(s);Symbol factor=require_color_matching_factor(s),ports=require_color_mask_ports(s),sum=require_color_move_coverage(s);
  return E(IMP(U(factor,A(ports,R(X),PAIR(ZERO,P1(R(Y))))),A(sum,R(X),R(Y))));
}
GET(require_color_move_cover,"colorMoveCover",2,cover)
static Symbol mask_selection(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),select=require_select(s),at=require_graph_apply(s),norm=require_to_list(s);
  /* select rounds its predicate. This is essential for the raw polynomial
   * reflection law, whose weights need not themselves be propositions. */
  return E(A(select,U(len,R(X)),A(at,L(U(norm,R(X))),B)));
}
GET(require_color_mask_selection,"colorMaskSelection",1,mask_selection)
static Symbol move_selections(DefinitionState*s) {
  Operations o=operations(s);Symbol image=definition_symbol(s,"set.Image"),range=require_function_image(s),norm=require_to_list(s),select=require_color_mask_selection(s);
  return E(A(image,U(range,U(norm,R(X))),U(select,P0(B))));
}
GET(require_color_move_selections,"colorMoveSelections",1,move_selections)
static Symbol semantic_cover(DefinitionState*s) {
  Symbol cover=require_matching_cover(s),len=require_list_length(s),selections=require_color_move_selections(s);
  return E(A(cover,U(len,R(X)),U(selections,R(Y))));
}
GET(require_color_semantic_move_cover,"colorSemanticMoveCover",2,semantic_cover)
static Symbol closed_cover(DefinitionState*s) {
  Operations o=operations(s);Symbol cover=require_color_move_cover(s),all=definition_symbol(s,"quant.All");
  return E(U(all,A(cover,L(R(X)),PAIR(L(R(Y)),B))));
}
GET(require_color_closed_move_cover,"colorClosedMoveCover",2,closed_cover)
Symbol define_color_mask_action(DefinitionState*s,unsigned d,unsigned palette) {
  definitions_require(d>=1&&d<=3,"semantic mask direction");
  /* Also validates the palette, independently of the host compiler. */
  (void)define_color_palette_program(s,palette);
  Operations o=operations(s);Symbol norm=require_to_list(s),len=require_list_length(s),
    at=require_graph_apply(s),graph=require_function_graph(s),select=require_select(s),
    nz=require_nonzero_colors(s),meet=require_intersection(s),card=require_nat_cardinality(s),
    xor=require_four_color_xor(s),rename=define_four_color_relabel(s,palette),dir=four_color_digit(s,d);
  const DefinitionExpr *word=U(norm,R(X)),*letter=A(at,L(word),B);
  Symbol active=E(A(select,U(len,word),AND(IN(letter,R(nz)),NOT(EQ(letter,R(dir))))));
  const DefinitionExpr *rank=U(card,A(meet,L(R(active)),B));
  const DefinitionExpr *bit=AND(IN(rank,L(U(len,R(Y)))),EQ(A(at,L(U(norm,R(Y))),rank),ONE));
  const DefinitionExpr *flipped=ITE(AND(IN(B,L(R(active))),bit),A(xor,letter,R(dir)),letter);
  return E(A(graph,U(len,word),ITE(IN(letter,R(nz)),U(rename,flipped),letter)));
}
Symbol define_color_mask_trace_claim(DefinitionState*s,unsigned d,unsigned palette){
 Operations o=operations(s);Symbol action=define_color_mask_action(s,d,palette),space=require_trace_space(s),
  len=require_list_length(s),valid=require_color_mask_valid(s),flip=require_trace_flip(s),
  selected=require_color_mask_selection(s),rename=require_trace_palette(s),perm=define_four_color_palette(s,palette);
 const DefinitionExpr*flipped=A(flip,R(X),PAIR(R(four_color_digit(s,d)),U(selected,R(Y))));
 const DefinitionExpr*carrier=U(space,U(len,R(X))),
  *guard=AND(IN(R(X),carrier),AND(U(valid,R(Y)),IN(flipped,carrier)));
 return E(IMP(guard,EQ(A(action,R(X),R(Y)),A(rename,flipped,R(perm)))));
}
Symbol define_color_move_condition(DefinitionState*s,unsigned d,Symbol goodness) {
  definitions_require(d>=1&&d<=3,"predecessor direction");
  Operations o=operations(s);Symbol valid=require_color_mask_valid(s);Symbol alternatives=o.zero;
  for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b)for(unsigned c=1;c<4;++c)if(c!=a&&c!=b) {
    unsigned p=(a<<2)|(b<<4)|(c<<6);Symbol palette=define_color_palette_program(s,p),action=define_color_mask_action(s,d,p);
    const DefinitionExpr *trace=A(action,P1(R(X)),P0(R(Y)));
    alternatives=E(OR(AND(EQ(P1(R(Y)),R(palette)),
      A(goodness,P0(R(X)),PAIR(trace,trace))),R(alternatives)));
  }
  return E(AND(U(valid,P0(R(Y))),R(alternatives)));
}
Symbol define_color_move_predecessors(DefinitionState*s,unsigned d,Symbol goodness) {
  Operations o=operations(s);Symbol len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),
    rec=require_natural_recursion(s),condition=define_color_move_condition(s,d,goodness);
  return E(A(rec,PAIR(ONE,U(len,R(Y))),AND(P1(B),
    A(condition,L(R(X)),A(at,L(U(norm,R(Y))),P0(B))))));
}
Symbol define_color_all_predecessors(DefinitionState*s,unsigned d,Symbol goodness) {
  Operations o=operations(s);Symbol len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),
    condition=define_color_move_condition(s,d,goodness);
  return E(AI(IN(B,L(U(len,R(Y)))),A(condition,L(R(X)),A(at,L(U(norm,R(Y))),B))));
}
Symbol define_color_sufficient_claim(DefinitionState*s,unsigned d,Symbol good){
 Operations o=operations(s);Symbol cover=require_color_semantic_move_cover(s),
  count=require_color_parameterized_count(s,d,0),pred=define_color_move_predecessors(s,d,good);
 const DefinitionExpr*model=P0(R(X)),*rest=P1(R(X)),*word=P0(rest),*counts=P1(rest),
  *length=P0(counts),*tail=P1(counts),*ticks=P0(tail),*moves=P1(tail);
 const DefinitionExpr*q=AND(A(cover,ticks,moves),AND(A(count,word,PAIR(length,ticks)),A(pred,PAIR(model,word),moves)));
 return E(IMP(q,A(good,model,PAIR(word,R(Y)))));
}
