#include "internal.h"
#include "masks.h"
#include "matching-code.h"
#include "flips.h"

static Symbol matchings(DefinitionState*s) {
  Operations o=operations(s);Symbol n=require_to_nat(s),product=definition_symbol(s,"set.CartProd"),
    power=definition_symbol(s,"set.Powerset"),select=require_select(s),matching=require_noncrossing_matching(s);
  return E(A(select,U(power,A(product,U(n,R(X)),U(n,R(X)))),A(matching,L(U(n,R(X))),B)));
}
static GET(require_matching_set,"colorMatchingSet",1,matchings)
/* X=(port list,matching), Y=port index. Take exactly one factor per chord. */
static Symbol chord(DefinitionState*s) {
  Operations o=operations(s);Symbol at=require_graph_apply(s),norm=require_to_list(s),shift=require_color_chord_rows_tail(s),distance=require_color_reverse_index(s);
  const DefinitionExpr *i=R(Y),*j=A(at,V1,i),*ports=U(norm,V0),
    *v=A(at,ports,i),*w=A(at,ports,j),*b=P0(v),*c=P0(w);
  const DefinitionExpr *same=OR(AND(b,c),AND(NOT(b),NOT(c)));
  return E(ITE(IN(i,j),AND(same,P0(A(shift,P1(v),A(distance,j,i)))),ONE));
}
static GET(require_chord,"colorMatchingChord",2,chord)
/* X=port list, Y=matching. */
static Symbol matching_product(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),rec=require_natural_recursion(s),weight=require_chord(s);
  return E(A(rec,PAIR(ONE,U(len,R(X))),AND(P1(B),A(weight,L(PAIR(R(X),R(Y))),P0(B)))));
}
static GET(require_matching_product,"colorMatchingProduct",2,matching_product)
static Symbol factor(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),matches=require_matching_set(s),
    rec=require_natural_recursion(s),card=require_nat_cardinality(s),enumerate=require_choice_enumeration(s),product=require_matching_product(s);
  const DefinitionExpr *set=U(matches,U(len,R(X)));
  return E(A(rec,PAIR(ZERO,U(card,set)),OR(P1(B),A(product,L(R(X)),A(enumerate,L(set),P0(B))))));
}
GET(require_color_matching_factor,"colorMatchingFactor",1,factor)
/* State=(first port,(remaining,(inside,accumulated disjunction))). */
static Symbol partner_step(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),head=require_color_code_head(s),tail=require_list_tail(s),
    cons=require_list_cons(s),append=require_color_code_append(s),factor=require_color_matching_factor(s);
  const DefinitionExpr *v=P0(R(X)),*remaining=P0(P1(R(X))),*inside=P0(P1(P1(R(X)))),*sum=P1(P1(P1(R(X)))),
    *w=U(head,remaining),*rest=U(tail,remaining),*b=P0(v),*c=P0(w);
  const DefinitionExpr *branch=AND(OR(AND(b,c),AND(NOT(b),NOT(c))),
    AND(P0(P1(v)),AND(U(factor,inside),U(factor,rest))));
  const DefinitionExpr *nextinside=A(append,inside,A(cons,w,A(cons,U(head,rest),ZERO)));
  return E(ITE(EQ(U(len,remaining),ZERO),R(X),
    PAIR(PAIR(P0(v),P1(P1(P1(v)))),PAIR(U(tail,rest),PAIR(nextinside,OR(sum,branch))))));
}
static GET(require_partner_step,"colorMatchingPartnerStep",1,partner_step)
static Symbol partners(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),rec=require_natural_recursion(s),step=require_partner_step(s);
  const DefinitionExpr *initial=PAIR(R(X),PAIR(P0(R(Y)),PAIR(P1(R(Y)),ZERO)));
  Symbol result=E(A(rec,PAIR(initial,U(len,P0(R(Y)))),U(step,P1(B))));
  return E(P1(P1(P1(R(result)))));
}
GET(require_color_matching_partners,"colorMatchingPartners",2,partners)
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
Symbol define_color_move_predecessors(DefinitionState*s,unsigned d,Symbol goodness) {
  definitions_require(d>=1&&d<=3,"predecessor direction");
  Operations o=operations(s);Symbol len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),
    rec=require_natural_recursion(s),valid=require_color_mask_valid(s),run=require_color_program_run(s);
  const DefinitionExpr *move=A(at,L(U(norm,R(Y))),P0(B));Symbol alternatives=o.zero;
  for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b)for(unsigned c=1;c<4;++c)if(c!=a&&c!=b) {
    unsigned p=(a<<2)|(b<<4)|(c<<6);Symbol palette=define_color_palette_program(s,p),builder=require_color_mask_program(s,d,p);
    const DefinitionExpr *trace=A(run,L(P1(R(X))),U(builder,P0(move)));
    alternatives=E(OR(AND(EQ(P1(move),R(palette)),
      A(goodness,L(P0(R(X))),PAIR(trace,trace))),R(alternatives)));
  }
  return E(A(rec,PAIR(ONE,U(len,R(Y))),
    AND(P1(B),AND(U(valid,P0(move)),R(alternatives)))));
}
