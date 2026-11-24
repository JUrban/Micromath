#include "internal.h"

static Symbol reflected_index_bounds(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),sub=require_integer_sub(s);
  const DefinitionExpr *d=A(sub,R(X),R(Y)),*domain=U(succ,R(X));
  return E(IMP(AND(U(nat,R(X)),IN(R(Y),domain)),AND(U(nat,d),IN(d,domain))));
}
static Symbol reflected_index_involution(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),sub=require_integer_sub(s);
  return E(IMP(AND(U(nat,R(X)),IN(R(Y),U(succ,R(X)))),EQ(A(sub,R(X),A(sub,R(X),R(Y))),R(Y))));
}
static Symbol reflected_index_adjacency(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),next=require_natural_successor(s),sub=require_integer_sub(s);
  const DefinitionExpr *j=A(sub,R(X),U(next,R(Y)));
  return E(IMP(AND(U(nat,R(X)),IN(R(Y),R(X))),AND(U(nat,j),AND(IN(j,R(X)),EQ(U(next,j),A(sub,R(X),R(Y)))))));
}
static Symbol sum_index_partition(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),add=require_integer_add(s),image=definition_symbol(s,"set.Image"),un=definition_symbol(s,"set.Union2"),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *total=A(add,R(X),R(Y)),*shift=A(image,U(succ,R(Y)),A(add,L(R(X)),B));
  return E(IMP(AND(U(nat,R(X)),U(nat,R(Y))),AND(U(nat,total),AND(EQ(A(un,R(X),shift),U(succ,total)),A(disjoint,R(X),shift)))));
}
static Symbol sum_index_left(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),add=require_integer_add(s);
  return E(IMP(AND(AND(U(nat,V0),U(nat,V1)),IN(R(Y),V0)),IN(R(Y),U(succ,A(add,V0,V1)))));
}
static Symbol sum_index_shift(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),add=require_integer_add(s),sub=require_integer_sub(s);
  const DefinitionExpr *shift=A(add,V0,R(Y));
  return E(IMP(AND(AND(U(nat,V0),U(nat,V1)),IN(R(Y),U(succ,V1))),AND(IN(shift,U(succ,A(add,V0,V1))),AND(NOT(IN(shift,V0)),EQ(A(sub,shift,V0),R(Y))))));
}
static Symbol sum_index_strict(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),add=require_integer_add(s);
  return E(IMP(AND(AND(U(nat,V0),U(nat,V1)),IN(R(Y),V1)),IN(A(add,V0,R(Y)),A(add,V0,V1))));
}
static Symbol natural_interval_inclusion(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),add=require_integer_add(s);
  const DefinitionExpr *sum=A(add,V0,V1);
  return E(IMP(AND(AND(U(nat,V0),U(nat,V1)),AND(U(nat,R(Y)),IN(sum,U(succ,R(Y))))),AND(SUBSET(sum,R(Y)),SUBSET(U(succ,sum),U(succ,R(Y))))));
}
static Symbol sum_index_successor(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),next=require_natural_successor(s),add=require_integer_add(s);
  return E(IMP(AND(U(nat,R(X)),U(nat,R(Y))),EQ(U(next,A(add,R(X),R(Y))),A(add,R(X),U(next,R(Y))))));
}
static Symbol separated_successor_pairs(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),upair=definition_symbol(s,"set.Upair"),disjoint=definition_symbol(s,"set.Disjoint");
  return E(IMP(AND(AND(U(nat,R(X)),U(nat,R(Y))),IN(U(succ,R(X)),R(Y))),A(disjoint,A(upair,R(X),U(succ,R(X))),A(upair,R(Y),U(succ,R(Y))))));
}

/* Named statements in the public catalogue. */
JORDAN_LAW("reflected-index-bounds","Reflection preserves a finite natural index interval",reflected_index_bounds);
JORDAN_LAW("reflected-index-involution","Reflecting a finite natural index twice returns the index",reflected_index_involution);
JORDAN_LAW("reflected-index-adjacency","Reflection reverses the two endpoints of a finite unit index step",reflected_index_adjacency);
JORDAN_LAW("sum-index-partition","A concatenation index domain is a disjoint translated interval",sum_index_partition);
JORDAN_LAW("sum-index-left","Prefix indices belong to the concatenated domain",sum_index_left);
JORDAN_LAW("sum-index-shift","Shifted suffix indices and inverse translation",sum_index_shift);
JORDAN_LAW("sum-index-strict","Translation preserves strict natural interval bounds",sum_index_strict);
JORDAN_LAW("natural-interval-inclusion","An interval ending within a natural domain stays inside it",natural_interval_inclusion);
JORDAN_LAW("sum-index-successor","Natural successor commutes with index translation",sum_index_successor);
JORDAN_LAW("separated-successor-pairs","Nonadjacent natural index edges have disjoint endpoint sets",separated_successor_pairs);
