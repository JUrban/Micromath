#include "internal.h"
#include "decoded.h"
#include "masks.h"
#include "witnesses.h"

static Symbol family(DefinitionState*s) {
  Operations o=operations(s);Symbol ring=require_diagram_code_ring(s),len=require_list_length(s),
    closed=require_kempe_closed(s),decode=require_diagram_decode(s),ext=require_diagram_extension_at_trace(s);
  const DefinitionExpr *n=U(len,U(ring,R(X)));
  return E(CHOOSE(AND(A(closed,L(n),B),
    AND(IN(L(R(Y)),B),AI(IN(B,L(B)),NOT(A(ext,L(L(U(decode,R(X)))),B)))))));
}
GET(require_diagram_bad_family,"diagramBadFamily",2,family)
static Symbol matching(DefinitionState*s) {
  Operations o=operations(s);Symbol family=require_diagram_bad_family(s),active=require_trace_active(s),
    card=require_nat_cardinality(s),matching=require_noncrossing_matching(s),selected=require_matching_selection(s),flip=require_trace_flip(s);
  const DefinitionExpr *k=U(card,A(active,V1,R(Y))),*p=A(family,V0,V1);
  return E(CHOOSE(AND(A(matching,L(k),B),
    AI(A(selected,L(B),B),IN(A(flip,L(L(V1)),PAIR(L(L(R(Y))),B)),L(L(p)))))));
}
GET(require_diagram_bad_matching,"diagramBadMatching",2,matching)
/* X=(n,i), Y=matching. Prepend columns n-1 down to i+1. */
static Symbol matrix_row(DefinitionState*s) {
  Operations o=operations(s);Symbol rev=require_color_reverse_index(s),rec=require_natural_recursion(s),at=require_graph_apply(s);
  const DefinitionExpr *j=A(rev,L(V0),P0(B));
  return E(A(rec,PAIR(ZERO,A(rev,V0,V1)),PAIR(EQ(A(at,L(R(Y)),L(V1)),j),P1(B))));
}
static GET(require_matrix_row,"colorMatchingMatrixRow",2,matrix_row)
static Symbol matrix(DefinitionState*s) {
  Operations o=operations(s);Symbol rev=require_color_reverse_index(s),rec=require_natural_recursion(s),row=require_matrix_row(s),nat=require_to_nat(s);
  const DefinitionExpr *n=U(nat,R(X)),*i=A(rev,L(n),P0(B));
  /* naturalRecursion already totalizes its count; avoid a second toNat there. */
  return E(A(rec,PAIR(ZERO,R(X)),PAIR(A(row,PAIR(L(n),i),L(R(Y))),P1(B))));
}
GET(require_color_matching_matrix,"colorMatchingMatrix",2,matrix)
Symbol require_diagram_matching_witness(DefinitionState*s,unsigned d) {
  definitions_require(d>=1&&d<=3,"matching witness direction");
  Operations o=operations(s);Symbol matching=require_diagram_bad_matching(s),matrix=require_color_matching_matrix(s),
    active=require_trace_active(s),card=require_nat_cardinality(s),succ=require_successor(s);
  Symbol direction=d==1?o.one:definition_symbol(s,"set.Two");
  if(d==3)direction=definition_unary(s,succ,direction);
  const DefinitionExpr *code=P0(V0),*trace=V1;
  return E(A(matrix,U(card,A(active,trace,R(direction))),A(matching,PAIR(code,trace),R(direction))));
}
