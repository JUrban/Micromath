#include "internal.h"
#include "color-constraints.h"
#include "decoded.h"

static Symbol contracted(DefinitionState *s) {
  Operations o=operations(s);Symbol at=require_graph_apply(s),color=require_to_four_color(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *u=P0(B),*v=P1(B),*edge=A(upair,u,v);
  /* Every actual edge identifies its ends iff it is contracted. */
  return E(AI(IN(edge,L(P1(V0))),
    EQ(EQ(U(color,A(at,L(R(Y)),u)),U(color,A(at,L(R(Y)),v))),IN(edge,L(V1)))));
}
GET(require_graph_contract_coloring,"graphContractColoring",2,contracted)

static Symbol seen(DefinitionState *s) {
  Operations o=operations(s);Symbol list=require_to_list(s),nat=require_to_nat(s),at=require_graph_apply(s),color=require_to_four_color(s);
  return E(EA(IN(B,L(U(nat,V1))),
    EQ(U(color,A(at,L(P0(R(Y))),A(at,L(U(list,V0)),B))),L(U(color,P1(R(Y)))))));
}
GET(require_palette_seen_before,"paletteSeenBefore",2,seen)

static Symbol prefix(DefinitionState *s) {
  Operations o=operations(s);Symbol list=require_to_list(s),nat=require_to_nat(s),at=require_graph_apply(s),color=require_to_four_color(s),seen=require_palette_seen_before(s);
  Symbol two=definition_symbol(s,"set.Two"),succ=require_successor(s),three=E(U(succ,R(two)));
  const DefinitionExpr *c=U(color,A(at,R(Y),A(at,U(list,V0),U(nat,V1))));
  /* Exactly the lex-leader clauses emitted by diagram-certificate.cpp:
   * observing color k>0 requires an earlier occurrence of k-1. */
  return E(AND(IMP(EQ(c,ONE),A(seen,R(X),PAIR(R(Y),ZERO))),
    AND(IMP(EQ(c,R(two)),A(seen,R(X),PAIR(R(Y),ONE))),
        IMP(EQ(c,R(three)),A(seen,R(X),PAIR(R(Y),R(two)))))));
}
GET(require_palette_prefix,"palettePrefix",2,prefix)

static Symbol normal(DefinitionState *s) {
  Operations o=operations(s);Symbol length=require_list_length(s),prefix=require_palette_prefix(s);
  return E(AI(IN(B,L(U(length,R(X)))),A(prefix,PAIR(L(R(X)),B),L(R(Y)))));
}
GET(require_palette_normal,"paletteNormal",2,normal)

static Symbol first_key(DefinitionState *s) {
  Operations o=operations(s);Symbol len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),
    color=require_to_four_color(s),minimum=require_membership_minimum(s),add=require_integer_add(s);
  const DefinitionExpr *n=U(len,V0),*word=U(norm,V0);
  const DefinitionExpr *seen=EQ(U(color,A(at,L(V1),A(at,L(word),B))),L(R(Y)));
  Symbol predicate=E(AND(IN(B,L(n)),seen));
  return E(ITE(EX(R(predicate)),U(minimum,R(predicate)),A(add,n,R(Y))));
}
GET(require_palette_first_key,"paletteFirstKey",2,first_key)

static Symbol key_rank(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),four=require_four_colors(s),card=require_nat_cardinality(s),
    key=require_palette_first_key(s);
  return E(U(card,A(select,R(four),IN(A(key,L(R(X)),B),L(A(key,R(X),R(Y)))))));
}
GET(require_palette_key_rank,"paletteKeyRank",2,key_rank)

static Symbol first_permutation(DefinitionState *s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),four=require_four_colors(s),rank=require_palette_key_rank(s);
  return E(A(graph,R(four),A(rank,L(R(X)),B)));
}
GET(require_palette_first_permutation,"paletteFirstPermutation",1,first_permutation)

static Symbol order_coloring(DefinitionState *s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),range=require_function_image(s),norm=require_to_list(s),
    rename=require_palette_first_permutation(s),at=require_graph_apply(s),color=require_to_four_color(s),
    join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *domain=A(join,V0,U(range,U(norm,V1))),*perm=U(rename,PAIR(V1,R(Y)));
  return E(A(graph,domain,A(at,L(perm),U(color,A(at,L(R(Y)),B)))));
}
GET(require_palette_order_coloring,"paletteOrderColoring",2,order_coloring)

static Symbol candidate(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_diagram_code_valid(s),graph=require_diagram_code_graph(s),decode=require_diagram_decode(s),
    contract=require_graph_contract_coloring(s),palette=require_palette_normal(s),trace=require_diagram_trace(s),
    ring=require_diagram_code_ring(s),length=require_list_length(s),space=require_trace_space(s),good=require_diagram_code_good(s);
  const DefinitionExpr *t=A(trace,U(decode,V0),R(Y));
  return E(AND(U(valid,V0),
    AND(A(contract,PAIR(U(graph,V0),P0(V1)),R(Y)),
      AND(A(palette,P1(V1),R(Y)),
        AND(IN(t,U(space,U(length,U(ring,V0)))),NOT(A(good,V0,t)))))));
}
GET(require_diagram_color_candidate,"diagramColorCandidate",2,candidate)
