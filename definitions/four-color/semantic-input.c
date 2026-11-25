#include "internal.h"
#include "semantic-input.h"
#include "encoding.h"
#include "structure.h"
#include "decoded.h"
#include "color-constraints.h"
static Symbol field(DefinitionState*s,Symbol base,unsigned n) {
  Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
  while(n--)base=definition_unary(s,p1,base);
  return definition_unary(s,p0,base);
}
static Symbol edge_query(DefinitionState*s) {
  Operations o=operations(s);Symbol ds=E(P0(R(X))),reps=field(s,ds,SC_REPS),neighbors=field(s,ds,SC_NEIGHBORS);
  Symbol len=require_list_length(s),at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),count=four_color_structure_require(s,SC_LIST_COUNT);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*row=A(at,R(neighbors),a);
  return E(AND(A(lt,a,U(len,R(reps))),AND(A(lt,b,U(len,R(reps))),NOT(EQ(A(count,row,b),ZERO)))));
}
GET(require_encoding_edge_query,"encodingEdgeQuery",2,edge_query)
static Symbol contract_query(DefinitionState*s) {
  Operations o=operations(s);Symbol ds=E(P0(R(X))),contracts=field(s,ds,SC_CONTRACT_LABELS);
  Symbol len=require_list_length(s),count=four_color_encoding_require(s,AD_EDGE_MATCH_COUNT);
  return E(NOT(EQ(A(count,U(len,R(contracts)),PAIR(R(Y),R(contracts))),ZERO)));
}
GET(require_encoding_contract_query,"encodingContractQuery",2,contract_query)
static Symbol edge_rule(DefinitionState*s) {
  Operations o=operations(s);Symbol structural=four_color_structure_require(s,SC_CHECK),conclusion=four_color_encoding_require(s,AD_CONCLUSION),query=require_encoding_edge_query(s),contract_query=require_encoding_contract_query(s),
    graph=require_diagram_code_graph(s),cset=four_color_encoding_require(s,AD_CONTRACT_SET),coloring=require_graph_contract_coloring(s),
    at=four_color_structure_require(s,SC_AT),apply=require_graph_apply(s),color=require_to_four_color(s);
  const DefinitionExpr *data=V0,*indices=V1,*payload=P1(P1(P1(data))),*names=P0(P1(data));
  const DefinitionExpr *a=U(color,A(apply,R(Y),A(at,names,P0(indices)))),*b=U(color,A(apply,R(Y),A(at,names,P1(indices))));
  /* The structural check supplies bounded contraction endpoints. Encoding
   * equality alone is insufficient: an out-of-domain graphApply value could
   * otherwise coincide with a genuine vertex name. */
  const DefinitionExpr *premise=AND(AND(U(structural,P0(data)),U(conclusion,data)),A(query,data,indices));
  const DefinitionExpr *guard=A(coloring,PAIR(U(graph,P0(payload)),U(cset,P1(payload))),R(Y));
  return E(IMP(premise,IMP(guard,EQ(EQ(a,b),A(contract_query,data,indices)))));
}
GET(require_encoding_color_edge_rule,"encodingColorEdgeRule",2,edge_rule)

static Symbol interval(DefinitionState*s) {
  Operations o=operations(s);Symbol nat=require_to_nat(s),at=four_color_structure_require(s,SC_AT),
    apply=require_graph_apply(s),color=require_to_four_color(s);
  return E(EA(AND(IN(B,L(U(nat,P1(V1)))),NOT(IN(B,L(U(nat,P0(V1)))))),
    EQ(U(color,A(apply,L(P0(R(Y))),A(at,L(V0),B))),L(U(color,P1(R(Y)))))));
}
GET(require_palette_interval,"paletteInterval",2,interval)
static Symbol interval_step(DefinitionState*s) {
  Operations o=operations(s);Symbol nat=require_to_nat(s),succ=require_natural_successor(s),
    at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
    apply=require_graph_apply(s),color=require_to_four_color(s),interval=require_palette_interval(s);
  const DefinitionExpr *lo=U(nat,P0(V1)),*hi=U(nat,P1(V1));
  return E(ITE(A(lt,lo,hi),
    OR(EQ(U(color,A(apply,P0(R(Y)),A(at,V0,lo))),U(color,P1(R(Y)))),
       A(interval,PAIR(V0,PAIR(U(succ,lo),hi)),R(Y))),ZERO));
}
GET(require_palette_interval_step,"paletteIntervalStep",2,interval_step)
static Symbol interval_rule(DefinitionState*s) {
  Operations o=operations(s);Symbol nat=require_to_nat(s),len=require_list_length(s),
    at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
    apply=require_graph_apply(s),color=require_to_four_color(s),interval=require_palette_interval(s),
    normal=require_palette_normal(s),two=definition_symbol(s,"set.Two"),succ=require_successor(s),three=E(U(succ,R(two)));
  const DefinitionExpr *i=U(nat,V1),*c=U(color,A(apply,R(Y),A(at,V0,i))),*range=PAIR(V0,PAIR(ZERO,i));
  return E(IMP(A(lt,i,U(len,V0)),IMP(A(normal,V0,R(Y)),
    AND(IMP(EQ(c,ONE),A(interval,range,PAIR(R(Y),ZERO))),
      AND(IMP(EQ(c,R(two)),A(interval,range,PAIR(R(Y),ONE))),
          IMP(EQ(c,R(three)),A(interval,range,PAIR(R(Y),R(two)))))))));
}
GET(require_palette_interval_rule,"paletteIntervalRule",2,interval_rule)
