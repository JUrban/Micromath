#include "internal.h"
#include "structure.h"
#include "encoding.h"
#include "bulk-tables.h"
#include "ordered-trees.h"
#define G(i) four_color_ordered_require(s,i)
static Symbol bit_scan(DefinitionState*s) {
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),sub=four_color_structure_require(s,SC_SUB),su=require_natural_successor(s);
 const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*j=A(sub,L(U(len,a)),U(su,P0(B))),*av=A(at,L(a),j),*bv=A(at,L(b),j);
 Symbol step=E(ITE(A(lt,j,L(U(len,b))),ITE(EQ(av,bv),P1(B),AND(EQ(av,ZERO),EQ(bv,ONE))),ZERO));
 return E(A(rec,PAIR(A(lt,U(len,a),U(len,b)),R(X)),R(step)));
}
static Symbol bit_less(DefinitionState*s){Operations o=operations(s);Symbol scan=G(OT_BIT_SCAN),len=require_list_length(s);return E(A(scan,U(len,R(X)),PAIR(R(X),R(Y))));}
static Symbol edge_less(DefinitionState*s){Operations o=operations(s);Symbol lt=four_color_structure_require(s,SC_LT);return E(OR(A(lt,P0(R(X)),P0(R(Y))),AND(EQ(P0(R(X)),P0(R(Y))),A(lt,P1(R(X)),P1(R(Y))))));}
static Symbol name_less(DefinitionState*s){Operations o=operations(s);Symbol less=G(OT_BIT_LESS);const DefinitionExpr *a=P1(R(X)),*b=P1(R(Y));return E(OR(AND(EQ(P0(R(X)),ZERO),EQ(P0(R(Y)),ONE)),AND(EQ(P0(R(X)),P0(R(Y))),OR(A(less,P0(a),P0(b)),AND(EQ(P0(a),P0(b)),A(less,P1(a),P1(b)))))));}
static Symbol intersection(DefinitionState*s){Operations o=operations(s);Symbol inter=four_color_structure_require(s,SC_INTER),len=require_list_length(s);return E(A(inter,U(len,R(X)),PAIR(R(X),R(Y))));}
/* Shape-preserving maps; constructor laws reuse balanced subtrees. Edge keys
 * project both endpoints, without assuming pair eta for arbitrary objects. */
static Symbol projected_keys(DefinitionState*s,bool edges){
 Operations o=operations(s);Symbol map=require_list_map(s);
 return E(A(map,R(X),edges?PAIR(P0(B),P1(B)):P0(B)));
}
static Symbol group_keys(DefinitionState*s){return projected_keys(s,false);}
static Symbol edge_keys(DefinitionState*s){return projected_keys(s,true);}
static Symbol natural_keys(DefinitionState*s){
 Operations o=operations(s);Symbol map=require_list_map(s),nat=require_to_nat(s);
 return E(A(map,R(X),U(nat,B)));
}
Symbol four_color_natural_keys_require(DefinitionState*s){
 static const DefinitionRecipe r={"definition.fourcolor.natural-keys.v1","listNaturalKeys",1,0,natural_keys,NULL};
 return definition_require(s,&r);
}
static Symbol count_same(DefinitionState*s){
 Operations o=operations(s);Symbol all=definition_symbol(s,"quant.All"),
  count=four_color_structure_require(s,SC_LIST_COUNT);
 return E(U(all,EQ(A(count,L(R(X)),B),A(count,L(R(Y)),B))));
}
Symbol four_color_list_count_same_require(DefinitionState*s){
 static const DefinitionRecipe r={"definition.fourcolor.list-count-same.v1","listCountSame",2,0,count_same,NULL};
 return definition_require(s,&r);
}
static Symbol indexed_cover(DefinitionState*s){
 Operations o=operations(s);Symbol all=definition_symbol(s,"quant.AllImpl"),len=require_list_length(s),
  count=four_color_structure_require(s,SC_LIST_COUNT),at=four_color_structure_require(s,SC_AT),
  add=four_color_structure_require(s,SC_ADD);
 const DefinitionExpr *offset=P0(R(X)),*list=P1(R(X)),
  *entry=PAIR(A(add,L(offset),B),A(at,L(list),B));
 return E(A(all,IN(B,L(U(len,list))),NOT(EQ(A(count,L(R(Y)),entry),ZERO))));
}
static Symbol indexed_values(DefinitionState*s){
 Operations o=operations(s);Symbol map=require_list_map(s);
 return E(A(map,R(X),P1(B)));
}
Symbol four_color_indexed_view_require(DefinitionState*s,unsigned i){
 static const DefinitionRecipe r[]={
  {"definition.fourcolor.indexed-cover.v1","indexedCover",2,0,indexed_cover,NULL},
  {"definition.fourcolor.indexed-values.v1","indexedValues",1,0,indexed_values,NULL}};
 definitions_require(i<IV_OPS,"indexed view operation");return definition_require(s,&r[i]);
}
static Symbol projected_count(DefinitionState*s,bool edges){
 Operations o=operations(s);Symbol count=four_color_encoding_require(s,edges?AD_EDGE_MATCH_COUNT:AD_GROUP_MEMBER_COUNT),len=require_list_length(s);
 return E(A(count,U(len,R(X)),PAIR(R(Y),R(X))));
}
static Symbol group_count(DefinitionState*s){return projected_count(s,false);}
static Symbol edge_count(DefinitionState*s){return projected_count(s,true);}
Symbol four_color_ordered_require(DefinitionState*s,unsigned i){
 static const DefinitionRecipe r[]={
  {"definition.fourcolor.order.bit-scan.v1","bitOrderScan",2,0,bit_scan,NULL},
  {"definition.fourcolor.order.bits.v1","bitListLess",2,0,bit_less,NULL},
  {"definition.fourcolor.order.edges.v1","edgeKeyLess",2,0,edge_less,NULL},
  {"definition.fourcolor.order.names.v1","nameKeyLess",2,0,name_less,NULL},
  {"definition.fourcolor.intersection.v1","listIntersectionCount",2,0,intersection,NULL},
  {"definition.fourcolor.group-keys.v1","listGroupKeys",1,0,group_keys,NULL},
  {"definition.fourcolor.edge-keys.v1","listEdgeKeys",1,0,edge_keys,NULL},
  {"definition.fourcolor.group-count.v1","listGroupCount",2,0,group_count,NULL},
  {"definition.fourcolor.edge-count.v1","listEdgeCount",2,0,edge_count,NULL}};
 definitions_require(i<OT_OPS,"ordered operation");return definition_require(s,&r[i]);
}
static Symbol order(DefinitionState*s,unsigned kind){return kind==OK_NAT?four_color_structure_require(s,SC_LT):G(kind==OK_EDGE?OT_EDGE_LESS:OT_NAME_LESS);}
static Symbol join(DefinitionState*s,unsigned kind){Operations o=operations(s);Symbol less=order(s,kind);return E(PAIR(AND(P0(R(X)),AND(P0(R(Y)),A(less,P1(P1(R(X))),P0(P1(R(Y)))))),PAIR(P0(P1(R(X))),P1(P1(R(Y))))));}
static Symbol summary(DefinitionState*s,unsigned kind){
 Operations o=operations(s);Symbol fold=four_color_summary_require(s,GS_FOLD),model=four_color_summary_model(s,kind);
 return E(A(fold,R(X),R(model)));
}

static Symbol select_order(DefinitionState*s,unsigned kind,bool max){Operations o=operations(s);Symbol less=order(s,kind);return E(ITE(A(less,R(X),R(Y)),R(max?Y:X),R(max?X:Y)));}
#define BUILD(k) \
static Symbol join##k(DefinitionState*s){return join(s,k);} \
static Symbol summary##k(DefinitionState*s){return summary(s,k);} \
static Symbol min##k(DefinitionState*s){return select_order(s,k,false);} \
static Symbol max##k(DefinitionState*s){return select_order(s,k,true);}
BUILD(0) BUILD(1) BUILD(2)
#define ROW(k,n) \
{{"definition.fourcolor.order." n ".join.v1",n "OrderJoin",2,0,join##k,NULL}, \
 {"definition.fourcolor.order." n ".summary.v1",n "OrderSummary",1,0,summary##k,NULL}, \
 {"definition.fourcolor.order." n ".min.v1",n "KeyMin",2,0,min##k,NULL}, \
 {"definition.fourcolor.order." n ".max.v1",n "KeyMax",2,0,max##k,NULL}}
Symbol four_color_ordered_summary_require(DefinitionState*s,unsigned kind,unsigned op){
 static const DefinitionRecipe r[OK_KINDS][OS_OPS]={ROW(0,"natural"),ROW(1,"edge"),ROW(2,"name")};
 definitions_require(kind<OK_KINDS&&op<OS_OPS,"ordered summary operation");
 /* Preserve the already cached numeric summary rather than build a second one. */
 if(kind==OK_NAT&&op<=OS_SUMMARY)return four_color_sorted_summary_require(s,op==OS_JOIN?NS_JOIN:NS_SUMMARY);
 return definition_require(s,&r[kind][op]);
}

/* The comparator may be arbitrary. This join records just adjacent tests;
 * order soundness is a separate mathematical obligation. */
static Symbol generic_join(DefinitionState*s){
 Operations o=operations(s);Symbol let=definition_symbol(s,"context.Let");
 const DefinitionExpr *a=P0(R(X)),*b=P1(R(X)),
  *compare=A(let,PAIR(P1(P1(a)),P0(P1(b))),R(Y));
 return E(PAIR(AND(P0(a),AND(P0(b),compare)),PAIR(P0(P1(a)),P1(P1(b)))));
}
static Symbol generic_fold(DefinitionState*s){
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),len=require_list_length(s),
  at=four_color_structure_require(s,SC_AT),sub=four_color_structure_require(s,SC_SUB),
  su=require_natural_successor(s),join=four_color_summary_require(s,GS_JOIN),
  let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),
  tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s);
 const DefinitionExpr *leaf=P0(R(Y)),*less=P1(R(Y)),*shift=U(keep,R(tail)),
  *next=A(let,A(at,L(R(X)),U(su,P0(B))),A(comp,leaf,shift));
 Symbol step=E(A(join,PAIR(P1(B),next),A(comp,less,shift)));
 const DefinitionExpr *first=A(let,A(at,R(X),ZERO),leaf);
 return E(ITE(EQ(U(len,R(X)),ZERO),PAIR(ZERO,PAIR(ZERO,ZERO)),
  A(rec,PAIR(first,A(sub,U(len,R(X)),U(su,ZERO))),R(step))));
}
/* Successful summaries must describe the original objects. Rounding is
 * explicit: queries use these Boolean values as ite conditions. All blocks
 * quantify once, with triples packed into a pair for transitivity. */
static Symbol generic_faithful(DefinitionState*s){
 Operations o=operations(s);Symbol all=definition_symbol(s,"quant.All"),
  round=definition_symbol(s,"ite.RoundBool"),let=definition_symbol(s,"context.Let"),
  comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),
  keep=require_ctx_keep(s);
 const DefinitionExpr *leafBody=A(comp,R(X),U(keep,R(tail))),
  *leaf=A(let,B,leafBody);
 return E(U(all,IMP(U(round,P0(leaf)),
  AND(EQ(P0(P1(leaf)),B),EQ(P1(P1(leaf)),B)))));
}
static Symbol generic_strict_order(DefinitionState*s){
 Operations o=operations(s);Symbol all=definition_symbol(s,"quant.All"),
  round=definition_symbol(s,"ite.RoundBool"),let=definition_symbol(s,"context.Let"),
  comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),
  keep=require_ctx_keep(s);
 const DefinitionExpr *lessBody=A(comp,R(X),U(keep,R(tail))),
  *a=P0(B),*b=P0(P1(B)),*c=P1(P1(B)),
  *irreflexive=U(all,NOT(U(round,A(let,PAIR(B,B),lessBody)))),
  *transitive=U(all,IMP(AND(U(round,A(let,PAIR(a,b),lessBody)),
    U(round,A(let,PAIR(b,c),lessBody))),U(round,A(let,PAIR(a,c),lessBody))));
 return E(AND(irreflexive,transitive));
}
static Symbol generic_valid(DefinitionState*s){
 Operations o=operations(s);
 Symbol faithful=four_color_summary_require(s,GS_FAITHFUL),
  strict=four_color_summary_require(s,GS_STRICT_ORDER);
 return E(AND(U(faithful,P0(R(X))),U(strict,P1(R(X)))));
}
Symbol four_color_summary_require(DefinitionState*s,unsigned i){
 static const DefinitionRecipe r[]={
  {"definition.fourcolor.summary.join.v1","adjacentSummaryJoin",2,2,generic_join,NULL},
  {"definition.fourcolor.summary.fold.v1","adjacentSummaryFold",2,0,generic_fold,NULL},
  {"definition.fourcolor.summary.valid.v2","validSummaryModel",1,0,generic_valid,NULL},
  {"definition.fourcolor.summary.faithful.v1","faithfulSummaryLeaf",1,1,generic_faithful,NULL},
  {"definition.fourcolor.summary.strict-order.v1","strictSummaryOrder",1,1,generic_strict_order,NULL}};
 definitions_require(i<GS_OPS,"generic summary operation");return definition_require(s,&r[i]);
}
Symbol four_color_summary_model(DefinitionState*s,unsigned kind){
 Operations o=operations(s);definitions_require(kind<OK_KINDS,"summary model kind");
 Symbol less=order(s,kind),leaf;
 if(kind==OK_NAT){Symbol f=four_color_numeric_range_require(s,NR_LEAF);leaf=E(U(f,B));}
 else leaf=E(PAIR(ONE,PAIR(B,B)));
 Symbol comparison=E(A(less,P0(B),P1(B)));
 return E(PAIR(R(leaf),R(comparison)));
}
