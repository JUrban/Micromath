#include "internal.h"
#include "bulk-tables.h"
#include "structure.h"
#include "ordered-trees.h"
#include "definitions/pairs.h"
#define G(i) four_color_bulk_require(s,i)
static Symbol leaf(DefinitionState*s) {
 Operations o=operations(s);Symbol kp=require_kuratowski_pair(s);
 return E(A(kp,ZERO,R(X)));
}
static Symbol fork_tree(DefinitionState*s) {
 Operations o=operations(s);Symbol kp=require_kuratowski_pair(s);
 return E(A(kp,ONE,A(kp,R(X),R(Y))));
}
/* X=(node,valuation); Y binds one argument and returns
 * (default,(leafBody,joinBody)). All three branches evaluate an algebra body,
 * so context transport uses the same ctxKeep law for the complete algebra. */
static Symbol rule_body(DefinitionState*s) {
 Operations o=operations(s);Symbol up=require_kuratowski_unpair(s),kp=require_kuratowski_pair(s),
  at=require_graph_apply(s),let=definition_symbol(s,"context.Let");
 const DefinitionExpr *node=P0(R(X)),*graph=P1(R(X)),*decoded=U(up,node),
  *payload=P1(decoded),*children=U(up,payload),*left=P0(children),*right=P1(children);
 const DefinitionExpr *isleaf=EQ(node,A(kp,ZERO,payload)),
  *isfork=EQ(node,A(kp,ONE,A(kp,left,right)));
 return E(ITE(isleaf,A(let,payload,P0(P1(R(Y)))),
  ITE(isfork,A(let,PAIR(A(at,graph,left),A(at,graph,right)),P1(P1(R(Y)))),A(let,node,P0(R(Y))))));
}
static Symbol rule(DefinitionState*s) {
 static const DefinitionRecipe r={"definition.fourcolor.finite.bulkTreeRule.v2","bulkTreeRule",2,2,rule_body,NULL};
 return definition_require(s,&r);
}
Symbol four_color_bulk_rule_require(DefinitionState*s){return rule(s);}
/* Well-founded recursion specified by its unique graph on a set. This choice
 * definition needs no universes and imposes no new axiom. Its constructor and
 * readback theorems are the explicit deferred mathematical interface. */
Symbol four_color_bulk_predicate(DefinitionState*s) {
 Operations o=operations(s);Symbol tc=require_transitive_closure(s),single=definition_symbol(s,"set.Singleton"),
  fun=require_function(s),dom=require_function_domain(s),at=require_graph_apply(s),
  all=definition_symbol(s,"quant.AllImpl"),r=rule(s),keep=require_ctx_keep(s),
  comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
 Symbol domain=E(U(tc,U(single,R(X))));
 Symbol rows=E(A(all,IN(B,L(L(R(domain)))),
  EQ(A(at,L(B),B),A(r,PAIR(B,L(B)),A(comp,R(Y),U(keep,A(comp,R(tail),R(tail))))))));
 Symbol predicate=E(AND(U(fun,B),AND(EQ(U(dom,B),L(R(domain))),R(rows))));
 return predicate;
}
static Symbol fold_body(DefinitionState*s) {
 Symbol predicate=four_color_bulk_predicate(s),at=require_graph_apply(s),choose=definition_symbol(s,"quant.Choice");
 return E(A(at,U(choose,R(predicate)),R(X)));
}
static Symbol fold(DefinitionState*s) {
 static const DefinitionRecipe r={"definition.fourcolor.finite.bulkTreeFold.v2","bulkTreeFold",2,2,fold_body,NULL};
 return definition_require(s,&r);
}
Symbol four_color_bulk_fold_require(DefinitionState*s){return fold(s);}
static Symbol folded(DefinitionState*s,Symbol def,Symbol lf,Symbol join) {
 Operations o=operations(s);Symbol f=fold(s);
 return E(A(f,R(X),PAIR(R(def),PAIR(R(lf),R(join)))));
}
static Symbol values_body(DefinitionState*s) {
 Operations o=operations(s);Symbol lf=E(P1(B)),join=E(B);
 return folded(s,o.zero,lf,join);
}
static Symbol list_body(DefinitionState*s) {
 Operations o=operations(s);Symbol cons=require_list_cons(s),cat=require_list_concat(s);
 Symbol lf=E(A(cons,P1(B),ZERO)),join=E(A(cat,P0(B),P1(B)));
 return folded(s,o.zero,lf,join);
}
static Symbol read_body(DefinitionState*s) {
 Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT);
 Symbol lf=E(A(at,L(R(Y)),P0(B))),join=E(B);
 return folded(s,o.zero,lf,join);
}
static Symbol range_body(DefinitionState*s) {
 Operations o=operations(s);Symbol nat=require_to_nat(s),su=require_natural_successor(s);
 Symbol def=E(PAIR(ZERO,PAIR(ZERO,ZERO)));
 Symbol lf=E(PAIR(ONE,PAIR(U(nat,P0(B)),U(su,P0(B)))));
 const DefinitionExpr *a=P0(B),*b=P1(B);
 Symbol join=E(PAIR(AND(P0(a),AND(P0(b),EQ(P1(P1(a)),P0(P1(b))))),PAIR(P0(P1(a)),P1(P1(b)))));
 return folded(s,def,lf,join);
}
static Symbol valid_body(DefinitionState*s) {
 Operations o=operations(s);Symbol range=G(BT_RANGE);
 return E(AND(P0(U(range,R(X))),EQ(P0(P1(U(range,R(X)))),ZERO)));
}
Symbol four_color_bulk_require(DefinitionState*s,unsigned i) {
 static const DefinitionRecipe r[]={
  {"definition.fourcolor.bulk.leaf.v1","bulkTreeLeaf",1,0,leaf,NULL},
  {"definition.fourcolor.bulk.fork.v1","bulkTreeFork",2,0,fork_tree,NULL},
  {"definition.fourcolor.bulk.values.v2","bulkTreeValues",1,0,values_body,NULL},
  {"definition.fourcolor.bulk.list.v2","bulkTreeList",1,0,list_body,NULL},
  {"definition.fourcolor.bulk.read.v2","bulkTreeRead",2,0,read_body,NULL},
  {"definition.fourcolor.bulk.range.v2","bulkTreeRange",1,0,range_body,NULL},
  {"definition.fourcolor.bulk.valid.v2","bulkTreeValid",1,0,valid_body,NULL}};
 definitions_require(i<BT_COUNT,"bulk tree operation");return definition_require(s,&r[i]);
}

/* Numeric range of a nonempty list: (valid,(minimum,maximum)), inclusive.
 * Invalid/empty lists have valid=false. The summary is auxiliary evidence,
 * never a replacement for the list or its element multiplicities. */
static Symbol nr_leaf(DefinitionState*s) {
 Operations o=operations(s);Symbol nat=require_to_nat(s);
 return E(PAIR(EQ(R(X),U(nat,R(X))),PAIR(U(nat,R(X)),U(nat,R(X)))));
}
static Symbol nr_join(DefinitionState*s) {
 Operations o=operations(s);Symbol lt=four_color_structure_require(s,SC_LT);
 const DefinitionExpr *lo0=P0(P1(R(X))),*lo1=P0(P1(R(Y))),
  *hi0=P1(P1(R(X))),*hi1=P1(P1(R(Y)));
 return E(PAIR(AND(P0(R(X)),P0(R(Y))),
  PAIR(ITE(A(lt,lo0,lo1),lo0,lo1),ITE(A(lt,hi0,hi1),hi1,hi0))));
}
static Symbol nr_range(DefinitionState*s) {
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),len=require_list_length(s),
  at=four_color_structure_require(s,SC_AT),sub=four_color_structure_require(s,SC_SUB),su=require_natural_successor(s),
  lf=four_color_numeric_range_require(s,NR_LEAF),join=four_color_numeric_range_require(s,NR_JOIN);
 Symbol first=E(U(lf,A(at,R(X),ZERO)));
 Symbol step=E(A(join,P1(B),U(lf,A(at,L(R(X)),U(su,P0(B))))));
 return E(ITE(EQ(U(len,R(X)),ZERO),PAIR(ZERO,PAIR(ZERO,ZERO)),
  A(rec,PAIR(R(first),A(sub,U(len,R(X)),U(su,ZERO))),R(step))));
}
Symbol four_color_numeric_range_require(DefinitionState*s,unsigned i) {
 static const DefinitionRecipe r[]={
  {"definition.fourcolor.numeric-range.leaf.v1","numericRangeLeaf",1,0,nr_leaf,NULL},
  {"definition.fourcolor.numeric-range.join.v1","numericRangeJoin",2,0,nr_join,NULL},
  {"definition.fourcolor.numeric-range.list.v1","listNumericRange",1,0,nr_range,NULL}};
 definitions_require(i<NR_COUNT,"numeric range operation");return definition_require(s,&r[i]);
}

/* Strict increasing order includes natural-valuedness. Lists are totalized by
 * length/lookup; the empty list is strictly sorted. */
static Symbol numeric_sorted(DefinitionState*s) {
 Operations o=operations(s);Symbol all=definition_symbol(s,"quant.AllImpl"),len=require_list_length(s),
  nat=require_to_nat(s),su=require_natural_successor(s),at=four_color_structure_require(s,SC_AT),
  sub=four_color_structure_require(s,SC_SUB),lt=four_color_structure_require(s,SC_LT);
 const DefinitionExpr *value=A(at,L(R(X)),B),*prev=A(at,L(R(X)),A(sub,B,U(su,ZERO)));
 return E(A(all,IN(B,L(U(len,R(X)))),AND(EQ(value,U(nat,value)),OR(EQ(B,ZERO),A(lt,prev,value)))));
}
Symbol four_color_numeric_sorted_require(DefinitionState*s) {
 static const DefinitionRecipe r={"definition.fourcolor.numeric-sorted.v1","numericStrictSorted",1,0,numeric_sorted,NULL};
 return definition_require(s,&r);
}

/* Reindexing witness D=(original,(view,(permutation,inverse))). Rows certify
 * the actual lookup equations, not a host-side claim that sorting succeeded. */
static Symbol sv_row(DefinitionState*s) {
 Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),len=require_list_length(s);
 const DefinitionExpr *data=R(Y),*original=P0(data),*view=P0(P1(data)),
  *perm=P0(P1(P1(data))),*inverse=P1(P1(P1(data))),*j=A(at,perm,R(X));
 return E(AND(A(lt,j,U(len,original)),AND(EQ(A(at,inverse,j),R(X)),EQ(A(at,view,R(X)),A(at,original,j)))));
}
static Symbol sv_all(DefinitionState*s) {
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),row=four_color_sorted_view_require(s,SV_ROW);
 Symbol body=E(AND(P1(B),A(row,P0(B),L(R(Y)))));
 return E(A(rec,PAIR(ONE,R(X)),R(body)));
}
static Symbol sv_check(DefinitionState*s) {
 Operations o=operations(s);Symbol len=require_list_length(s),all=four_color_sorted_view_require(s,SV_ALL);
 const DefinitionExpr *data=R(X),*n=U(len,P0(data)),*view=P0(P1(data)),
  *perm=P0(P1(P1(data))),*inverse=P1(P1(P1(data)));
 return E(AND(EQ(U(len,view),n),AND(EQ(U(len,perm),n),AND(EQ(U(len,inverse),n),A(all,n,data)))));
}
Symbol four_color_sorted_view_require(DefinitionState*s,unsigned i) {
 static const DefinitionRecipe r[]={
  {"definition.fourcolor.sorted-view.row.v1","sortedViewRow",2,0,sv_row,NULL},
  {"definition.fourcolor.sorted-view.all.v1","sortedViewRows",2,0,sv_all,NULL},
  {"definition.fourcolor.sorted-view.check.v1","sortedViewCheck",1,0,sv_check,NULL}};
 definitions_require(i<SV_COUNT,"sorted view operation");return definition_require(s,&r[i]);
}

/* One certificate records strict sortedness and the two endpoints together.
 * On failure the endpoints need not be extrema; only a true flag licenses use.
 * Empty is invalid (numericStrictSorted itself still accepts the empty list). */
static Symbol ns_join(DefinitionState*s) {
 Operations o=operations(s);Symbol lt=four_color_structure_require(s,SC_LT);
 return E(PAIR(AND(P0(R(X)),AND(P0(R(Y)),A(lt,P1(P1(R(X))),P0(P1(R(Y)))))),
  PAIR(P0(P1(R(X))),P1(P1(R(Y))))));
}
static Symbol ns_summary(DefinitionState*s) {
 Operations o=operations(s);Symbol fold=four_color_summary_require(s,GS_FOLD),model=four_color_summary_model(s,OK_NAT);
 return E(A(fold,R(X),R(model)));
}

Symbol four_color_sorted_summary_require(DefinitionState*s,unsigned i) {
 static const DefinitionRecipe r[]={
  {"definition.fourcolor.sorted-summary.join.v1","sortedSummaryJoin",2,0,ns_join,NULL},
  {"definition.fourcolor.sorted-summary.list.v1","listSortedSummary",1,0,ns_summary,NULL}};
 definitions_require(i<NS_COUNT,"sorted summary operation");return definition_require(s,&r[i]);
}

/* Zero-count predicate, kept in the exact shape used by structural HAS tests.
 * A positive membership witness proves this false without evaluating a count. */
static Symbol list_absent(DefinitionState*s) {
 Operations o=operations(s);Symbol count=four_color_structure_require(s,SC_COUNT),len=require_list_length(s);
 return E(EQ(A(count,U(len,R(X)),PAIR(R(X),R(Y))),ZERO));
}
Symbol four_color_list_absent_require(DefinitionState*s) {
 static const DefinitionRecipe r={"definition.fourcolor.list-absent.v1","listAbsent",2,0,list_absent,NULL};
 return definition_require(s,&r);
}
