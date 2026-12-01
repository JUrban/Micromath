#include "lists.h"
#include "cardinals.h"
#include "auxiliary.h"
#include "arithmetic.h"
#include "functions.h"
#include "set-theory.h"
#include <string.h>
#define R(x) (&(DefinitionExpr){(x), NULL, NULL})
#define A(f, x, y) (&(DefinitionExpr){(f), (x), (y)})
#define U(f, x) A(f, x, NULL)
#define E(x) definition_expression(s, x)
#define B R(o.bvar)
#define L(x) U(o.lift, x)
#define AND(x, y) A(o.and, x, y)
#define EQ(x, y) A(o.eq, x, y)
#define IMP(x, y) A(o.impl, x, y)
#define IN(x, y) A(o.in, x, y)
#define PAIR(x, y) A(o.pair, x, y)
#define ITE(c, a, b) A(o.ite, c, PAIR(a, b))
#define P0(x) U(o.p0,x)
#define P1(x) U(o.p1,x)
#define V0 U(o.p0, R(X))
#define V1 U(o.p1, R(X))
#define ZERO R(o.zero)
#define ONE R(o.one)
typedef struct {
  Symbol and, eq, impl, in, pair, ite, p0, p1, zero, one, bvar, lift;
} Operations;
static Operations operations(DefinitionState *s) {
#define S(k) definition_symbol(s, k)
  return (Operations){S("bool.And"),  S("eq.Eq"),         S("bool.Impl"),
                      S("set.In"),    S("bool.Pair"),     S("ite.Ite"),
                      S("bool.P0"),   S("bool.P1"),       S("bool.False"),
                      S("bool.True"), S("context.Bvar0"), S("context.Lift")};
#undef S
}
#define GET(fn, name, arity, build)                                            \
  Symbol fn(DefinitionState *s) {                                              \
    static const DefinitionRecipe r = {                                        \
        "definition.lists." name ".v1", name, arity, 0, build, NULL};          \
    return definition_require(s, &r);                                          \
  }
static Symbol natural_and_fold(DefinitionState *s) {
  Operations o=operations(s);
  Symbol rec=require_natural_recursion(s),normal=require_to_nat(s),
    keep=require_ctx_keep(s),comp=definition_symbol(s,"context.Comp"),
    tail=definition_symbol(s,"context.Tail"),let=definition_symbol(s,"context.Let");
  return E(A(rec,PAIR(ONE,U(normal,R(X))),
    AND(P1(B),A(let,P0(B),A(comp,R(Y),U(keep,R(tail)))))));
}
Symbol require_natural_and_fold(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.lists.naturalAndFold.v1",
    "naturalAndFold",2,2,natural_and_fold,NULL};
  return definition_require(s,&r);
}
static Symbol natural_and_zero(DefinitionState*s) {
  Operations o=operations(s);Symbol fold=require_natural_and_fold(s);
  return E(EQ(A(fold,ZERO,R(Y)),ONE));
}
static Symbol natural_and_successor(DefinitionState*s) {
  Operations o=operations(s);Symbol fold=require_natural_and_fold(s),nat=require_natural(s),
    succ=require_successor(s),let=definition_symbol(s,"context.Let");
  return E(IMP(U(nat,R(X)),EQ(A(fold,U(succ,R(X)),R(Y)),
    AND(A(fold,R(X),R(Y)),A(let,R(X),R(Y))))));
}
static Symbol natural_and_round(DefinitionState*s) {
  Operations o=operations(s);Symbol fold=require_natural_and_fold(s),normal=require_to_nat(s),
    round=definition_symbol(s,"ite.RoundBool"),all=definition_symbol(s,"quant.AllImpl");
  return E(EQ(U(round,A(fold,R(X),R(Y))),A(all,IN(B,L(U(normal,R(X)))),R(Y))));
}
static Symbol natural_and_round_map(DefinitionState*s){
 Operations o=operations(s);Symbol fold=require_natural_and_fold(s),nat=require_natural(s),round=definition_symbol(s,"ite.RoundBool");
 return E(IMP(U(nat,R(X)),EQ(U(round,A(fold,R(X),R(Y))),A(fold,R(X),U(round,R(Y))))));
}
static Symbol natural_and_head(DefinitionState*s){
 Operations o=operations(s);Symbol fold=require_natural_and_fold(s),nat=require_natural(s),succ=require_successor(s),
  let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s);
 const DefinitionExpr*body=A(let,U(succ,B),A(comp,R(Y),U(keep,R(tail))));
 return E(IMP(U(nat,R(X)),EQ(A(fold,U(succ,R(X)),R(Y)),AND(A(let,ZERO,R(Y)),A(fold,R(X),body)))));
}
static Symbol natural_and_congruence(DefinitionState*s){
 Operations o=operations(s);Symbol fold=require_natural_and_fold(s),norm=require_to_nat(s),
  let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s),all=definition_symbol(s,"quant.AllImpl");
 const DefinitionExpr*f=P0(R(Y)),*g=P1(R(Y)),*shift=U(keep,R(tail)),
  *rows=A(all,IN(B,L(U(norm,R(X)))),EQ(A(let,B,A(comp,f,shift)),A(let,B,A(comp,g,shift))));
 return E(IMP(rows,EQ(A(fold,R(X),f),A(fold,R(X),g))));
}
/* X=(m,n). The two interval lengths are normalized, while the body stays raw. */
static Symbol natural_and_split(DefinitionState*s){
 Operations o=operations(s);Symbol fold=require_natural_and_fold(s),norm=require_to_nat(s),add=require_integer_add(s),
  let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s);
 const DefinitionExpr *m=U(norm,V0),*n=U(norm,V1),
  *shift=A(let,A(add,L(m),B),A(comp,R(Y),U(keep,R(tail))));
 return E(EQ(A(fold,A(add,m,n),R(Y)),AND(A(fold,m,R(Y)),A(fold,n,shift))));
}
static Symbol natural_and_member(DefinitionState *s){
 Operations o=operations(s);Symbol fold=require_natural_and_fold(s),nat=require_natural(s),
  let=definition_symbol(s,"context.Let");
 return E(IMP(AND(U(nat,V0),IN(V1,V0)),IMP(A(fold,V0,R(Y)),A(let,V1,R(Y)))));
}
static Symbol list_and_fold(DefinitionState*s) {
  Operations o=operations(s);Symbol prefix=require_natural_and_fold(s),len=require_list_length(s),
    norm=require_to_list(s),at=require_graph_apply(s),let=definition_symbol(s,"context.Let"),
    comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s);
  return E(A(prefix,U(len,R(X)),A(let,A(at,L(U(norm,R(X))),B),A(comp,R(Y),U(keep,R(tail))))));
}
Symbol require_list_and_fold(DefinitionState*s) {
  static const DefinitionRecipe r={"definition.lists.listAndFold.v1","listAndFold",2,2,list_and_fold,NULL};
  return definition_require(s,&r);
}
static Symbol list_and_round(DefinitionState*s) {
  Operations o=operations(s);Symbol fold=require_list_and_fold(s),round=definition_symbol(s,"ite.RoundBool"),
    all=definition_symbol(s,"quant.AllImpl"),range=require_function_image(s),norm=require_to_list(s);
  return E(EQ(U(round,A(fold,R(X),R(Y))),A(all,IN(B,L(U(range,U(norm,R(X))))),R(Y))));
}
static Symbol list_and_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol fold=require_list_and_fold(s);
  return E(EQ(A(fold,ZERO,R(Y)),ONE));
}
static Symbol list_and_cons(DefinitionState*s) {
  Operations o=operations(s);Symbol fold=require_list_and_fold(s),round=definition_symbol(s,"ite.RoundBool"),
    cons=require_list_cons(s),let=definition_symbol(s,"context.Let");
  return E(EQ(U(round,A(fold,A(cons,V0,V1),R(Y))),
    AND(U(round,A(let,V0,R(Y))),U(round,A(fold,V1,R(Y))))));
}
static Symbol list_and_raw_cons(DefinitionState*s){
 Operations o=operations(s);Symbol fold=require_list_and_fold(s),cons=require_list_cons(s),let=definition_symbol(s,"context.Let");
 return E(EQ(A(fold,A(cons,V0,V1),R(Y)),AND(A(let,V0,R(Y)),A(fold,V1,R(Y)))));
}
static Symbol list_and_normalized(DefinitionState*s){
 Operations o=operations(s);Symbol fold=require_list_and_fold(s),norm=require_to_list(s);
 return E(EQ(A(fold,U(norm,R(X)),R(Y)),R(fold)));
}
static Symbol list_and_raw_concat(DefinitionState*s){
 Operations o=operations(s);Symbol fold=require_list_and_fold(s),cat=require_list_concat(s);
 return E(EQ(A(fold,A(cat,V0,V1),R(Y)),AND(A(fold,V0,R(Y)),A(fold,V1,R(Y)))));
}
static Symbol list_and_concat(DefinitionState*s) {
  Operations o=operations(s);Symbol fold=require_list_and_fold(s),round=definition_symbol(s,"ite.RoundBool"),cat=require_list_concat(s);
  return E(EQ(U(round,A(fold,A(cat,V0,V1),R(Y))),
    AND(U(round,A(fold,V0,R(Y))),U(round,A(fold,V1,R(Y))))));
}
static Symbol natural_or_fold(DefinitionState*s) {
  Symbol conjunction=require_natural_and_fold(s),not=definition_symbol(s,"bool.Not");
  return E(U(not,A(conjunction,R(X),U(not,R(Y)))));
}
Symbol require_natural_or_fold(DefinitionState*s) {
  static const DefinitionRecipe r={"definition.lists.naturalOrFold.v1","naturalOrFold",2,2,natural_or_fold,NULL};
  return definition_require(s,&r);
}
static Symbol list_or_fold(DefinitionState*s) {
  Symbol conjunction=require_list_and_fold(s),not=definition_symbol(s,"bool.Not");
  return E(U(not,A(conjunction,R(X),U(not,R(Y)))));
}
Symbol require_list_or_fold(DefinitionState*s) {
  static const DefinitionRecipe r={"definition.lists.listOrFold.v1","listOrFold",2,2,list_or_fold,NULL};
  return definition_require(s,&r);
}
static Symbol finite_or_fold(DefinitionState*s){
  Operations o=operations(s);Symbol fold=require_natural_or_fold(s),card=require_nat_cardinality(s),enumerate=require_choice_enumeration(s),
    keep=require_ctx_keep(s),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),let=definition_symbol(s,"context.Let");
  const DefinitionExpr *body=A(let,A(enumerate,L(R(X)),B),A(comp,R(Y),U(keep,R(tail))));
  return E(A(fold,U(card,R(X)),body));
}
Symbol require_finite_or_fold(DefinitionState*s){
  static const DefinitionRecipe r={"definition.lists.finiteOrFold.v1","finiteOrFold",2,2,finite_or_fold,NULL};
  return definition_require(s,&r);
}
static Symbol natural_or_zero(DefinitionState*s) {
  Operations o=operations(s);Symbol fold=require_natural_or_fold(s);
  return E(EQ(A(fold,ZERO,R(Y)),ZERO));
}
static Symbol natural_or_successor(DefinitionState*s) {
  Operations o=operations(s);Symbol fold=require_natural_or_fold(s),nat=require_natural(s),succ=require_successor(s),
    let=definition_symbol(s,"context.Let"),or=definition_symbol(s,"bool.Or");
  return E(IMP(U(nat,R(X)),EQ(A(fold,U(succ,R(X)),R(Y)),A(or,A(fold,R(X),R(Y)),A(let,R(X),R(Y))))));
}
static Symbol natural_or_singleton(DefinitionState*s){
 Operations o=operations(s);Symbol fold=require_natural_or_fold(s),let=definition_symbol(s,"context.Let");
 return E(EQ(A(fold,ONE,R(Y)),A(let,ZERO,R(Y))));
}
static Symbol natural_or_head(DefinitionState*s){
 Operations o=operations(s);Symbol fold=require_natural_or_fold(s),nat=require_natural(s),succ=require_successor(s),
  let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s),or=definition_symbol(s,"bool.Or");
 const DefinitionExpr*body=A(let,U(succ,B),A(comp,R(Y),U(keep,R(tail))));
 return E(IMP(U(nat,R(X)),EQ(A(fold,U(succ,R(X)),R(Y)),A(or,A(let,ZERO,R(Y)),A(fold,R(X),body)))));
}
static Symbol natural_or_congruence(DefinitionState*s){
 Operations o=operations(s);Symbol fold=require_natural_or_fold(s),norm=require_to_nat(s),
  let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s),all=definition_symbol(s,"quant.AllImpl");
 const DefinitionExpr*f=P0(R(Y)),*g=P1(R(Y)),*shift=U(keep,R(tail)),
  *rows=A(all,IN(B,L(U(norm,R(X)))),EQ(A(let,B,A(comp,f,shift)),A(let,B,A(comp,g,shift))));
 return E(IMP(rows,EQ(A(fold,R(X),f),A(fold,R(X),g))));
}
static Symbol or_round(DefinitionState*s,bool list) {
  Operations o=operations(s);Symbol fold=list?require_list_or_fold(s):require_natural_or_fold(s),
    round=definition_symbol(s,"ite.RoundBool"),exists=definition_symbol(s,"quant.ExistsAnd");
  Symbol normal=list?require_to_list(s):require_to_nat(s),carrier=E(U(normal,R(X)));
  if(list){Symbol range=require_function_image(s);carrier=E(U(range,R(carrier)));}
  return E(EQ(U(round,A(fold,R(X),R(Y))),A(exists,IN(B,L(R(carrier))),R(Y))));
}
static Symbol natural_or_round(DefinitionState*s){return or_round(s,false);}
static Symbol list_or_round(DefinitionState*s){return or_round(s,true);}
static Symbol list_or_empty(DefinitionState*s){
  Operations o=operations(s);Symbol fold=require_list_or_fold(s);
  return E(EQ(A(fold,ZERO,R(Y)),ZERO));
}
static Symbol list_or_raw_cons(DefinitionState*s){
  Operations o=operations(s);Symbol fold=require_list_or_fold(s),cons=require_list_cons(s),let=definition_symbol(s,"context.Let"),or=definition_symbol(s,"bool.Or");
  return E(EQ(A(fold,A(cons,V0,V1),R(Y)),A(or,A(let,V0,R(Y)),A(fold,V1,R(Y)))));
}
static Symbol list_or_raw_concat(DefinitionState*s){
  Operations o=operations(s);Symbol fold=require_list_or_fold(s),cat=require_list_concat(s),or=definition_symbol(s,"bool.Or");
  return E(EQ(A(fold,A(cat,V0,V1),R(Y)),A(or,A(fold,V0,R(Y)),A(fold,V1,R(Y)))));
}
static Symbol list_or_indexed(DefinitionState*s){
  Operations o=operations(s);Symbol fold=require_list_or_fold(s),nf=require_natural_or_fold(s),len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),
    keep=require_ctx_keep(s),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),let=definition_symbol(s,"context.Let");
  const DefinitionExpr *body=A(let,A(at,L(U(norm,R(X))),B),A(comp,R(Y),U(keep,R(tail))));
  return E(EQ(R(fold),A(nf,U(len,R(X)),body)));
}
static Symbol natural_or_recursion(DefinitionState*s) {
  Operations o=operations(s);Symbol fold=require_natural_or_fold(s),nat=require_natural(s),
    rec=require_natural_recursion(s),keep=require_ctx_keep(s),or=definition_symbol(s,"bool.Or"),
    comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),let=definition_symbol(s,"context.Let");
  const DefinitionExpr *step=A(or,P1(B),A(let,P0(B),A(comp,R(Y),U(keep,R(tail)))));
  return E(IMP(U(nat,R(X)),EQ(A(fold,R(X),R(Y)),A(rec,PAIR(ZERO,R(X)),step))));
}
/* Y=(upper bound,predicate body). The predicate itself remains unrounded. */
static Symbol natural_or_bound(DefinitionState*s){
  Operations o=operations(s);Symbol fold=require_natural_or_fold(s),nat=require_natural(s),all=definition_symbol(s,"quant.AllImpl"),
    or=definition_symbol(s,"bool.Or"),keep=require_ctx_keep(s),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),let=definition_symbol(s,"context.Let");
  const DefinitionExpr *p=P0(R(Y)),*f=P1(R(Y)),*value=A(let,B,A(comp,f,U(keep,R(tail)))),*bound=EQ(A(or,value,L(p)),L(p));
  return E(IMP(U(nat,R(X)),EQ(EQ(A(or,A(fold,R(X),f),p),p),A(all,IN(B,L(R(X))),bound))));
}
static Symbol finite_or_bound(DefinitionState*s){
  Operations o=operations(s);Symbol fold=require_finite_or_fold(s),finite=require_finite(s),all=definition_symbol(s,"quant.AllImpl"),
    or=definition_symbol(s,"bool.Or"),keep=require_ctx_keep(s),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),let=definition_symbol(s,"context.Let");
  const DefinitionExpr *p=P0(R(Y)),*f=P1(R(Y)),*value=A(let,B,A(comp,f,U(keep,R(tail)))),*bound=EQ(A(or,value,L(p)),L(p));
  return E(IMP(U(finite,R(X)),EQ(EQ(A(or,A(fold,R(X),f),p),p),A(all,IN(B,L(R(X))),bound))));
}
static Symbol finite_or_image(DefinitionState*s){
  Operations o=operations(s);Symbol fold=require_finite_or_fold(s),finite=require_finite(s),image=definition_symbol(s,"set.Image"),
    keep=require_ctx_keep(s),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),let=definition_symbol(s,"context.Let");
  const DefinitionExpr *f=P0(R(Y)),*p=P1(R(Y)),*composite=A(let,f,A(comp,p,U(keep,R(tail))));
  return E(IMP(U(finite,R(X)),EQ(A(fold,A(image,R(X),f),p),A(fold,R(X),composite))));
}
static Symbol finite_or_union(DefinitionState*s){
  Operations o=operations(s);Symbol fold=require_finite_or_fold(s),finite=require_finite(s),un=definition_symbol(s,"set.Union2"),or=definition_symbol(s,"bool.Or");
  return E(IMP(AND(U(finite,V0),U(finite,V1)),EQ(A(fold,A(un,V0,V1),R(Y)),A(or,A(fold,V0,R(Y)),A(fold,V1,R(Y))))));
}
static Symbol or_scale(DefinitionState*s,bool finite){
  Operations o=operations(s);Symbol fold=finite?require_finite_or_fold(s):require_natural_or_fold(s);
  const DefinitionExpr *c=P0(R(Y)),*f=P1(R(Y));
  const DefinitionExpr *equation=EQ(AND(c,A(fold,R(X),f)),A(fold,R(X),AND(L(c),f)));
  return E(finite?equation:IMP(U(require_natural(s),R(X)),equation));
}
static Symbol natural_or_scale(DefinitionState*s){return or_scale(s,false);}
static Symbol finite_or_scale(DefinitionState*s){return or_scale(s,true);}
static Symbol finite_or_product(DefinitionState*s){
  Operations o=operations(s);Symbol fold=require_finite_or_fold(s),finite=require_finite(s),product=definition_symbol(s,"set.CartProd"),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s);
  const DefinitionExpr *rebase=U(keep,R(tail)),*p=A(comp,A(comp,R(Y),rebase),rebase),
    *row=A(let,PAIR(L(B),B),p);
  return E(IMP(AND(U(finite,V0),U(finite,V1)),EQ(A(fold,A(product,V0,V1),R(Y)),A(fold,V0,A(fold,L(V1),row)))));
}
static Symbol finite_or_singleton(DefinitionState*s){
  Operations o=operations(s);Symbol fold=require_finite_or_fold(s),single=definition_symbol(s,"set.Singleton"),let=definition_symbol(s,"context.Let");
  return E(EQ(A(fold,U(single,R(X)),R(Y)),A(let,R(X),R(Y))));
}
static Symbol finite_choice_or_round_body(DefinitionState*s,bool direct) {
  Operations o=operations(s);Symbol fold=require_natural_or_fold(s),finite=require_finite(s),
    card=require_nat_cardinality(s),enumerate=require_choice_enumeration(s),keep=require_ctx_keep(s),
    comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),
    let=definition_symbol(s,"context.Let"),round=definition_symbol(s,"ite.RoundBool"),
    exists=definition_symbol(s,"quant.ExistsAnd");
  const DefinitionExpr *body=A(let,A(enumerate,L(R(X)),B),A(comp,R(Y),U(keep,R(tail))));
  Symbol value;
  if(direct){
    Symbol rec=require_natural_recursion(s),or=definition_symbol(s,"bool.Or");
    value=E(A(rec,PAIR(ZERO,U(card,R(X))),A(or,P1(B),
      A(let,A(enumerate,L(R(X)),P0(B)),A(comp,R(Y),U(keep,R(tail)))))));
  }else value=E(A(fold,U(card,R(X)),body));
  return E(IMP(U(finite,R(X)),EQ(U(round,R(value)),A(exists,IN(B,L(R(X))),R(Y)))));
}
static Symbol finite_choice_or_round(DefinitionState*s){return finite_choice_or_round_body(s,false);}
static Symbol finite_choice_or_recursion_round(DefinitionState*s){return finite_choice_or_round_body(s,true);}
static Symbol is_list(DefinitionState *s) {
  Operations o = operations(s);
  Symbol f = require_function(s), d = require_function_domain(s),
         n = require_natural(s);
  return E(AND(U(f, R(X)), U(n, U(d, R(X)))));
}
GET(require_is_list, "isList", 1, is_list)
static Symbol to_list(DefinitionState *s) {
  Operations o = operations(s);
  Symbol p = require_is_list(s);
  return E(ITE(U(p, R(X)), R(X), ZERO));
}
GET(require_to_list, "toList", 1, to_list)
static Symbol list_length(DefinitionState *s) {
  Symbol d = require_function_domain(s), t = require_to_list(s);
  return E(U(d, U(t, R(X))));
}
GET(require_list_length, "listLength", 1, list_length)
static Symbol rotate_once(DefinitionState *s){
  Operations o=operations(s);Symbol graph=require_function_graph(s),at=require_graph_apply(s),
    len=require_list_length(s),normalize=require_to_list(s),next=require_natural_successor(s);
  const DefinitionExpr *n=U(len,R(X)),*j=U(next,B),*cyclic=ITE(EQ(j,L(n)),ZERO,j);
  return E(A(graph,n,A(at,L(U(normalize,R(X))),cyclic)));
}
GET(require_list_rotate_once,"listRotateOnce",1,rotate_once)
static Symbol rotate_by(DefinitionState *s){
  Operations o=operations(s);Symbol rec=require_natural_recursion(s),norm=require_to_nat(s),
    rotate=require_list_rotate_once(s);
  return E(A(rec,PAIR(R(X),U(norm,R(Y))),U(rotate,P1(B))));
}
GET(require_list_rotate_by,"listRotateBy",2,rotate_by)
static Symbol rotate_by_zero(DefinitionState *s){
  Operations o=operations(s);
  return E(EQ(A(require_list_rotate_by(s),R(X),ZERO),R(X)));
}
static Symbol rotate_by_transition(DefinitionState *s,bool head){
  Operations o=operations(s);Symbol go=require_list_rotate_by(s),rotate=require_list_rotate_once(s),
    succ=require_successor(s),nat=require_natural(s);
  const DefinitionExpr *list=R(X),*n=R(Y);
  const DefinitionExpr *value=head?A(go,U(rotate,list),n):U(rotate,A(go,list,n));
  return E(IMP(U(nat,n),EQ(A(go,list,U(succ,n)),value)));
}
static Symbol rotate_by_step(DefinitionState *s){return rotate_by_transition(s,false);}
static Symbol rotate_by_head(DefinitionState *s){return rotate_by_transition(s,true);}
static Symbol cons_injective(DefinitionState *s){
  Operations o=operations(s);Symbol cons=require_list_cons(s),inj=require_injective_function(s),
    list=require_to_list(s),image=require_function_image(s),not=definition_symbol(s,"bool.Not");
  const DefinitionExpr *tail=U(list,R(Y));
  return E(EQ(U(inj,A(cons,R(X),R(Y))),AND(U(inj,tail),U(not,IN(R(X),U(image,tail))))));
}
static Symbol head_or(DefinitionState*s){
  Operations o=operations(s);Symbol len=require_list_length(s),normal=require_to_list(s),at=require_graph_apply(s);
  return E(ITE(EQ(U(len,R(X)),ZERO),R(Y),A(at,U(normal,R(X)),ZERO)));
}
GET(require_list_head_or,"listHeadOr",2,head_or)
static Symbol last_or(DefinitionState *s){
  Operations o=operations(s);Symbol length=require_list_length(s),list=require_to_list(s),
    at=require_graph_apply(s),previous=definition_symbol(s,"set.Bigunion");
  const DefinitionExpr *n=U(length,R(X));
  return E(ITE(EQ(n,ZERO),R(Y),A(at,U(list,R(X)),U(previous,n))));
}
GET(require_list_last_or,"listLastOr",2,last_or)
static Symbol list_path(DefinitionState *s){
  Operations o=operations(s);Symbol length=require_list_length(s),list=require_to_list(s),at=require_graph_apply(s),
    succ=require_successor(s),all=definition_symbol(s,"quant.AllImpl"),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),
    tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s);
  const DefinitionExpr *n=L(U(length,R(X))),*w=L(U(list,R(X))),*next=U(succ,B);
  const DefinitionExpr *data=PAIR(A(at,w,B),A(at,w,next)),*body=A(comp,R(Y),U(keep,R(tail)));
  return E(A(all,AND(IN(B,n),IN(next,n)),A(let,data,body)));
}
Symbol require_list_path(DefinitionState *s){
  static const DefinitionRecipe r={"definition.lists.listPath.v1","listPath",2,2,list_path,NULL};
  return definition_require(s,&r);
}
static Symbol list_cycle(DefinitionState *s){
  Operations o=operations(s);Symbol length=require_list_length(s),list=require_to_list(s),at=require_graph_apply(s),
    succ=require_natural_successor(s),all=definition_symbol(s,"quant.AllImpl"),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),
    tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s);
  const DefinitionExpr *n=L(U(length,R(X))),*w=L(U(list,R(X))),*next=U(succ,B);
  const DefinitionExpr *index=ITE(EQ(next,n),ZERO,next);
  const DefinitionExpr *data=PAIR(A(at,w,B),A(at,w,index)),*body=A(comp,R(Y),U(keep,R(tail)));
  return E(A(all,IN(B,n),A(let,data,body)));
}
Symbol require_list_cycle(DefinitionState *s){
  static const DefinitionRecipe r={"definition.lists.listCycle.v1","listCycle",2,2,list_cycle,NULL};
  return definition_require(s,&r);
}
static Symbol list_ordered_occurrence(DefinitionState *s){
  Operations o=operations(s);Symbol len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),
    subset=definition_symbol(s,"set.Subset"),exists=definition_symbol(s,"quant.ExistsAnd");
  const DefinitionExpr *n=L(U(len,R(X))),*w=L(U(norm,R(X))),*i=P0(B),*j=P1(B);
  const DefinitionExpr *bound=AND(IN(i,n),IN(j,n));
  const DefinitionExpr *entries=AND(EQ(A(at,w,i),L(P0(R(Y)))),EQ(A(at,w,j),L(P1(R(Y)))));
  return E(A(exists,bound,AND(A(subset,i,j),entries)));
}
GET(require_list_ordered_occurrence,"listOrderedOccurrence",2,list_ordered_occurrence)
static Symbol bounded_list_prefix(DefinitionState *s){
  Operations o=operations(s);Symbol graph=require_function_graph(s),at=require_graph_apply(s),norm=require_to_list(s),nat=require_to_nat(s);
  return E(A(graph,U(nat,R(Y)),A(at,L(U(norm,R(X))),B)));
}
GET(require_list_prefix,"listPrefix",2,bounded_list_prefix)
static Symbol list_prefix_of(DefinitionState *s){
  Operations o=operations(s);Symbol len=require_list_length(s),at=require_graph_apply(s),norm=require_to_list(s),
    subset=definition_symbol(s,"set.Subset"),all=definition_symbol(s,"quant.AllImpl");
  const DefinitionExpr *n=U(len,R(X)),*m=U(len,R(Y));
  const DefinitionExpr *same=EQ(A(at,L(U(norm,R(X))),B),A(at,L(U(norm,R(Y))),B));
  return E(AND(A(subset,n,m),A(all,IN(B,L(n)),same)));
}
GET(require_list_prefix_of,"listPrefixOf",2,list_prefix_of)
static Symbol ordered_occurrence_empty(DefinitionState *s){
  Operations o=operations(s);Symbol not=definition_symbol(s,"bool.Not");
  return E(U(not,A(require_list_ordered_occurrence(s),ZERO,R(X))));
}
static Symbol ordered_occurrence_members(DefinitionState *s){
  Operations o=operations(s);Symbol norm=require_to_list(s),image=require_function_image(s);
  const DefinitionExpr *r=U(image,U(norm,R(X)));
  return E(IMP(A(require_list_ordered_occurrence(s),R(X),R(Y)),AND(IN(P0(R(Y)),r),IN(P1(R(Y)),r))));
}
static Symbol ordered_occurrence_same(DefinitionState *s){
  Operations o=operations(s);Symbol norm=require_to_list(s),image=require_function_image(s);
  return E(EQ(A(require_list_ordered_occurrence(s),R(X),PAIR(R(Y),R(Y))),IN(R(Y),U(image,U(norm,R(X))))));
}
static Symbol ordered_occurrence_cons(DefinitionState *s){
  Operations o=operations(s);Symbol ord=require_list_ordered_occurrence(s),cons=require_list_cons(s),
    norm=require_to_list(s),image=require_function_image(s),either=definition_symbol(s,"bool.Or");
  const DefinitionExpr *w=A(cons,V0,V1),*a=P0(R(Y)),*b=P1(R(Y));
  const DefinitionExpr *first=AND(EQ(V0,a),IN(b,U(image,U(norm,w))));
  return E(EQ(A(ord,w,R(Y)),A(either,first,A(ord,V1,R(Y)))));
}
static Symbol last_or_empty(DefinitionState *s){
  Operations o=operations(s);
  return E(EQ(A(require_list_last_or(s),ZERO,R(X)),R(X)));
}
static Symbol last_or_cons(DefinitionState *s){
  Operations o=operations(s);Symbol last=require_list_last_or(s),cons=require_list_cons(s);
  return E(EQ(A(last,A(cons,V0,V1),R(Y)),A(last,V1,V0)));
}
static Symbol last_or_snoc(DefinitionState *s){
  Operations o=operations(s);Symbol last=require_list_last_or(s),snoc=require_list_snoc(s);
  return E(EQ(A(last,A(snoc,V0,V1),R(Y)),V1));
}
static Symbol last_or_member(DefinitionState *s){
  Operations o=operations(s);Symbol last=require_list_last_or(s),list=require_to_list(s),
    image=require_function_image(s),length=require_list_length(s),not=definition_symbol(s,"bool.Not");
  const DefinitionExpr *word=R(X),*nonempty=U(not,EQ(U(length,word),ZERO));
  return E(IMP(nonempty,IN(A(last,word,R(Y)),U(image,U(list,word)))));
}
static Symbol last_or_map(DefinitionState *s){
  Operations o=operations(s);Symbol last=require_list_last_or(s),map=require_list_map(s),let=definition_symbol(s,"context.Let");
  return E(EQ(A(last,A(map,V0,R(Y)),A(let,V1,R(Y))),A(let,A(last,V0,V1),R(Y))));
}
static Symbol prefix_take(DefinitionState *s){
  Operations o=operations(s);Symbol take=require_list_prefix(s),prefix=require_list_prefix_of(s),len=require_list_length(s),
    nat=require_natural(s),typed=require_is_list(s),subset=definition_symbol(s,"set.Subset");
  const DefinitionExpr *p=A(take,R(X),R(Y));
  return E(IMP(AND(U(nat,R(Y)),A(subset,R(Y),U(len,R(X)))),
    AND(U(typed,p),AND(EQ(U(len,p),R(Y)),A(prefix,p,R(X))))));
}
static Symbol prefix_transitive(DefinitionState *s){
  Operations o=operations(s);Symbol p=require_list_prefix_of(s);
  return E(IMP(AND(A(p,V0,V1),A(p,V1,R(Y))),A(p,V0,R(Y))));
}
/* X=(head,short tail), Y=long tail. */
static Symbol prefix_cons(DefinitionState *s){
  Operations o=operations(s);Symbol p=require_list_prefix_of(s),cons=require_list_cons(s);
  return E(IMP(A(p,V1,R(Y)),A(p,A(cons,V0,V1),A(cons,V0,R(Y)))));
}
static Symbol prefix_range(DefinitionState *s){
  Operations o=operations(s);Symbol p=require_list_prefix_of(s),f=require_function_image(s),n=require_to_list(s),sub=definition_symbol(s,"set.Subset");
  return E(IMP(A(p,R(X),R(Y)),A(sub,U(f,U(n,R(X))),U(f,U(n,R(Y))))));
}
static Symbol prefix_injective(DefinitionState *s){
  Operations o=operations(s);Symbol p=require_list_prefix_of(s),f=require_injective_function(s),n=require_to_list(s);
  return E(IMP(AND(A(p,R(X),R(Y)),U(f,U(n,R(Y)))),U(f,U(n,R(X)))));
}
static Symbol prefix_path(DefinitionState *s){
  Operations o=operations(s);Symbol prefix=require_list_prefix_of(s),path=require_list_path(s);
  return E(IMP(AND(A(prefix,V0,V1),A(path,V1,R(Y))),A(path,V0,R(Y))));
}
static Symbol prefix_ordered(DefinitionState *s){
  Operations o=operations(s);Symbol prefix=require_list_prefix_of(s),order=require_list_ordered_occurrence(s);
  return E(IMP(AND(A(prefix,V0,V1),A(order,V0,R(Y))),A(order,V1,R(Y))));
}
/* Y is a possibly unrounded predicate body on list values. */
static Symbol first_matching_split(DefinitionState *s){
  Operations o=operations(s);Symbol image=require_function_image(s),norm=require_to_list(s),typed=require_is_list(s),
    cat=require_list_concat(s),cons=require_list_cons(s),round=definition_symbol(s,"ite.RoundBool"),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),
    tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s),neg=definition_symbol(s,"bool.Not"),
    exists=definition_symbol(s,"quant.Exists"),limited=definition_symbol(s,"quant.ExistsAnd");
  const DefinitionExpr *test=A(comp,R(Y),U(keep,R(tail))),*again=A(comp,test,U(keep,R(tail)));
  const DefinitionExpr *w=U(norm,R(X)),*hit=A(limited,IN(B,L(U(image,w))),U(round,A(let,B,test)));
  const DefinitionExpr *p=P0(B),*x=P0(P1(B)),*q=P1(P1(B));
  const DefinitionExpr *noPrefix=U(neg,A(limited,IN(B,L(U(image,U(norm,p)))),U(round,A(let,B,again))));
  const DefinitionExpr *built=EQ(L(w),A(cat,p,A(cons,x,q))),*found=U(round,A(let,x,test));
  const DefinitionExpr *out=U(exists,AND(U(typed,p),AND(U(typed,q),AND(built,AND(found,noPrefix)))));
  return E(IMP(U(typed,R(X)),IMP(hit,out)));
}
/* X=(required prefix, source), Y=(included index, last fallback). */
static Symbol prefix_cut(DefinitionState *s){
  Operations o=operations(s);Symbol take=require_list_prefix(s),prefix=require_list_prefix_of(s),len=require_list_length(s),
    typed=require_is_list(s),at=require_graph_apply(s),norm=require_to_list(s),image=require_function_image(s),
    succ=require_successor(s),last=require_list_last_or(s),not=definition_symbol(s,"bool.Not");
  const DefinitionExpr *a=V0,*w=V1,*i=P0(R(Y)),*fallback=P1(R(Y)),*cut=A(take,w,U(succ,i));
  const DefinitionExpr *value=A(at,U(norm,w),i),*fresh=U(not,IN(value,U(image,U(norm,a))));
  const DefinitionExpr *ends=AND(EQ(A(at,U(norm,cut),ZERO),A(at,U(norm,w),ZERO)),EQ(A(last,cut,fallback),value));
  return E(IMP(AND(A(prefix,a,w),AND(IN(i,U(len,w)),fresh)),
    AND(U(typed,cut),AND(A(prefix,a,cut),AND(A(prefix,cut,w),AND(IN(ZERO,U(len,cut)),ends))))));
}
static Symbol ordered_last(DefinitionState *s){
  Operations o=operations(s);Symbol order=require_list_ordered_occurrence(s),last=require_list_last_or(s),
    image=require_function_image(s),norm=require_to_list(s);
  return E(IMP(IN(V1,U(image,U(norm,V0))),A(order,V0,PAIR(V1,A(last,V0,R(Y))))));
}
static Symbol list_last_at_index(DefinitionState *s){
  Operations o=operations(s);Symbol len=require_list_length(s),last=require_list_last_or(s),at=require_graph_apply(s),norm=require_to_list(s),
    nat=require_natural(s),succ=require_successor(s);
  const DefinitionExpr *guard=AND(U(nat,V1),EQ(U(len,V0),U(succ,V1)));
  return E(IMP(guard,EQ(A(last,V0,R(Y)),A(at,U(norm,V0),V1))));
}
static Symbol snoc_prefix(DefinitionState *s){
  Operations o=operations(s);Symbol snoc=require_list_snoc(s),prefix=require_list_prefix_of(s),last=require_list_last_or(s);
  const DefinitionExpr *x=P0(R(Y)),*w=A(snoc,R(X),x);
  return E(AND(A(prefix,R(X),w),EQ(A(last,w,P1(R(Y))),x)));
}
static Symbol snoc_injective(DefinitionState *s){
  Operations o=operations(s);Symbol snoc=require_list_snoc(s),inj=require_injective_function(s),list=require_to_list(s),
    image=require_function_image(s),not=definition_symbol(s,"bool.Not");
  const DefinitionExpr *w=U(list,R(X)),*out=U(list,A(snoc,R(X),R(Y)));
  return E(IMP(AND(U(inj,w),U(not,IN(R(Y),U(image,w)))),U(inj,out)));
}
static Symbol path_snoc(DefinitionState *s){
  Operations o=operations(s);Symbol snoc=require_list_snoc(s),path=require_list_path(s),len=require_list_length(s),
    last=require_list_last_or(s),not=definition_symbol(s,"bool.Not"),round=definition_symbol(s,"ite.RoundBool"),
    let=definition_symbol(s,"context.Let");
  const DefinitionExpr *active=U(not,EQ(U(len,V0),ZERO)),*link=U(round,A(let,PAIR(A(last,V0,ZERO),V1),R(Y)));
  return E(IMP(AND(A(path,V0,R(Y)),IMP(active,link)),A(path,A(snoc,V0,V1),R(Y))));
}
static Symbol path_snoc_split(DefinitionState *s){
  Operations o=operations(s);Symbol snoc=require_list_snoc(s),path=require_list_path(s),len=require_list_length(s),
    last=require_list_last_or(s),not=definition_symbol(s,"bool.Not"),round=definition_symbol(s,"ite.RoundBool"),
    let=definition_symbol(s,"context.Let");
  const DefinitionExpr *active=U(not,EQ(U(len,V0),ZERO)),*link=U(round,A(let,PAIR(A(last,V0,ZERO),V1),R(Y)));
  return E(IMP(A(path,A(snoc,V0,V1),R(Y)),AND(A(path,V0,R(Y)),IMP(active,link))));
}
static Symbol snoc_cons(DefinitionState *s){
  Operations o=operations(s);Symbol snoc=require_list_snoc(s),cons=require_list_cons(s);
  return E(EQ(A(snoc,A(cons,V0,V1),R(Y)),A(cons,V0,A(snoc,V1,R(Y)))));
}
static Symbol path_cons(DefinitionState *s){
  Operations o=operations(s);Symbol cons=require_list_cons(s),path=require_list_path(s),length=require_list_length(s),
    at=require_graph_apply(s),list=require_to_list(s),not=definition_symbol(s,"bool.Not"),
    round=definition_symbol(s,"ite.RoundBool"),let=definition_symbol(s,"context.Let");
  const DefinitionExpr *h=V0,*t=V1,*first=PAIR(h,A(at,U(list,t),ZERO));
  const DefinitionExpr *link=IMP(U(not,EQ(U(length,t),ZERO)),U(round,A(let,first,R(Y))));
  return E(EQ(A(path,A(cons,h,t),R(Y)),AND(A(path,t,R(Y)),link)));
}
static Symbol path_range_closure(DefinitionState *s,bool simple){
  Operations o=operations(s);Symbol path=require_list_path(s),list=require_to_list(s),image=require_function_image(s),
    at=require_graph_apply(s),let=definition_symbol(s,"context.Let"),round=definition_symbol(s,"ite.RoundBool"),
    comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),keep=require_ctx_keep(s),
    all=definition_symbol(s,"quant.AllImpl"),subset=definition_symbol(s,"set.Subset"),not=definition_symbol(s,"bool.Not"),
    inj=require_injective_function(s),last=require_list_last_or(s);
  const DefinitionExpr *w=V0,*a=V1,*range=U(image,U(list,w)),*p=A(comp,R(Y),U(keep,R(tail)));
  const DefinitionExpr *x=P0(B),*y=P1(B),*more=U(not,EQ(x,L(A(last,w,ZERO))));
  const DefinitionExpr *property=simple?AND(IN(x,L(a)),more):IN(x,L(a));
  const DefinitionExpr *pr=AND(IN(x,L(range)),AND(IN(y,L(range)),property));
  const DefinitionExpr *rows=A(all,pr,IMP(U(round,A(let,B,p)),IN(y,L(a))));
  const DefinitionExpr *base=AND(A(path,w,R(Y)),AND(IN(A(at,U(list,w),ZERO),a),rows));
  return E(IMP(simple?AND(U(inj,U(list,w)),base):base,A(subset,range,a)));
}
static Symbol simple_path_closed_range(DefinitionState *s){return path_range_closure(s,true);}
static Symbol path_closed_range(DefinitionState *s){return path_range_closure(s,false);}
/* X=(list,set), Y=a listed value on the selected side. */
static Symbol path_membership_side(DefinitionState *s,bool outside){
  Operations o=operations(s);Symbol path=require_list_path(s),image=require_function_image(s),norm=require_to_list(s),
    not=definition_symbol(s,"bool.Not"),disjoint=definition_symbol(s,"set.Disjoint"),subset=definition_symbol(s,"set.Subset");
  const DefinitionExpr *w=V0,*set=V1,*range=U(image,U(norm,w));
  const DefinitionExpr *row=EQ(IN(P0(B),L(set)),IN(P1(B),L(set)));
  const DefinitionExpr *in=IN(R(Y),set);
  const DefinitionExpr *guard=AND(A(path,w,row),AND(IN(R(Y),range),outside?U(not,in):in));
  return E(IMP(guard,A(outside?disjoint:subset,range,set)));
}
static Symbol path_membership_outside(DefinitionState *s){return path_membership_side(s,true);}
static Symbol path_membership_inside(DefinitionState *s){return path_membership_side(s,false);}
static Symbol path_value_successor(DefinitionState *s){
  Operations o=operations(s);Symbol path=require_list_path(s),list=require_to_list(s),len=require_list_length(s),
    at=require_graph_apply(s),last=require_list_last_or(s),succ=require_successor(s),not=definition_symbol(s,"bool.Not"),
    let=definition_symbol(s,"context.Let"),round=definition_symbol(s,"ite.RoundBool");
  const DefinitionExpr *w=V0,*i=V1,*n=U(len,w),*graph=U(list,w),*j=U(succ,i),*here=A(at,graph,i);
  const DefinitionExpr *before=U(not,EQ(here,A(last,w,ZERO)));
  const DefinitionExpr *data=PAIR(here,A(at,graph,j)),*link=U(round,A(let,data,R(Y)));
  const DefinitionExpr *premise=AND(A(path,w,R(Y)),AND(IN(i,n),before));
  return E(IMP(premise,AND(IN(j,n),link)));
}
static Symbol path_value_predecessor(DefinitionState *s){
  Operations o=operations(s);Symbol path=require_list_path(s),list=require_to_list(s),len=require_list_length(s),
    at=require_graph_apply(s),last=require_list_last_or(s),succ=require_successor(s),not=definition_symbol(s,"bool.Not"),
    let=definition_symbol(s,"context.Let"),round=definition_symbol(s,"ite.RoundBool"),exists=definition_symbol(s,"quant.ExistsAnd"),
    inj=require_injective_function(s),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),
    keep=require_ctx_keep(s);
  const DefinitionExpr *w=V0,*i=V1,*n=U(len,w),*graph=U(list,w),*x=A(at,graph,i);
  const DefinitionExpr *distinct=U(not,EQ(x,A(at,graph,ZERO)));
  const DefinitionExpr *premise=AND(A(path,w,R(Y)),AND(U(inj,graph),AND(IN(i,n),distinct)));
  const DefinitionExpr *from=A(at,L(graph),B),*t=PAIR(from,L(x)),*p=A(comp,R(Y),U(keep,R(tail)));
  const DefinitionExpr *properties=AND(EQ(U(succ,B),L(i)),AND(U(not,EQ(from,L(A(last,w,ZERO)))),U(round,A(let,t,p))));
  return E(IMP(premise,A(exists,IN(B,L(n)),properties)));
}
static Symbol concat_path(DefinitionState *s){
  Operations o=operations(s);Symbol path=require_list_path(s),last=require_list_last_or(s),norm=require_to_list(s),
    at=require_graph_apply(s),cat=require_list_concat(s),len=require_list_length(s),not=definition_symbol(s,"bool.Not"),
    let=definition_symbol(s,"context.Let"),round=definition_symbol(s,"ite.RoundBool");
  const DefinitionExpr *a=V0,*b=V1,*next=A(at,U(norm,b),ZERO);
  const DefinitionExpr *active=AND(U(not,EQ(U(len,a),ZERO)),U(not,EQ(U(len,b),ZERO)));
  const DefinitionExpr *ends=PAIR(A(last,a,ZERO),next),*row=IMP(active,U(round,A(let,ends,R(Y))));
  return E(IMP(AND(A(path,a,R(Y)),AND(A(path,b,R(Y)),row)),A(path,A(cat,a,b),R(Y))));
}
static Symbol concat_path_split(DefinitionState *s){
  Operations o=operations(s);Symbol path=require_list_path(s),last=require_list_last_or(s),norm=require_to_list(s),
    at=require_graph_apply(s),cat=require_list_concat(s),len=require_list_length(s),not=definition_symbol(s,"bool.Not"),
    let=definition_symbol(s,"context.Let"),round=definition_symbol(s,"ite.RoundBool");
  const DefinitionExpr *a=V0,*b=V1,*next=A(at,U(norm,b),ZERO);
  const DefinitionExpr *active=AND(U(not,EQ(U(len,a),ZERO)),U(not,EQ(U(len,b),ZERO)));
  const DefinitionExpr *ends=PAIR(A(last,a,ZERO),next),*row=IMP(active,U(round,A(let,ends,R(Y))));
  return E(IMP(A(path,A(cat,a,b),R(Y)),AND(A(path,a,R(Y)),AND(A(path,b,R(Y)),row))));
}
static Symbol concat_injective(DefinitionState *s){
  Operations o=operations(s);Symbol cat=require_list_concat(s),norm=require_to_list(s),inj=require_injective_function(s),
    image=require_function_image(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a=U(norm,V0),*b=U(norm,V1),*same=A(disjoint,U(image,a),U(image,b));
  return E(IMP(AND(U(inj,a),AND(U(inj,b),same)),U(inj,U(norm,A(cat,V0,V1)))));
}
static Symbol concat_injective_split(DefinitionState *s){
  Operations o=operations(s);Symbol cat=require_list_concat(s),norm=require_to_list(s),inj=require_injective_function(s),
    image=require_function_image(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a=U(norm,V0),*b=U(norm,V1),*same=A(disjoint,U(image,a),U(image,b));
  return E(IMP(U(inj,U(norm,A(cat,V0,V1))),AND(U(inj,a),AND(U(inj,b),same))));
}
/* X=(retained,(first,nonempty tail)), Y is the added element. */
static Symbol concat_cons_shorter(DefinitionState *s){
  Operations o=operations(s);Symbol cat=require_list_concat(s),cons=require_list_cons(s),len=require_list_length(s);
  const DefinitionExpr *keep=V0,*tail=P1(V1),*omitted=A(cons,P0(V1),tail),*child=A(cons,R(Y),keep);
  const DefinitionExpr *length=U(len,child);
  return E(IMP(IN(ZERO,U(len,tail)),AND(IN(length,U(len,A(cat,keep,omitted))),IN(length,U(len,A(cat,omitted,keep))))));
}
/* X=(prefix, middle), Y=suffix. Delete either the middle or its complement. */
static Symbol concat_block_lengths(DefinitionState *s){
  Operations o=operations(s);Symbol cat=require_list_concat(s),len=require_list_length(s);
  const DefinitionExpr *p=V0,*m=V1,*r=R(Y),*kept=U(len,A(cat,p,r)),*block=U(len,m),*all=U(len,A(cat,p,A(cat,m,r)));
  return E(IMP(AND(IN(ZERO,kept),IN(ZERO,block)),AND(IN(kept,all),IN(block,all))));
}
static Symbol concat_right_last(DefinitionState *s){
  Operations o=operations(s);Symbol cat=require_list_concat(s),last=require_list_last_or(s),
    len=require_list_length(s),not=definition_symbol(s,"bool.Not");
  return E(IMP(U(not,EQ(U(len,V1),ZERO)),EQ(A(last,A(cat,V0,V1),R(Y)),A(last,V1,R(Y)))));
}
static Symbol concat_ordered_right(DefinitionState *s){
  Operations o=operations(s);Symbol cat=require_list_concat(s),order=require_list_ordered_occurrence(s);
  return E(IMP(A(order,V1,R(Y)),A(order,A(cat,V0,V1),R(Y))));
}
static Symbol ordered_from_head(DefinitionState *s){
  Operations o=operations(s);Symbol norm=require_to_list(s),at=require_graph_apply(s),len=require_list_length(s),
    image=require_function_image(s),order=require_list_ordered_occurrence(s);
  const DefinitionExpr *w=R(X),*f=U(norm,w),*x=R(Y),*h=A(at,f,ZERO);
  return E(IMP(AND(IN(ZERO,U(len,w)),IN(x,U(image,f))),A(order,w,PAIR(h,x))));
}
static Symbol last_or_fallback(DefinitionState *s){
  Operations o=operations(s);Symbol last=require_list_last_or(s),len=require_list_length(s),not=definition_symbol(s,"bool.Not");
  const DefinitionExpr *w=R(X);
  return E(IMP(U(not,EQ(U(len,w),ZERO)),EQ(A(last,w,P0(R(Y))),A(last,w,P1(R(Y))))));
}
static Symbol cycle_path(DefinitionState *s){
  Operations o=operations(s);Symbol cycle=require_list_cycle(s),path=require_list_path(s),last=require_list_last_or(s),
    length=require_list_length(s),at=require_graph_apply(s),list=require_to_list(s),not=definition_symbol(s,"bool.Not"),
    round=definition_symbol(s,"ite.RoundBool"),let=definition_symbol(s,"context.Let");
  const DefinitionExpr *w=R(X),*data=PAIR(A(last,w,ZERO),A(at,U(list,w),ZERO));
  const DefinitionExpr *closing=IMP(U(not,EQ(U(length,w),ZERO)),U(round,A(let,data,R(Y))));
  return E(EQ(A(cycle,w,R(Y)),AND(A(path,w,R(Y)),closing)));
}
static Symbol list_singleton(DefinitionState *s) {
  Operations o = operations(s);
  Symbol single = definition_symbol(s, "set.Singleton");
  return E(U(single, PAIR(ZERO, R(X))));
}
GET(require_list_singleton, "list_singleton", 1, list_singleton)
static Symbol list_concat(DefinitionState *s) {
  Operations o = operations(s);
  Symbol t = require_to_list(s), len = require_list_length(s),
         add = require_integer_add(s), sub = require_integer_sub(s),
         graph = require_function_graph(s), at = require_graph_apply(s);
  const DefinitionExpr *n = U(len, R(X)), *m = U(len, R(Y));
  return E(A(graph, A(add, n, m),
             ITE(IN(B, L(n)), A(at, L(U(t, R(X))), B),
                 A(at, L(U(t, R(Y))), A(sub, B, L(n))))));
}
GET(require_list_concat, "listConcat", 2, list_concat)
static Symbol list_cons(DefinitionState *s) {
  Symbol cat = require_list_concat(s), single = require_list_singleton(s);
  return E(A(cat, U(single, R(X)), R(Y)));
}
GET(require_list_cons, "listCons", 2, list_cons)
static Symbol list_snoc(DefinitionState *s) {
  Symbol cat = require_list_concat(s), single = require_list_singleton(s);
  return E(A(cat, R(X), U(single, R(Y))));
}
GET(require_list_snoc, "listSnoc", 2, list_snoc)
static Symbol list_tail(DefinitionState *s) {
  Operations o=operations(s);
  Symbol t=require_to_list(s),len=require_list_length(s),graph=require_function_graph(s),
    at=require_graph_apply(s),add=require_integer_add(s),un=definition_symbol(s,"set.Bigunion");
  return E(A(graph,U(un,U(len,R(X))),A(at,L(U(t,R(X))),A(add,ONE,B))));
}
GET(require_list_tail,"listTail",1,list_tail)
static Symbol list_set(DefinitionState *s) {
  Operations o=operations(s);
  Symbol norm=require_to_list(s),len=require_list_length(s),nat=require_to_nat(s),
    graph=require_function_graph(s),at=require_graph_apply(s);
  const DefinitionExpr *index=U(nat,P0(R(Y))),*value=P1(R(Y));
  return E(A(graph,U(len,R(X)),
    ITE(EQ(B,L(index)),L(value),A(at,L(U(norm,R(X))),B))));
}
GET(require_list_set,"listSet",2,list_set)
/* The index binder is internal. Rebase the caller's element body while
 * preserving its own bound argument; ctxLift alone would erase that argument. */
static Symbol list_map(DefinitionState *s) {
  Operations o=operations(s);
  Symbol graph=require_function_graph(s),at=require_graph_apply(s),
    len=require_list_length(s),norm=require_to_list(s),keep=require_ctx_keep(s),
    comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),
    let=definition_symbol(s,"context.Let");
  const DefinitionExpr *body=A(comp,R(Y),U(keep,R(tail))),
    *value=A(at,L(U(norm,R(X))),B);
  return E(A(graph,U(len,R(X)),A(let,value,body)));
}
Symbol require_list_map(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.lists.listMap.v1","listMap",2,2,list_map,NULL};
  return definition_require(s,&r);
}
static Symbol map_empty(DefinitionState *s) {
  Operations o=operations(s);Symbol map=require_list_map(s);
  return E(EQ(A(map,ZERO,R(Y)),ZERO));
}
static Symbol map_valid(DefinitionState*s) {
  Symbol map=require_list_map(s),valid=require_is_list(s);
  return E(U(valid,A(map,R(X),R(Y))));
}
static Symbol map_length(DefinitionState*s) {
  Operations o=operations(s);Symbol map=require_list_map(s),len=require_list_length(s);
  return E(EQ(U(len,A(map,R(X),R(Y))),U(len,R(X))));
}
static Symbol map_normalized(DefinitionState *s){
  Operations o=operations(s);Symbol map=require_list_map(s),list=require_to_list(s);
  return E(EQ(A(map,U(list,R(X)),R(Y)),A(map,R(X),R(Y))));
}
/* X=(list,index), Y is the element binder body. */
static Symbol map_value(DefinitionState*s) {
  Operations o=operations(s);Symbol map=require_list_map(s),len=require_list_length(s),
    at=require_graph_apply(s),norm=require_to_list(s),let=definition_symbol(s,"context.Let");
  return E(IMP(IN(V1,U(len,V0)),EQ(A(at,A(map,V0,R(Y)),V1),A(let,A(at,U(norm,V0),V1),R(Y)))));
}
static Symbol map_image(DefinitionState *s) {
  Operations o=operations(s);
  Symbol map=require_list_map(s),norm=require_to_list(s),range=require_function_image(s);
  Symbol image=definition_symbol(s,"set.Image");
  return E(EQ(U(range,A(map,R(X),R(Y))),A(image,U(range,U(norm,R(X))),R(Y))));
}
/* A first collision gives an injective block from its earlier occurrence up
 * to, but excluding, the later occurrence. Witness (prefix,u,middle,v,suffix)
 * is packed as (prefix,(u,(middle,(v,suffix)))). */
static Symbol map_collision_factor(DefinitionState *s){
  Operations o=operations(s);Symbol map=require_list_map(s),list=require_to_list(s),typed=require_is_list(s),
    inj=require_injective_function(s),cat=require_list_concat(s),cons=require_list_cons(s),let=definition_symbol(s,"context.Let"),
    keep=require_ctx_keep(s),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),exists=definition_symbol(s,"quant.Exists"),
    neg=definition_symbol(s,"bool.Not");
  const DefinitionExpr *p=P0(B),*u=P0(P1(B)),*mid=P0(P1(P1(B))),*v=P0(P1(P1(P1(B)))),*q=P1(P1(P1(P1(B))));
  const DefinitionExpr *label=A(comp,R(Y),U(keep,R(tail))),*block=A(cons,u,mid);
  const DefinitionExpr *shape=A(cat,p,A(cons,u,A(cat,mid,A(cons,v,q))));
  const DefinitionExpr *pieces=AND(U(typed,p),AND(U(typed,mid),U(typed,q)));
  const DefinitionExpr *facts=AND(EQ(L(U(list,R(X))),shape),AND(EQ(A(let,u,label),A(let,v,label)),U(inj,U(list,A(map,block,label)))));
  const DefinitionExpr *guard=AND(U(typed,R(X)),U(neg,U(inj,U(list,A(map,R(X),R(Y))))));
  return E(IMP(guard,U(exists,AND(pieces,facts))));
}
static Symbol map_singleton(DefinitionState*s) {
  Operations o=operations(s);Symbol map=require_list_map(s),single=require_list_singleton(s),let=definition_symbol(s,"context.Let");
  return E(EQ(A(map,U(single,R(X)),R(Y)),U(single,A(let,R(X),R(Y)))));
}
static Symbol map_concat(DefinitionState*s) {
  Operations o=operations(s);Symbol map=require_list_map(s),cat=require_list_concat(s);
  return E(EQ(A(map,A(cat,V0,V1),R(Y)),A(cat,A(map,V0,R(Y)),A(map,V1,R(Y)))));
}
static Symbol map_cons(DefinitionState*s) {
  Operations o=operations(s);Symbol map=require_list_map(s),cons=require_list_cons(s),let=definition_symbol(s,"context.Let");
  return E(EQ(A(map,A(cons,V0,V1),R(Y)),A(cons,A(let,V0,R(Y)),A(map,V1,R(Y)))));
}
static Symbol map_snoc(DefinitionState*s) {
  Operations o=operations(s);Symbol map=require_list_map(s),snoc=require_list_snoc(s),let=definition_symbol(s,"context.Let");
  return E(EQ(A(map,A(snoc,V0,V1),R(Y)),A(snoc,A(map,V0,R(Y)),A(let,V1,R(Y)))));
}
static Symbol map_prefix(DefinitionState*s) {
  Operations o=operations(s);Symbol map=require_list_map(s),prefix=require_list_prefix_of(s);
  return E(IMP(A(prefix,V0,V1),A(prefix,A(map,V0,R(Y)),A(map,V1,R(Y)))));
}
static Symbol cons_normalized(DefinitionState *s) {
  Operations o=operations(s);Symbol c=require_list_cons(s),t=require_to_list(s);
  return E(EQ(A(c,R(X),U(t,R(Y))),R(c)));
}
static Symbol cons_positive_in_tail(DefinitionState *s) {
  Operations o=operations(s);Symbol cons=require_list_cons(s),len=require_list_length(s),norm=require_to_list(s),
    at=require_graph_apply(s),image=require_function_image(s),neg=definition_symbol(s,"bool.Not");
  const DefinitionExpr *w=A(cons,V0,V1),*i=R(Y);
  const DefinitionExpr *guard=AND(IN(i,U(len,w)),U(neg,EQ(i,ZERO)));
  return E(IMP(guard,IN(A(at,U(norm,w),i),U(image,U(norm,V1)))));
}
static Symbol cons_concat(DefinitionState*s) {
  Operations o=operations(s);Symbol cons=require_list_cons(s),cat=require_list_concat(s);
  return E(EQ(A(cat,A(cons,V0,V1),R(Y)),A(cons,V0,A(cat,V1,R(Y)))));
}
static Symbol tail_bounded_value(DefinitionState*s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),tail=require_list_tail(s),len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s);
  const DefinitionExpr *si=U(succ,R(Y)),*rest=U(tail,R(X));
  return E(IMP(U(nat,R(Y)),EQ(
    ITE(IN(si,U(len,R(X))),A(at,U(norm,R(X)),si),ZERO),
    ITE(IN(R(Y),U(len,rest)),A(at,U(norm,rest),R(Y)),ZERO))));
}
static Symbol graph_shape(DefinitionState*s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),nat=require_natural(s),valid=require_is_list(s),len=require_list_length(s);
  return E(IMP(U(nat,R(X)),AND(U(valid,R(graph)),EQ(U(len,R(graph)),R(X)))));
}
/* X=(head,tail), Y=prefix length in the tail. */
static Symbol prefix_graph_cons(DefinitionState*s){
 Operations o=operations(s);Symbol nat=require_natural(s),subset=definition_symbol(s,"set.Subset"),len=require_list_length(s),
  graph=require_function_graph(s),cons=require_list_cons(s),norm=require_to_list(s),at=require_graph_apply(s),succ=require_successor(s);
 const DefinitionExpr *word=A(cons,V0,V1),*head=A(graph,U(succ,R(Y)),A(at,L(U(norm,word)),B)),
  *tail=A(graph,R(Y),A(at,L(U(norm,V1)),B));
 return E(IMP(AND(U(nat,R(Y)),A(subset,R(Y),U(len,V1))),EQ(head,A(cons,V0,tail))));
}
static Symbol tail_prefix_graph(DefinitionState*s){
 Operations o=operations(s);Symbol nat=require_natural(s),subset=definition_symbol(s,"set.Subset"),len=require_list_length(s),
  graph=require_function_graph(s),cons=require_list_cons(s),norm=require_to_list(s),at=require_graph_apply(s),add=require_integer_add(s);
 const DefinitionExpr *word=A(cons,V0,V1),
  *left=A(graph,R(Y),A(at,L(U(norm,word)),A(add,ONE,B))),
  *right=A(graph,R(Y),A(at,L(U(norm,V1)),B));
 return E(IMP(AND(U(nat,R(Y)),A(subset,R(Y),U(len,V1))),EQ(left,right)));
}
static Symbol graph_cons(DefinitionState*s) {
  Operations o=operations(s);Symbol graph=require_function_graph(s),nat=require_natural(s),succ=require_successor(s),cons=require_list_cons(s),keep=require_ctx_keep(s),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *shift=A(let,U(succ,B),A(comp,R(Y),U(keep,R(tail))));
  return E(IMP(U(nat,R(X)),EQ(A(graph,U(succ,R(X)),R(Y)),A(cons,A(let,ZERO,R(Y)),A(graph,R(X),shift)))));
}
/* X=(head,tail), Y=(prefix length,predicate body). */
static Symbol prefix_count_cons(DefinitionState*s){
  Operations o=operations(s);Symbol select=require_select(s),card=require_cardinality(s),nat=require_natural(s),
    cons=require_list_cons(s),normal=require_to_list(s),len=require_list_length(s),at=require_graph_apply(s),
    succ=require_successor(s),next=require_natural_successor(s),keep=require_ctx_keep(s),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),subset=definition_symbol(s,"set.Subset");
  const DefinitionExpr *n=P0(R(Y)),*predicate=P1(R(Y)),*body=A(comp,predicate,U(keep,R(tail))),
    *word=A(cons,V0,V1),*left=A(let,A(at,L(U(normal,word)),B),body),
    *right=A(let,A(at,L(U(normal,V1)),B),body),*count=U(card,A(select,n,right));
  return E(IMP(AND(U(nat,n),A(subset,n,U(len,V1))),
    EQ(U(card,A(select,U(succ,n),left)),ITE(A(let,V0,predicate),U(next,count),count))));
}
static Symbol prefix_rank_cons(DefinitionState*s){
  Operations o=operations(s);Symbol select=require_select(s),nc=require_nat_cardinality(s),meet=require_intersection(s),nat=require_natural(s),
    cons=require_list_cons(s),normal=require_to_list(s),len=require_list_length(s),at=require_graph_apply(s),
    succ=require_successor(s),next=require_natural_successor(s),keep=require_ctx_keep(s),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),subset=definition_symbol(s,"set.Subset");
  const DefinitionExpr *n=P0(R(Y)),*predicate=P1(R(Y)),*body=A(comp,predicate,U(keep,R(tail))),
    *word=A(cons,V0,V1),*left=A(let,A(at,L(U(normal,word)),B),body),
    *right=A(let,A(at,L(U(normal,V1)),B),body),
    *count=U(nc,A(meet,A(select,U(len,V1),right),n));
  return E(IMP(AND(U(nat,n),A(subset,n,U(len,V1))),
    EQ(U(nc,A(meet,A(select,U(len,word),left),U(succ,n))),ITE(A(let,V0,predicate),U(next,count),count))));
}
/* Full-list natural counting; X=(head,tail), Y is the predicate body. */
static Symbol filter_count_cons(DefinitionState*s){
  Operations o=operations(s);Symbol select=require_select(s),nc=require_nat_cardinality(s),
    cons=require_list_cons(s),normal=require_to_list(s),len=require_list_length(s),at=require_graph_apply(s),
    next=require_natural_successor(s),keep=require_ctx_keep(s),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *body=A(comp,R(Y),U(keep,R(tail))),*word=A(cons,V0,V1),
    *left=A(let,A(at,L(U(normal,word)),B),body),
    *right=A(let,A(at,L(U(normal,V1)),B),body),*count=U(nc,A(select,U(len,V1),right));
  return E(EQ(U(nc,A(select,U(len,word),left)),ITE(A(let,V0,R(Y)),U(next,count),count)));
}
/* Cons is injective in its head and normalized tail, for arbitrary inputs. */
static Symbol cons_equality(DefinitionState *s) {
  Operations o=operations(s);Symbol cons=require_list_cons(s),normal=require_to_list(s);
  const DefinitionExpr *a=P0(R(X)),*b=P1(R(X)),*c=P0(R(Y)),*d=P1(R(Y));
  return E(EQ(EQ(A(cons,a,b),A(cons,c,d)),AND(EQ(a,c),EQ(U(normal,b),U(normal,d)))));
}
/* Equal split positions make concatenation injective in its two blocks. */
static Symbol concat_equality(DefinitionState *s) {
  Operations o=operations(s);Symbol concat=require_list_concat(s),normal=require_to_list(s),length=require_list_length(s);
  const DefinitionExpr *a=P0(R(X)),*b=P1(R(X)),*c=P0(R(Y)),*d=P1(R(Y));
  return E(IMP(EQ(U(length,a),U(length,c)),
    EQ(EQ(A(concat,a,b),A(concat,c,d)),
       AND(EQ(U(normal,a),U(normal,c)),EQ(U(normal,b),U(normal,d))))));
}
/* A nonempty normalized list is recovered from its head and tail. Include
 * the decreasing length equation used by structural list induction. */
static Symbol nonempty_decomposition(DefinitionState *s) {
  Operations o=operations(s);Symbol tail=require_list_tail(s),cons=require_list_cons(s),
    normal=require_to_list(s),length=require_list_length(s),at=require_graph_apply(s),succ=require_successor(s),neg=definition_symbol(s,"bool.Not");
  const DefinitionExpr *l=U(normal,R(X)),*rest=U(tail,R(X)),*n=U(length,R(X));
  return E(IMP(U(neg,EQ(n,ZERO)),AND(EQ(n,U(succ,U(length,rest))),
    EQ(l,A(cons,A(at,l,ZERO),rest)))));
}
static Symbol nonempty_snoc_decomposition(DefinitionState *s) {
  Operations o=operations(s);Symbol normal=require_to_list(s),length=require_list_length(s),
    prefix=require_list_prefix(s),succ=require_successor(s),last=require_list_last_or(s),snoc=require_list_snoc(s),
    neg=definition_symbol(s,"bool.Not"),previous=definition_symbol(s,"set.Bigunion");
  const DefinitionExpr *n=U(length,R(X)),*before=A(prefix,R(X),U(previous,n));
  return E(IMP(U(neg,EQ(n,ZERO)),AND(EQ(n,U(succ,U(length,before))),
    EQ(U(normal,R(X)),A(snoc,before,A(last,R(X),ZERO))))));
}
static Symbol tail_cons(DefinitionState *s) {
  Operations o=operations(s);Symbol tail=require_list_tail(s),cons=require_list_cons(s),t=require_to_list(s);
  return E(EQ(U(tail,R(cons)),U(t,R(Y))));
}
static Symbol tail_length_bound(DefinitionState*s) {
  Symbol len=require_list_length(s),tail=require_list_tail(s),subset=definition_symbol(s,"set.Subset");
  return E(A(subset,U(len,U(tail,R(X))),U(len,R(X))));
}
static Symbol tail_length_shorter(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),tail=require_list_tail(s),neg=definition_symbol(s,"bool.Not");
  return E(IMP(U(neg,EQ(U(len,R(X)),ZERO)),IN(U(len,U(tail,R(X))),U(len,R(X)))));
}
static Symbol tail_empty(DefinitionState *s) {
  Operations o=operations(s);Symbol tail=require_list_tail(s);
  return E(EQ(U(tail,ZERO),ZERO));
}
static Symbol tail_normalized(DefinitionState *s) {
  Operations o=operations(s);Symbol tail=require_list_tail(s),t=require_to_list(s);
  return E(EQ(U(tail,U(t,R(X))),U(tail,R(X))));
}
static Symbol empty(DefinitionState *s) {
  Operations o = operations(s);
  Symbol p = require_is_list(s);
  return E(U(p, ZERO));
}
static Symbol valid(DefinitionState *s) {
  Symbol p = require_is_list(s), t = require_to_list(s);
  return E(U(p, U(t, R(X))));
}
static Symbol identity(DefinitionState *s) {
  Operations o = operations(s);
  Symbol p = require_is_list(s), t = require_to_list(s);
  return E(IMP(U(p, R(X)), EQ(U(t, R(X)), R(X))));
}
static Symbol idempotent(DefinitionState *s) {
  Operations o = operations(s);
  Symbol t = require_to_list(s);
  return E(EQ(U(t, U(t, R(X))), U(t, R(X))));
}
static Symbol length_natural(DefinitionState *s) {
  Symbol n = require_natural(s), len = require_list_length(s);
  return E(U(n, U(len, R(X))));
}
static Symbol length_normalized(DefinitionState *s) {
  Operations o = operations(s);
  Symbol len = require_list_length(s), t = require_to_list(s);
  return E(EQ(U(len, U(t, R(X))), U(len, R(X))));
}
static Symbol length_empty(DefinitionState *s) {
  Operations o = operations(s);
  Symbol len = require_list_length(s);
  return E(EQ(U(len, ZERO), ZERO));
}
static Symbol single_valid(DefinitionState *s) {
  Symbol p = require_is_list(s), single = require_list_singleton(s);
  return E(U(p, U(single, R(X))));
}
static Symbol single_length(DefinitionState *s) {
  Operations o = operations(s);
  Symbol len = require_list_length(s), single = require_list_singleton(s);
  return E(EQ(U(len, U(single, R(X))), ONE));
}
static Symbol single_value(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), single = require_list_singleton(s);
  return E(EQ(A(at, U(single, R(X)), ZERO), R(X)));
}
static Symbol concat_valid(DefinitionState *s) {
  Symbol p = require_is_list(s), cat = require_list_concat(s);
  return E(U(p, R(cat)));
}
static Symbol concat_length(DefinitionState *s) {
  Operations o = operations(s);
  Symbol len = require_list_length(s), cat = require_list_concat(s),
         add = require_integer_add(s);
  return E(EQ(U(len, R(cat)), A(add, U(len, R(X)), U(len, R(Y)))));
}
static Symbol concat_normalized(DefinitionState *s) {
  Operations o = operations(s);
  Symbol t = require_to_list(s), cat = require_list_concat(s);
  return E(EQ(A(cat, U(t, R(X)), U(t, R(Y))), R(cat)));
}
static Symbol concat_value(DefinitionState *s) {
  Operations o = operations(s);
  Symbol t = require_to_list(s), len = require_list_length(s),
         cat = require_list_concat(s), add = require_integer_add(s),
         sub = require_integer_sub(s), at = require_graph_apply(s);
  const DefinitionExpr *n = U(len, V0), *m = U(len, V1);
  return E(
      IMP(IN(R(Y), A(add, n, m)), EQ(A(at, A(cat, V0, V1), R(Y)),
                                     ITE(IN(R(Y), n), A(at, U(t, V0), R(Y)),
                                         A(at, U(t, V1), A(sub, R(Y), n))))));
}
static Symbol concat_left(DefinitionState *s) {
  Operations o = operations(s);
  Symbol t = require_to_list(s), len = require_list_length(s),
         cat = require_list_concat(s), at = require_graph_apply(s);
  return E(IMP(IN(R(Y), U(len, V0)),
               EQ(A(at, A(cat, V0, V1), R(Y)), A(at, U(t, V0), R(Y)))));
}
static Symbol concat_right(DefinitionState *s) {
  Operations o = operations(s);
  Symbol t = require_to_list(s), len = require_list_length(s),
         cat = require_list_concat(s), at = require_graph_apply(s),
         add = require_integer_add(s);
  return E(IMP(IN(R(Y), U(len, V1)),
               EQ(A(at, A(cat, V0, V1), A(add, U(len, V0), R(Y))),
                  A(at, U(t, V1), R(Y)))));
}
static Symbol empty_left(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cat = require_list_concat(s), t = require_to_list(s);
  return E(EQ(A(cat, ZERO, R(X)), U(t, R(X))));
}
static Symbol empty_right(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cat = require_list_concat(s), t = require_to_list(s);
  return E(EQ(A(cat, R(X), ZERO), U(t, R(X))));
}
static Symbol assoc(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cat = require_list_concat(s);
  return E(EQ(A(cat, A(cat, V0, V1), R(Y)), A(cat, V0, A(cat, V1, R(Y)))));
}
static Symbol cons_valid(DefinitionState *s) {
  Symbol p = require_is_list(s), c = require_list_cons(s);
  return E(U(p, R(c)));
}
static Symbol snoc_valid(DefinitionState *s) {
  Symbol p = require_is_list(s), c = require_list_snoc(s);
  return E(U(p, R(c)));
}
static Symbol cons_length(DefinitionState *s) {
  Operations o = operations(s);
  Symbol len = require_list_length(s), c = require_list_cons(s),
         succ = require_natural_successor(s);
  return E(EQ(U(len, R(c)), U(succ, U(len, R(Y)))));
}
static Symbol snoc_length(DefinitionState *s) {
  Operations o = operations(s);
  Symbol len = require_list_length(s), c = require_list_snoc(s),
         succ = require_natural_successor(s);
  return E(EQ(U(len, R(c)), U(succ, U(len, R(X)))));
}
static Symbol cons_head(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), c = require_list_cons(s);
  return E(EQ(A(at, R(c), ZERO), R(X)));
}
static Symbol snoc_last(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), c = require_list_snoc(s),
         len = require_list_length(s);
  return E(EQ(A(at, R(c), U(len, R(X))), R(Y)));
}
/* Function application and extensionality remain the function interface. */
static Symbol singleton_image(DefinitionState *s) {
  Operations o=operations(s);Symbol single=require_list_singleton(s),image=require_function_image(s),set_single=definition_symbol(s,"set.Singleton");
  return E(EQ(U(image,U(single,R(X))),U(set_single,R(X))));
}
static Symbol length_valid(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_is_list(s),len=require_list_length(s),domain=require_function_domain(s);
  return E(IMP(U(valid,R(X)),EQ(U(len,R(X)),U(domain,R(X)))));
}
/* X=(head,tail); the index is natural because it belongs to the length. */
static Symbol cons_tail_value(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),at=require_graph_apply(s),
    cons=require_list_cons(s),norm=require_to_list(s),succ=require_successor(s);
  return E(IMP(IN(R(Y),U(len,V1)),EQ(A(at,A(cons,V0,V1),U(succ,R(Y))),A(at,U(norm,V1),R(Y)))));
}
static Symbol snoc_old_value(DefinitionState *s) {
  Operations o=operations(s);Symbol snoc=require_list_snoc(s),len=require_list_length(s),at=require_graph_apply(s),t=require_to_list(s);
  return E(IMP(IN(P1(R(Y)),U(len,R(X))),EQ(A(at,A(snoc,R(X),P0(R(Y))),P1(R(Y))),A(at,U(t,R(X)),P1(R(Y))))));
}
static Symbol snoc_normalized(DefinitionState *s) {
  Operations o=operations(s);Symbol snoc=require_list_snoc(s),normal=require_to_list(s);
  return E(EQ(A(snoc,U(normal,R(X)),R(Y)),R(snoc)));
}
static Symbol snoc_characterization(DefinitionState *s) {
  Operations o=operations(s);Symbol snoc=require_list_snoc(s),len=require_list_length(s),at=require_graph_apply(s),t=require_to_list(s),fn=require_function(s),domain=require_function_domain(s),next=require_natural_successor(s),all=definition_symbol(s,"quant.AllImpl");
  const DefinitionExpr *n=U(len,V0),*old=A(all,IN(B,L(n)),EQ(A(at,L(R(Y)),B),A(at,L(U(t,V0)),B)));
  const DefinitionExpr *premise=AND(U(fn,R(Y)),AND(EQ(U(domain,R(Y)),U(next,n)),AND(old,EQ(A(at,R(Y),n),V1))));
  return E(IMP(premise,EQ(R(Y),A(snoc,V0,V1))));
}
#define CHALLENGE(name, desc, arity, body)                                     \
  {                                                                            \
    name, desc, { "challenge.lists." name ".v1", NULL, arity, 0, body, NULL }  \
  }
static Symbol snoc_image(DefinitionState *s) {
  Symbol snoc=require_list_snoc(s),range=require_function_image(s),to=require_to_list(s),join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
  Operations o=operations(s);
  return E(EQ(U(range,A(snoc,R(X),R(Y))),A(join,U(range,U(to,R(X))),U(single,R(Y)))));
}
static Symbol list_finite(DefinitionState *s) {
  return E(U(require_finite(s),U(require_to_list(s),R(X))));
}
static Symbol list_image_finite(DefinitionState *s) {
  return E(U(require_finite(s),U(require_function_image(s),U(require_to_list(s),R(X)))));
}
static Symbol list_cardinality(DefinitionState *s) {
  Operations o=operations(s);return E(EQ(U(require_cardinality(s),U(require_to_list(s),R(X))),U(require_list_length(s),R(X))));
}
static Symbol list_image_cardinality(DefinitionState *s) {
  Symbol sub=definition_symbol(s,"set.Subset");return E(A(sub,U(require_cardinality(s),U(require_function_image(s),U(require_to_list(s),R(X)))),U(require_list_length(s),R(X))));
}
static Symbol list_injective_range_count(DefinitionState *s){
  Operations o=operations(s);Symbol list=require_to_list(s),inj=require_injective_function(s),range=require_function_image(s),
    len=require_list_length(s),card=require_nat_cardinality(s);
  const DefinitionExpr *w=U(list,R(X));
  return E(IMP(U(inj,w),EQ(U(card,U(range,w)),U(len,R(X)))));
}
static Symbol finite_list_enumeration(DefinitionState *s) {
  Operations o=operations(s);Symbol ex=definition_symbol(s,"quant.Exists"),inj=require_injective_function(s),list=require_is_list(s),len=require_list_length(s),range=require_function_image(s),card=require_cardinality(s);
  return E(IMP(U(require_finite(s),R(X)),U(ex,AND(U(list,B),AND(U(inj,B),AND(EQ(U(len,B),L(U(card,R(X)))),EQ(U(range,B),L(R(X)))))))));
}
static Symbol finite_list_image(DefinitionState *s) {
  Operations o=operations(s);Symbol ex=definition_symbol(s,"quant.Exists"),list=require_is_list(s),range=require_function_image(s);
  return E(EQ(U(require_finite(s),R(X)),U(ex,AND(U(list,B),EQ(U(range,B),L(R(X)))))));
}
static Symbol concat_image(DefinitionState *s) {
  Operations o=operations(s);Symbol im=require_function_image(s),t=require_to_list(s),join=definition_symbol(s,"set.Union2");
  return E(EQ(U(im,A(require_list_concat(s),R(X),R(Y))),A(join,U(im,U(t,R(X))),U(im,U(t,R(Y))))));
}
/* Bounded sequences use arbitrary total graph evaluation; validity as a list
 * is deliberately unnecessary. The common induction accepts a binder body. */
static Symbol bounded_induction(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),let=definition_symbol(s,"context.Let"),round=definition_symbol(s,"ite.RoundBool"),all=definition_symbol(s,"quant.AllImpl");
  const DefinitionExpr *body=R(Y);
  /* ctxLift protects the free predicate, not its bound argument. */
  Symbol keep=require_ctx_keep(s),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *p=A(comp,body,U(keep,R(tail)));
  return E(IMP(AND(U(nat,R(X)),AND(U(round,A(let,ZERO,body)),A(all,IN(B,L(R(X))),IMP(U(round,A(let,B,p)),U(round,A(let,U(succ,B),p)))))),U(round,A(let,R(X),body))));
}
/* Bounded index induction specialized to the length of a normalized list. */
static Symbol list_index_induction(DefinitionState *s) {
  Operations o=operations(s);Symbol let=definition_symbol(s,"context.Let"),round=definition_symbol(s,"ite.RoundBool"),all=definition_symbol(s,"quant.AllImpl"),succ=require_successor(s),keep=require_ctx_keep(s),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),length=require_list_length(s);
  const DefinitionExpr *p=A(comp,R(Y),U(keep,R(tail))),*n=U(length,R(X));
  return E(IMP(AND(U(round,A(let,ZERO,R(Y))),A(all,IN(B,L(n)),IMP(U(round,A(let,B,p)),U(round,A(let,U(succ,B),p))))),U(round,A(let,n,R(Y)))));
}
/* A predicate on normalized lists, with one paired (head,tail) step. */
static Symbol oriented_structural_induction(DefinitionState*s,bool fromLast){
 Operations o=operations(s);Symbol normal=require_to_list(s),keep=require_ctx_keep(s),
  comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),
  let=definition_symbol(s,"context.Let"),round=definition_symbol(s,"ite.RoundBool"),all=definition_symbol(s,"quant.All");
 const DefinitionExpr*p=A(comp,R(X),U(keep,R(tail)));
 Symbol extend=fromLast?require_list_snoc(s):require_list_cons(s);
 const DefinitionExpr *old=fromLast?P0(B):P1(B);
 return E(IMP(AND(U(round,A(let,ZERO,R(X))),
   U(all,IMP(U(round,A(let,U(normal,old),p)),U(round,A(let,A(extend,P0(B),P1(B)),p))))),
   U(all,U(round,A(let,U(normal,B),p)))));
}
static Symbol structural_induction(DefinitionState*s){return oriented_structural_induction(s,false);}
static Symbol snoc_induction(DefinitionState*s){return oriented_structural_induction(s,true);}
static Symbol finite_predicate_chain(DefinitionState *s) {
  Operations o=operations(s);Symbol all=definition_symbol(s,"quant.AllImpl"),nat=require_natural(s),next=require_natural_successor(s),apply=require_graph_apply(s),round=definition_symbol(s,"ite.RoundBool");
  const DefinitionExpr *value=U(round,A(apply,L(R(Y)),B)),*following=U(round,A(apply,L(R(Y)),U(next,B)));
  return E(IMP(AND(U(nat,R(X)),AND(U(round,A(apply,R(Y),ZERO)),A(all,IN(B,L(R(X))),IMP(value,following)))),U(round,A(apply,R(Y),R(X)))));
}
static Symbol finite_sequence_constant(DefinitionState *s) {
  Operations o=operations(s);Symbol all=definition_symbol(s,"quant.AllImpl"),nat=require_natural(s),next=require_natural_successor(s),apply=require_graph_apply(s);
  const DefinitionExpr *steps=A(all,IN(B,L(R(X))),EQ(A(apply,L(R(Y)),B),A(apply,L(R(Y)),U(next,B))));
  return E(IMP(AND(U(nat,R(X)),steps),EQ(A(apply,R(Y),ZERO),A(apply,R(Y),R(X)))));
}
static Symbol cyclic_index(DefinitionState*s){
 Operations o=operations(s);Symbol len=require_list_length(s),next=require_natural_successor(s);const DefinitionExpr*n=U(len,R(X)),*k=U(next,R(Y));
 return E(IMP(IN(R(Y),n),IN(ITE(EQ(k,n),ZERO,k),n)));
}
static Symbol nonempty_valid(DefinitionState*s){
 Operations o=operations(s);Symbol not=definition_symbol(s,"bool.Not");return E(IMP(U(not,EQ(U(require_list_length(s),R(X)),ZERO)),U(require_is_list(s),R(X))));
}
static Symbol head_or_empty(DefinitionState*s){Operations o=operations(s);return E(EQ(A(require_list_head_or(s),ZERO,R(X)),R(X)));}
static Symbol head_or_cons(DefinitionState*s){Operations o=operations(s);Symbol op=require_list_head_or(s),cons=require_list_cons(s);return E(EQ(A(op,A(cons,V0,V1),R(Y)),V0));}
static const DefinitionChallenge challenges[] = {
    {"natural-or-fold-zero","Empty raw disjunction is false", {"challenge.lists.natural-or-fold-zero.v1",NULL,2,2,natural_or_zero,NULL}},
    {"natural-or-fold-singleton","A one-element disjunction is its only value", {"challenge.lists.natural-or-fold-singleton.v1",NULL,2,2,natural_or_singleton,NULL}},
    {"natural-or-fold-head","Split off the first raw disjunct", {"challenge.lists.natural-or-fold-head.v1",NULL,2,2,natural_or_head,NULL}},
    {"natural-or-fold-congruence","Pointwise equal values give equal raw disjunctions", {"challenge.lists.natural-or-fold-congruence.v1",NULL,2,2,natural_or_congruence,NULL}},
    {"natural-or-fold-successor","Raw disjunction appends the last predicate value", {"challenge.lists.natural-or-fold-successor.v1",NULL,2,2,natural_or_successor,NULL}},
    {"natural-or-fold-round","Rounded raw disjunction equals bounded existential quantification", {"challenge.lists.natural-or-fold-round.v1",NULL,2,2,natural_or_round,NULL}},
    {"list-or-fold-round","Rounded list disjunction equals existence in its image", {"challenge.lists.list-or-fold-round.v1",NULL,2,2,list_or_round,NULL}},
    {"list-or-fold-empty","Empty raw list disjunction is false", {"challenge.lists.list-or-fold-empty.v1",NULL,2,2,list_or_empty,NULL}},
    {"list-or-fold-raw-cons","Raw disjunction separates head and tail; X=(head,tail)", {"challenge.lists.list-or-fold-raw-cons.v1",NULL,2,2,list_or_raw_cons,NULL}},
    {"list-or-fold-raw-concat","Raw disjunction distributes over concatenation; X=(left,right)", {"challenge.lists.list-or-fold-raw-concat.v1",NULL,2,2,list_or_raw_concat,NULL}},
    {"list-or-fold-indexed","Raw list disjunction is its indexed natural fold", {"challenge.lists.list-or-fold-indexed.v1",NULL,2,2,list_or_indexed,NULL}},
    {"natural-or-fold-recursion","Raw disjunction equals the direct OR recursion on a natural prefix", {"challenge.lists.natural-or-fold-recursion.v1",NULL,2,2,natural_or_recursion,NULL}},
    {"natural-or-fold-upper-bound","A raw join is below p exactly when all its terms are; Y=(p,F)", {"challenge.lists.natural-or-fold-upper-bound.v1",NULL,2,0,natural_or_bound,NULL}},
    {"natural-or-fold-scale","A common raw Boolean weight distributes through the natural join; Y=(weight,F)", {"challenge.lists.natural-or-fold-scale.v1",NULL,2,0,natural_or_scale,NULL}},
    {"finite-or-fold-scale","A common raw Boolean weight distributes through the finite join; Y=(weight,F)", {"challenge.lists.finite-or-fold-scale.v1",NULL,2,0,finite_or_scale,NULL}},
    {"finite-or-fold-upper-bound","Raw finite disjunction has exactly the common Boolean upper bounds; Y=(p,F)", {"challenge.lists.finite-or-fold-upper-bound.v1",NULL,2,0,finite_or_bound,NULL}},
    {"finite-or-fold-image","Raw disjunction reindexes through an arbitrary image; Y=(F,P)", {"challenge.lists.finite-or-fold-image.v1",NULL,2,0,finite_or_image,NULL}},
    {"finite-or-fold-union","Raw disjunction sends finite union to Boolean join; X=(A,B)", {"challenge.lists.finite-or-fold-union.v1",NULL,2,2,finite_or_union,NULL}},
    {"finite-or-fold-product","Raw join over a finite Cartesian product equals iterated joins; X=(A,B)", {"challenge.lists.finite-or-fold-product.v1",NULL,2,2,finite_or_product,NULL}},
    {"finite-or-fold-singleton","The raw join over a singleton evaluates its predicate without rounding", {"challenge.lists.finite-or-fold-singleton.v1",NULL,2,2,finite_or_singleton,NULL}},
    {"finite-choice-or-fold-round","Rounded disjunction over the finite choice enumeration equals existence in the set", {"challenge.lists.finite-choice-or-fold-round.v1",NULL,2,2,finite_choice_or_round,NULL}},
    {"finite-choice-or-fold-recursion-round","The direct OR recursion over finite choice enumeration equals existence after rounding", {"challenge.lists.finite-choice-or-fold-recursion-round.v1",NULL,2,2,finite_choice_or_recursion_round,NULL}},
    {"list-and-fold-round","Rounded list conjunction is universal quantification over its image", {"challenge.lists.list-and-fold-round.v1",NULL,2,2,list_and_round,NULL}},
    {"list-and-fold-empty","The empty raw list conjunction is true", {"challenge.lists.list-and-fold-empty.v1",NULL,2,2,list_and_empty,NULL}},
    {"list-and-fold-cons","Rounded conjunction of cons separates head and tail; X=(head,tail)", {"challenge.lists.list-and-fold-cons.v1",NULL,2,2,list_and_cons,NULL}},
    {"list-and-fold-raw-cons","Raw conjunction of cons separates head and tail without rounding; X=(head,tail)", {"challenge.lists.list-and-fold-raw-cons.v1",NULL,2,2,list_and_raw_cons,NULL}},
    {"list-and-fold-normalized","Raw conjunction ignores list normalization", {"challenge.lists.list-and-fold-normalized.v1",NULL,2,2,list_and_normalized,NULL}},
    {"list-and-fold-raw-concat","Raw conjunction distributes over concatenation without rounding; X=(left,right)", {"challenge.lists.list-and-fold-raw-concat.v1",NULL,2,2,list_and_raw_concat,NULL}},
    {"list-and-fold-concat","Rounded conjunction distributes over concatenation; X=(left,right)", {"challenge.lists.list-and-fold-concat.v1",NULL,2,2,list_and_concat,NULL}},
    {"natural-and-fold-zero","Empty raw conjunction is true", {"challenge.lists.natural-and-fold-zero.v1",NULL,2,2,natural_and_zero,NULL}},
    {"natural-and-fold-successor","Raw conjunction appends the last predicate value", {"challenge.lists.natural-and-fold-successor.v1",NULL,2,2,natural_and_successor,NULL}},
    {"natural-and-fold-round","Rounded raw conjunction equals bounded universal quantification", {"challenge.lists.natural-and-fold-round.v1",NULL,2,2,natural_and_round,NULL}},
    {"natural-and-fold-round-map","Rounding a raw conjunction equals folding rounded entries", {"challenge.lists.natural-and-fold-round-map.v1",NULL,2,2,natural_and_round_map,NULL}},
    {"natural-and-fold-head","Raw conjunction separates the first value from its shifted tail", {"challenge.lists.natural-and-fold-head.v1",NULL,2,2,natural_and_head,NULL}},
    {"natural-and-fold-congruence","Pointwise agreement below the count preserves raw conjunction; Y=(F,G)", {"challenge.lists.natural-and-fold-congruence.v1",NULL,2,0,natural_and_congruence,NULL}},
    {"natural-and-fold-split","A raw finite conjunction splits over adjacent normalized intervals; X=(m,n)", {"challenge.lists.natural-and-fold-split.v1",NULL,2,2,natural_and_split,NULL}},
    {"natural-and-fold-member","A bounded entry follows from the raw finite conjunction; X=(length,index)", {"challenge.lists.natural-and-fold-member.v1",NULL,2,2,natural_and_member,NULL}},
    CHALLENGE("list-head-or-empty","The head of the empty list is its supplied default",1,head_or_empty),
    CHALLENGE("list-head-or-cons","The head of cons is its element, independently of the default; X=(head,tail)",2,head_or_cons),
    CHALLENGE("list-cyclic-index","Cyclic successor stays within a list index domain",2,cyclic_index),
    CHALLENGE("list-nonempty-valid","An input with nonzero normalized length is a list",1,nonempty_valid),
#define MAP_CHALLENGE(n,d,f) {n,d,{"challenge.lists." n ".v1",NULL,2,2,f,NULL}}
    MAP_CHALLENGE("list-map-valid","Mapping any body produces a list",map_valid),
    MAP_CHALLENGE("list-map-length","Mapping preserves normalized list length",map_length),
    MAP_CHALLENGE("list-map-normalized","Mapping uses the normalized source list",map_normalized),
    MAP_CHALLENGE("list-map-value","Mapping evaluates the body at each valid entry; X=(list,index)",map_value),
    MAP_CHALLENGE("list-map-image","The range of a mapped list is the image of its original range",map_image),
    MAP_CHALLENGE("list-map-collision-factor","An injectivity collision factors a list at two equal labels around an injectively labelled block",map_collision_factor),
    MAP_CHALLENGE("list-map-singleton","Mapping a singleton evaluates the body once",map_singleton),
    MAP_CHALLENGE("list-map-concat","Mapping distributes over concatenation; X=(a,b)",map_concat),
    MAP_CHALLENGE("list-map-cons","Mapping commutes with cons; X=(element,tail)",map_cons),
    MAP_CHALLENGE("list-map-snoc","Mapping commutes with snoc; X=(prefix,element)",map_snoc),
    MAP_CHALLENGE("list-map-prefix","Mapping preserves prefix inclusion; X=(prefix,list)",map_prefix),
#undef MAP_CHALLENGE
    {"list-map-empty","Mapping any body over an empty list gives the empty list", {"challenge.lists.list-map-empty.v1",NULL,2,2,map_empty,NULL}},
    {"list-index-induction","Predicate induction through the length of a normalized list", {"challenge.lists.list-index-induction.v1",NULL,2,2,list_index_induction,NULL}},
    CHALLENGE("finite-predicate-chain","Predicate propagation along arbitrary indexed values",2,finite_predicate_chain),
    CHALLENGE("finite-sequence-constant","Equal consecutive values give equal endpoints",2,finite_sequence_constant),
    {"bounded-induction","Bounded predicate induction, with Y binding its index", {"challenge.lists.bounded-induction.v1",NULL,2,2,bounded_induction,NULL}},
    {"list-structural-induction","Induction on normalized lists from empty and cons, with X binding the list", {"challenge.lists.list-structural-induction.v1",NULL,1,1,structural_induction,NULL}},
    {"list-snoc-induction","Induction on normalized lists from empty and snoc, with X binding the list", {"challenge.lists.list-snoc-induction.v1",NULL,1,1,snoc_induction,NULL}},
    CHALLENGE("list-finite","The normalized list has a finite graph",1,list_finite),
    CHALLENGE("list-image-finite","The normalized list has a finite image",1,list_image_finite),
    CHALLENGE("list-cardinality","The cardinality of the normalized list graph is its length",1,list_cardinality),
    CHALLENGE("list-image-cardinality","The image cardinality is bounded by list length",1,list_image_cardinality),
    CHALLENGE("list-injective-range-count","The range of an injective normalized list has its length in distinct values",1,list_injective_range_count),
    CHALLENGE("finite-list-enumeration","A finite set has an injective list enumeration of length card(X)",1,finite_list_enumeration),
    CHALLENGE("finite-list-image","Finite sets are exactly images of lists",1,finite_list_image),
    CHALLENGE("list-concat-image","Concatenation image is the union of the normalized input images",2,concat_image),
    CHALLENGE("list-cons-normalized","Cons ignores normalization of its tail",2,cons_normalized),
    CHALLENGE("list-cons-concat","Concatenation preserves a cons head; X=(head,tail)",2,cons_concat),
    CHALLENGE("list-tail-bounded-value","Removing the head shifts bounded lookup, including out-of-range indices",2,tail_bounded_value),
    {"list-graph-shape","A function graph on a natural domain is a list of that length", {"challenge.lists.list-graph-shape.v1",NULL,2,2,graph_shape,NULL}},
    CHALLENGE("list-prefix-graph-cons","An indexed list prefix splits at its first element",2,prefix_graph_cons),
    CHALLENGE("list-tail-prefix-graph","A prefix after a new head is the same prefix of the tail",2,tail_prefix_graph),
    {"list-graph-cons","A successor function graph separates into head and shifted tail", {"challenge.lists.list-graph-cons.v1",NULL,2,2,graph_cons,NULL}},
    CHALLENGE("list-prefix-count-cons","Counting selected indices of a cons separates the head and bounded tail",2,prefix_count_cons),
    CHALLENGE("list-prefix-rank-cons","Active-port rank shifts once exactly when the new head satisfies its predicate",2,prefix_rank_cons),
    CHALLENGE("list-filter-count-cons","Natural counting over a full list separates its head and tail",2,filter_count_cons),
    CHALLENGE("list-concat-equality","Equal first-block lengths make concatenation equality compare normalized blocks; X=(a,b), Y=(c,d)",2,concat_equality),
    CHALLENGE("list-cons-equality","Cons equality compares heads and normalized tails; X=(a,b), Y=(c,d)",2,cons_equality),
    CHALLENGE("list-nonempty-decomposition","A nonempty list is its head followed by a shorter tail",1,nonempty_decomposition),
    CHALLENGE("list-nonempty-snoc-decomposition","A nonempty list is its shorter prefix followed by its last entry",1,nonempty_snoc_decomposition),
    CHALLENGE("list-tail-cons","Tail removes cons and normalizes its tail",2,tail_cons),
    CHALLENGE("list-tail-length-bound","Tail never increases the natural length",1,tail_length_bound),
    CHALLENGE("list-tail-length-shorter","Tail strictly decreases nonzero length",1,tail_length_shorter),
    CHALLENGE("list-tail-empty","The empty list has empty tail",0,tail_empty),
    CHALLENGE("list-tail-normalized","Tail ignores list normalization",1,tail_normalized),
    CHALLENGE("list-rotate-by-zero","Zero rotations return the original list argument",1,rotate_by_zero),
    CHALLENGE("list-rotate-by-step","A successor number of rotations applies one more rotation at the end",2,rotate_by_step),
    CHALLENGE("list-rotate-by-head","A successor number of rotations applies one rotation before the remaining rotations",2,rotate_by_head),
    CHALLENGE("list-cons-injective","Cons is injective exactly when its tail is injective and the head is absent from the tail",2,cons_injective),
    CHALLENGE("list-last-or-empty","Last lookup on the empty list gives its default",1,last_or_empty),
    CHALLENGE("list-last-or-cons","The last of a cons is the last of its tail with the head as default",2,last_or_cons),
    CHALLENGE("list-last-or-snoc","The last entry of a snoc is its appended value",2,last_or_snoc),
    CHALLENGE("list-last-or-member","The last value of a nonempty list belongs to its range",2,last_or_member),
    {"list-last-or-map","Mapping transports the last entry and the default value",
      {"challenge.lists.list-last-or-map.v1",NULL,2,2,last_or_map,NULL}},
    {"list-path-cons","A nonempty list path adds the link from the new head to its nonempty tail",
      {"challenge.lists.list-path-cons.v1",NULL,2,2,path_cons,NULL}},
    {"list-simple-path-closed-range","A predicate maintained by links that depart before the end holds throughout a simple path",
      {"challenge.lists.list-simple-path-closed-range.v1",NULL,2,2,simple_path_closed_range,NULL}},
    {"list-path-closed-range","A predicate maintained by the links from the head holds throughout the list range",
      {"challenge.lists.list-path-closed-range.v1",NULL,2,2,path_closed_range,NULL}},
    CHALLENGE("list-path-membership-outside","A path preserving membership stays outside if one listed value is outside",2,path_membership_outside),
    CHALLENGE("list-path-membership-inside","A path preserving membership stays inside if one listed value is inside",2,path_membership_inside),
    {"list-path-value-successor","A path value different from its last has a next index and satisfies the link to it",
      {"challenge.lists.list-path-value-successor.v1",NULL,2,2,path_value_successor,NULL}},
    {"list-simple-path-value-predecessor","A value different from the head of a simple path is reached from a nonfinal preceding value",
      {"challenge.lists.list-simple-path-value-predecessor.v1",NULL,2,2,path_value_predecessor,NULL}},
    {"list-concat-path","Two paths concatenate when a link joins a nonempty first block to a nonempty second block",
      {"challenge.lists.list-concat-path.v1",NULL,2,2,concat_path,NULL}},
    {"list-concat-path-split","A concatenated path gives each block path and the link at their join",
      {"challenge.lists.list-concat-path-split.v1",NULL,2,2,concat_path_split,NULL}},
    CHALLENGE("list-concat-injective","Concatenation of two simple lists with disjoint ranges is simple",1,concat_injective),
    CHALLENGE("list-concat-injective-split","An injective concatenation has injective parts with disjoint ranges",1,concat_injective_split),
    CHALLENGE("list-concat-right-last","A nonempty right block supplies the terminal value of a concatenation",2,concat_right_last),
    CHALLENGE("list-concat-cons-shorter","Replacing a block with at least two entries by one makes the list shorter",2,concat_cons_shorter),
    CHALLENGE("list-concat-block-lengths","A nonempty list block and its nonempty complement both have shorter length than the whole",2,concat_block_lengths),
    CHALLENGE("list-concat-ordered-right","Appending a list preserves ordered occurrences within the appended block",2,concat_ordered_right),
    CHALLENGE("list-ordered-from-head","The first list entry occurs no later than any value in its range",2,ordered_from_head),
    CHALLENGE("list-last-or-fallback","The last value of a nonempty list is independent of the fallback",2,last_or_fallback),
    {"list-cycle-path","A cyclic list is a path whose last entry links to the first when nonempty",
      {"challenge.lists.list-cycle-path.v1",NULL,2,2,cycle_path,NULL}},
    CHALLENGE("list-ordered-empty","The empty list has no ordered occurrences",1,ordered_occurrence_empty),
    CHALLENGE("list-ordered-members","Ordered occurrence puts both values in the list range",2,ordered_occurrence_members),
    CHALLENGE("list-ordered-same","A value occurs no later than itself exactly when it occurs",2,ordered_occurrence_same),
    CHALLENGE("list-ordered-cons","An ordered occurrence either starts at the head or is witnessed within the tail",2,ordered_occurrence_cons),
    CHALLENGE("list-prefix-take","A bounded prefix is a list of the requested length inside its source",2,prefix_take),
    CHALLENGE("list-prefix-transitive","Prefix inclusion is transitive",2,prefix_transitive),
    CHALLENGE("list-prefix-cons","Prepending one fixed entry preserves prefix inclusion",2,prefix_cons),
    CHALLENGE("list-prefix-range","Every prefix entry belongs to its source range",2,prefix_range),
    CHALLENGE("list-prefix-injective","A prefix of an injective list is injective",2,prefix_injective),
    {"list-prefix-path","A prefix retains the adjacency relation of its source",
      {"challenge.lists.list-prefix-path.v1",NULL,2,2,prefix_path,NULL}},
    CHALLENGE("list-prefix-ordered","An ordered occurrence in a prefix remains ordered in the full list",2,prefix_ordered),
    CHALLENGE("list-prefix-cut","Cutting at an entry outside a required prefix retains that prefix and both endpoints",2,prefix_cut),
    {"list-first-matching-split","Split a list at its first entry satisfying a predicate",
      {"challenge.lists.list-first-matching-split.v1",NULL,2,2,first_matching_split,NULL}},
    CHALLENGE("list-ordered-last","Each list member occurs no later than its terminal entry",2,ordered_last),
    CHALLENGE("list-last-at-index","The last entry is at the index immediately below the positive length",2,list_last_at_index),
    CHALLENGE("list-snoc-prefix","Snoc extends the original prefix and places the appended entry last",2,snoc_prefix),
    CHALLENGE("list-snoc-injective","Appending an absent entry preserves list injectivity",2,snoc_injective),
    {"list-path-snoc","Appending a final linked entry extends a finite path",
      {"challenge.lists.list-path-snoc.v1",NULL,2,2,path_snoc,NULL}},
    {"list-path-snoc-split","A path ending in an appended entry gives its prefix and terminal link",
      {"challenge.lists.list-path-snoc-split.v1",NULL,2,2,path_snoc_split,NULL}},
    CHALLENGE("list-snoc-cons","Snoc commutes with prepending a fixed head",2,snoc_cons),
    CHALLENGE("list-empty", "Zero is the empty list", 0, empty),
    CHALLENGE("to-list-valid", "Normalization always gives a list", 1, valid),
    CHALLENGE("to-list-identity", "Normalization fixes lists", 1, identity),
    CHALLENGE("to-list-idempotent", "List normalization is idempotent", 1,
              idempotent),
    CHALLENGE("list-length-natural", "List length is natural", 1,
              length_natural),
    CHALLENGE("list-length-normalized", "Normalization preserves length", 1,
              length_normalized),
    CHALLENGE("list-length-empty", "The empty list has length zero", 0,
              length_empty),
    CHALLENGE("list-singleton-valid", "A singleton list is a list", 1,
              single_valid),
    CHALLENGE("list-singleton-length", "A singleton list has length one", 1,
              single_length),
    CHALLENGE("list-singleton-value", "The singleton value is its input", 1,
              single_value),
    CHALLENGE("list-concat-valid", "Concatenation always returns a list", 2,
              concat_valid),
    CHALLENGE("list-concat-length", "Concatenation adds lengths", 2,
              concat_length),
    CHALLENGE("list-concat-normalized",
              "Concatenation ignores normalization of its inputs", 2,
              concat_normalized),
    CHALLENGE("list-concat-value",
              "Evaluation of concatenation at a valid index; X=(a,b)", 2,
              concat_value),
    CHALLENGE("list-concat-left-value", "Evaluation in the first list; X=(a,b)",
              2, concat_left),
    CHALLENGE("list-concat-right-value",
              "Evaluation in the translated second list; X=(a,b)", 2,
              concat_right),
    CHALLENGE("list-concat-empty-left",
              "Empty is a left identity up to normalization", 1, empty_left),
    CHALLENGE("list-concat-empty-right",
              "Empty is a right identity up to normalization", 1, empty_right),
    CHALLENGE("list-concat-assoc", "Concatenation is associative; X=(a,b)", 2,
              assoc),
    CHALLENGE("list-cons-valid", "Cons returns a list", 2, cons_valid),
    CHALLENGE("list-cons-positive-in-tail","A positive index of a cons reads a value from its tail",2,cons_positive_in_tail),
    CHALLENGE("list-snoc-valid", "Snoc returns a list", 2, snoc_valid),
    CHALLENGE("list-cons-length", "Cons increments length", 2, cons_length),
    CHALLENGE("list-snoc-length", "Snoc increments length", 2, snoc_length),
    CHALLENGE("list-cons-tail-value", "Successor indices of cons access its tail; X=(head,tail)", 2, cons_tail_value),
    CHALLENGE("list-cons-head", "Cons places its input at zero", 2, cons_head),
    CHALLENGE("list-snoc-last", "Snoc places its input after the old list", 2,
              snoc_last),
    CHALLENGE("list-snoc-image", "Snoc adds exactly one value to the image of the normalized list", 2, snoc_image),
    CHALLENGE("list-singleton-image", "The singleton image is its element singleton", 1, singleton_image),
    CHALLENGE("list-length-valid", "Length is the domain of a valid list", 1, length_valid),
    CHALLENGE("list-snoc-old-value", "Snoc preserves old values; Y=(value,index)", 2, snoc_old_value),
    CHALLENGE("list-snoc-normalized", "Snoc ignores normalization of its prefix",2,snoc_normalized),
    CHALLENGE("list-snoc-characterization", "The prescribed domain and values uniquely determine snoc; X=(list,value)", 2, snoc_characterization)};
const DefinitionChallenge *list_challenges(size_t *n) {
  *n = sizeof(challenges) / sizeof(*challenges);
  return challenges;
}
const DefinitionChallenge *list_challenge(const char *name) {
  for (size_t i = 0; i < sizeof(challenges) / sizeof(*challenges); ++i)
    if (!strcmp(name, challenges[i].name))
      return challenges + i;
  return NULL;
}
