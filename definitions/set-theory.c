#include <string.h>
#include "set-theory.h"
#include "auxiliary.h"
#include "functions.h"
#include "pairs.h"

/* These trees only describe terms. definition_expression compiles them in
 * a fixed order, with sharing, and never calls a proof rule or adds an axiom.
 * B is the innermost context item; L drops it. P applies the outer predicate
 * X after discarding d temporary binders from its environment. */
#define R(s) (&(DefinitionExpr){(s),NULL,NULL})
#define A(f,x,y) (&(DefinitionExpr){(f),(x),(y)})
#define U(f,x) (&(DefinitionExpr){(f),(x),NULL})
#define B R(o.bvar)
#define L(x) U(o.lift,x)
#define AND(x,y) A(o.and,x,y)
#define OR(x,y) A(o.or,x,y)
#define NOT(x) U(o.not,x)
#define IMP(x,y) A(o.impl,x,y)
#define EQ(x,y) A(o.eq,x,y)
#define IN(x,y) A(o.in,x,y)
#define SUB(x,y) A(o.subset,x,y)
#define PAIR(x,y) A(o.pair,x,y)
#define ALL(x) U(o.all,x)
#define EX(x) U(o.exists,x)
#define AI(x,y) A(o.all_impl,x,y)
#define EA(x,y) A(o.exists_and,x,y)
#define TRANS(x) U(o.transitive,x)
#define ZERO R(o.empty)
#define TAIL R(o.tail)
#define TAIL2 A(o.comp,TAIL,TAIL)
#define APPLY(f,x,tail) A(o.let,x,A(o.comp,R(f),U(keep,tail)))
#define ROUND(x) U(o.round,x)
#define E(x) definition_expression(s,(x))

typedef struct {
  Symbol and,or,not,impl,eq,in,subset,pair,p0,p1,empty,truth;
  Symbol bvar,lift,tail,comp,let,all,exists,all_impl,exists_and,choice,round;
  Symbol transitive,singleton,union2,bigunion,image;
} Operations;
static Operations operations(DefinitionState *s) {
#define S(key) definition_symbol(s,key)
  return (Operations){S("bool.And"),S("bool.Or"),S("bool.Not"),S("bool.Impl"),
    S("eq.Eq"),S("set.In"),S("set.Subset"),S("bool.Pair"),S("bool.P0"),S("bool.P1"),
    S("bool.False"),S("bool.True"),S("context.Bvar0"),S("context.Lift"),S("context.Tail"),
    S("context.Comp"),S("context.Let"),S("quant.All"),S("quant.Exists"),S("quant.AllImpl"),
    S("quant.ExistsAnd"),S("quant.Choice"),S("ite.RoundBool"),S("set.IsTransitiveSet"),
    S("set.Singleton"),S("set.Union2"),S("set.Bigunion"),S("set.Image")};
#undef S
}
static Symbol build_ordinal(DefinitionState *s) {
  Operations o=operations(s);
  return E(AND(TRANS(R(X)),AI(IN(B,L(R(X))),TRANS(B))));
}
static Symbol build_successor(DefinitionState *s) {
  Operations o=operations(s);
  return E(A(o.union2,R(X),U(o.singleton,R(X))));
}
static Symbol build_cover(DefinitionState *s) {
  Operations o=operations(s);
  return E(U(o.choice,AND(SUB(L(R(X)),B),TRANS(B))));
}
static Symbol build_closure(DefinitionState *s) {
  Operations o=operations(s);
  Symbol cover=require_transitive_cover(s), select=require_select(s);
  /* Select elements common to every transitive cover, inside one cover. */
  return E(A(select,U(cover,R(X)),
    AI(AND(SUB(L(L(R(X))),B),TRANS(B)),IN(L(B),B))));
}
static Symbol build_successor_ordinal(DefinitionState *s) {
  Operations o=operations(s);
  Symbol ordinal=require_ordinal(s), successor=require_successor(s);
  return E(EA(U(ordinal,B),EQ(L(R(X)),U(successor,B))));
}
static Symbol build_natural(DefinitionState *s) {
  Operations o=operations(s);
  Symbol ordinal=require_ordinal(s), successor=require_successor(s), successor_ordinal=require_successor_ordinal(s);
  /* An ordinal with no nonzero limit ordinal at or below it. This defines
   * finite ordinals without presupposing a set omega or an infinity axiom. */
  return E(AND(U(ordinal,R(X)),
    AI(IN(B,U(successor,L(R(X)))),OR(EQ(B,ZERO),U(successor_ordinal,B)))));
}
static Symbol build_to_nat(DefinitionState *s) {
  Operations o=operations(s); Symbol nat=require_natural(s),ite=definition_symbol(s,"ite.Ite");
  return E(A(ite,U(nat,R(X)),PAIR(R(X),ZERO)));
}
static Symbol build_natural_successor(DefinitionState *s) {
  Symbol successor=require_successor(s),to_nat=require_to_nat(s);
  return E(U(successor,U(to_nat,R(X))));
}
static Symbol build_minimum(DefinitionState *s) {
  Operations o=operations(s); Symbol keep=require_ctx_keep(s);
  return E(U(o.choice,AND(ROUND(R(X)),AI(IN(B,L(B)),NOT(ROUND(APPLY(X,B,TAIL2)))))));
}
static Symbol build_progressive(DefinitionState *s) {
  Operations o=operations(s); Symbol keep=require_ctx_keep(s);
  return E(ALL(IMP(AI(IN(B,L(B)),ROUND(APPLY(X,B,TAIL2))),ROUND(R(X)))));
}
static Symbol build_apply(DefinitionState *s) {
  Operations o=operations(s);
  /* graphApply(g,x) is defined even off the domain, but specified only for
   * functional graphs on their domains. No surjectivity of pair is used. */
  return E(U(o.choice,IN(PAIR(L(R(Y)),B),L(R(X)))));
}
static Symbol build_restrict(DefinitionState *s) {
  Operations o=operations(s); Symbol select=require_select(s);
  return E(A(select,R(X),IN(U(o.p0,B),L(R(Y)))));
}
static Symbol build_conjugate(DefinitionState *s) {
  Operations o=operations(s);
  Symbol at=require_graph_apply(s),inverse=require_inverse(s),image=require_function_image(s),graph=require_function_graph(s);
  return E(A(graph,U(image,R(X)),A(at,L(R(X)),A(at,L(R(Y)),A(at,L(U(inverse,R(X))),B)))));
}
static Symbol build_solution_kind(DefinitionState *s,bool descendants) {
  Operations o=operations(s);
  Symbol function=require_function(s), domain=require_function_domain(s);
  Symbol apply=require_graph_apply(s), restriction=require_graph_restrict(s), keep=require_ctx_keep(s);
  /* X=g, Y=F. Both variants use transitive domains; the history is
   * restricted to immediate members or all transitive descendants. */
  Symbol tc=descendants?require_transitive_closure(s):0;
  const DefinitionExpr *predecessors=descendants?U(tc,B):B;
  return E(AND(U(function,R(X)),AND(TRANS(U(domain,R(X))),
    AI(IN(B,L(U(domain,R(X)))),
       EQ(A(apply,L(R(X)),B),APPLY(Y,PAIR(B,A(restriction,L(R(X)),predecessors)),TAIL))))));
}
static Symbol build_solution(DefinitionState *s){return build_solution_kind(s,false);}
static Symbol build_descendant_solution(DefinitionState *s){return build_solution_kind(s,true);}
static Symbol build_recursion(DefinitionState *s) {
  Operations o=operations(s);
  Symbol closure=require_transitive_closure(s), successor=require_successor(s);
  Symbol domain=require_function_domain(s), solution=require_recursion_solution(s);
  Symbol apply=require_graph_apply(s), keep=require_ctx_keep(s);
  /* Under the graph binder, F still expects its own one argument, without
   * inheriting the temporary graph: F ** ctxKeep(ctxTail). */
  const DefinitionExpr *body=A(o.comp,R(Y),U(keep,TAIL));
  const DefinitionExpr *graph=U(o.choice,AND(
    EQ(U(domain,B),L(U(closure,U(successor,R(X))))),A(solution,B,body)));
  return E(A(apply,graph,R(X)));
}
static Symbol build_nat_recursion(DefinitionState *s) {
  Operations o=operations(s);
  Symbol recursion=require_membership_recursion(s), apply=require_graph_apply(s), keep=require_ctx_keep(s);
  Symbol ite=definition_symbol(s,"ite.Ite");
  /* X=(initial,n), Y=step body receiving (predecessor,previous value).
   * The membership-recursion body receives (current,previous-value graph). */
  const DefinitionExpr *n=U(o.p0,B), *g=U(o.p1,B), *pred=U(o.bigunion,n);
  const DefinitionExpr *step=APPLY(Y,PAIR(pred,A(apply,g,pred)),TAIL);
  const DefinitionExpr *body=A(ite,EQ(n,ZERO),PAIR(L(U(o.p0,R(X))),step));
  return E(A(recursion,U(o.p1,R(X)),body));
}
#define GETTER(function,key,name,arity,bind,build) \
  Symbol function(DefinitionState *s) { \
    static const DefinitionRecipe r={key,name,arity,bind,build,NULL}; \
    return definition_require(s,&r); \
  }
GETTER(require_ordinal,"definition.ordinal.v1","ordinal",1,0,build_ordinal)
GETTER(require_successor,"definition.successor.v1","succ",1,0,build_successor)
GETTER(require_transitive_cover,"definition.transitiveCover.v1","transitiveCover",1,0,build_cover)
GETTER(require_transitive_closure,"definition.transitiveClosure.v1","tc",1,0,build_closure)
GETTER(require_successor_ordinal,"definition.successorOrdinal.v1","successorOrdinal",1,0,build_successor_ordinal)
GETTER(require_natural,"definition.natural.v1","natural",1,0,build_natural)
/* Retain the original identifier so existing theory dumps remain usable. */
GETTER(require_to_nat,"definition.arithmetic.toNat.v1","toNat",1,0,build_to_nat)
GETTER(require_natural_successor,"definition.naturalSuccessor.v1","natSucc",1,0,build_natural_successor)
GETTER(require_membership_minimum,"definition.membershipMinimum.v1","membershipMinimum",1,1,build_minimum)
GETTER(require_membership_progressive,"definition.membershipProgressive.v1","membershipProgressive",1,1,build_progressive)
GETTER(require_graph_apply,"definition.graphApply.v1","graphApply",2,0,build_apply)
GETTER(require_graph_conjugate,"definition.graphConjugate.v1","graphConjugate",2,0,build_conjugate)
/* Injectivity of the evaluator on a specified set; graph typing is separate. */
static Symbol build_graph_injective_on(DefinitionState *s) {
  Operations o=operations(s);Symbol apply=require_graph_apply(s);
  const DefinitionExpr *a=U(o.p0,B),*b=U(o.p1,B),*f=L(R(X));
  return E(AI(AND(IN(a,L(R(Y))),IN(b,L(R(Y)))),IMP(EQ(A(apply,f,a),A(apply,f,b)),EQ(a,b))));
}
GETTER(require_graph_injective_on,"definition.graphInjectiveOn.v1","graphInjectiveOn",2,0,build_graph_injective_on)
GETTER(require_graph_restrict,"definition.graphRestrict.v1","graphRestrict",2,0,build_restrict)
GETTER(require_descendant_recursion_solution,"definition.descendantRecursionSolution.v1","descendantRecursionSolution",2,2,build_descendant_solution)
GETTER(require_recursion_solution,"definition.recursionSolution.v1","recursionSolution",2,2,build_solution)
GETTER(require_membership_recursion,"definition.membershipRecursion.v1","membershipRecursion",2,2,build_recursion)
GETTER(require_natural_recursion,"definition.naturalRecursion.v1","naturalRecursion",2,2,build_nat_recursion)

/* Each challenge is one separately checkable proposition. Unary predicate
 * arguments carry binder metadata so their intended arity is visible. */
static Symbol ordinal_subset_order(DefinitionState *s) {
  Operations o=operations(s);Symbol ordinal=require_ordinal(s);
  return E(IMP(AND(U(ordinal,R(X)),U(ordinal,R(Y))),EQ(SUB(R(X),R(Y)),OR(IN(R(X),R(Y)),EQ(R(X),R(Y))))));
}
static Symbol ordinal_successor_subset(DefinitionState*s){
  Operations o=operations(s);Symbol ord=require_ordinal(s),succ=require_successor(s);
  return E(IMP(AND(U(ord,R(X)),U(ord,R(Y))),
    EQ(SUB(R(X),R(Y)),SUB(U(succ,R(X)),U(succ,R(Y))))));
}
static Symbol transitive_successor_subset(DefinitionState *s) {
  Operations o=operations(s);Symbol succ=require_successor(s);
  return E(IMP(TRANS(R(Y)),EQ(SUB(U(succ,R(X)),R(Y)),IN(R(X),R(Y)))));
}
static Symbol ordinal_union(DefinitionState *s) {
  Operations o=operations(s);Symbol ordinal=require_ordinal(s);
  return E(IMP(AI(IN(B,L(R(X))),U(ordinal,B)),U(ordinal,U(o.bigunion,R(X)))));
}
static Symbol ordinal_empty(DefinitionState *s) {
  Operations o=operations(s); Symbol ordinal=require_ordinal(s);
  return E(U(ordinal,ZERO));
}
static Symbol ordinal_member(DefinitionState *s) {
  Operations o=operations(s); Symbol ordinal=require_ordinal(s);
  return E(IMP(AND(U(ordinal,R(X)),IN(R(Y),R(X))),U(ordinal,R(Y))));
}
static Symbol ordinal_successor(DefinitionState *s) {
  Operations o=operations(s); Symbol ordinal=require_ordinal(s), succ=require_successor(s);
  return E(IMP(U(ordinal,R(X)),U(ordinal,U(succ,R(X)))));
}
static Symbol ordinal_compare(DefinitionState *s) {
  Operations o=operations(s); Symbol ordinal=require_ordinal(s);
  return E(IMP(AND(U(ordinal,R(X)),U(ordinal,R(Y))),
    OR(IN(R(X),R(Y)),OR(EQ(R(X),R(Y)),IN(R(Y),R(X))))));
}
static Symbol ordinal_zero_order(DefinitionState *s) {
  Operations o=operations(s); Symbol ordinal=require_ordinal(s);
  return E(IMP(U(ordinal,R(X)),EQ(IN(ZERO,R(X)),NOT(EQ(R(X),ZERO)))));
}
static Symbol ordinal_zero_partition(DefinitionState *s) {
  Operations o=operations(s);Symbol ordinal=require_ordinal(s),select=require_select(s);
  Symbol join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
  return E(IMP(AND(U(ordinal,R(X)),NOT(EQ(R(X),ZERO))),
    EQ(A(join,A(select,R(X),IN(ZERO,B)),U(single,ZERO)),R(X))));
}
static Symbol ordinal_positive_tail(DefinitionState *s) {
  Operations o=operations(s);Symbol ordinal=require_ordinal(s),select=require_select(s);
  return E(IMP(U(ordinal,R(X)),EQ(A(select,R(X),IN(ZERO,B)),
    A(select,R(X),NOT(IN(B,R(o.truth)))))));
}
static Symbol ordinal_difference_separation(DefinitionState *s) {
  Operations o=operations(s);Symbol ordinal=require_ordinal(s),select=require_select(s);
  const DefinitionExpr *i=U(o.p0,B),*j=U(o.p1,B),*rest=A(select,R(Y),NOT(IN(B,L(R(X)))));
  return E(IMP(AND(U(ordinal,R(X)),U(ordinal,R(Y))),
    AI(AND(IN(i,L(R(X))),IN(j,L(rest))),IN(i,j))));
}
static Symbol graph_disjoint_union(DefinitionState *s) {
  Operations o=operations(s);Symbol fn=require_function(s),dom=require_function_domain(s),d=definition_symbol(s,"set.Disjoint");
  return E(IMP(AND(AND(U(fn,R(X)),U(fn,R(Y))),A(d,U(dom,R(X)),U(dom,R(Y)))),U(fn,A(o.union2,R(X),R(Y)))));
}
static Symbol graph_union_projections(DefinitionState *s) {
  Operations o=operations(s);Symbol dom=require_function_domain(s),im=require_function_image(s);
  return E(AND(EQ(U(dom,A(o.union2,R(X),R(Y))),A(o.union2,U(dom,R(X)),U(dom,R(Y)))),
    EQ(U(im,A(o.union2,R(X),R(Y))),A(o.union2,U(im,R(X)),U(im,R(Y))))));
}
static Symbol graph_conjugate_round_trip(DefinitionState *s) {
  Operations o=operations(s);Symbol inj=require_injective_function(s),fn=require_function(s),dom=require_function_domain(s),
    im=require_function_image(s),inv=require_inverse(s),conj=require_graph_conjugate(s);
  return E(IMP(AND(U(inj,R(X)),AND(U(fn,R(Y)),AND(EQ(U(dom,R(Y)),U(dom,R(X))),SUB(U(im,R(Y)),U(dom,R(X)))))),
    EQ(A(conj,U(inv,R(X)),A(conj,R(X),R(Y))),R(Y))));
}
static Symbol graph_conjugate_image_round_trip(DefinitionState *s) {
  Operations o=operations(s);Symbol inj=require_injective_function(s),fn=require_function(s),dom=require_function_domain(s),
    im=require_function_image(s),inv=require_inverse(s),conj=require_graph_conjugate(s);
  return E(IMP(AND(U(inj,R(X)),AND(U(fn,R(Y)),AND(EQ(U(dom,R(Y)),U(im,R(X))),SUB(U(im,R(Y)),U(im,R(X)))))),
    EQ(A(conj,R(X),A(conj,U(inv,R(X)),R(Y))),R(Y))));
}
static Symbol graph_restriction_union(DefinitionState *s) {
  Operations o=operations(s);Symbol r=require_graph_restrict(s);
  const DefinitionExpr *g=U(o.p0,R(X)),*a=U(o.p1,R(X));
  return E(EQ(A(r,g,A(o.union2,a,R(Y))),A(o.union2,A(r,g,a),A(r,g,R(Y)))));
}
static Symbol graph_restriction_full(DefinitionState *s) {
  Operations o=operations(s);Symbol r=require_graph_restrict(s),d=require_function_domain(s);
  return E(EQ(A(r,R(X),U(d,R(X))),R(X)));
}
static Symbol graph_restriction_singleton(DefinitionState *s) {
  Operations o=operations(s);Symbol r=require_graph_restrict(s),d=require_function_domain(s),f=require_function(s),a=require_graph_apply(s);
  return E(IMP(AND(U(f,R(X)),IN(R(Y),U(d,R(X)))),EQ(A(r,R(X),U(o.singleton,R(Y))),U(o.singleton,PAIR(R(Y),A(a,R(X),R(Y)))))));
}
static Symbol ordinal_successor_comparison(DefinitionState *s) {
  Operations o=operations(s); Symbol ordinal=require_ordinal(s),succ=require_successor(s);
  return E(IMP(AND(U(ordinal,R(X)),U(ordinal,R(Y))),
    EQ(IN(U(succ,R(X)),U(succ,R(Y))),IN(R(X),R(Y)))));
}
static Symbol membership_asymmetric(DefinitionState *s) {
  Operations o=operations(s);
  return E(NOT(AND(IN(R(X),R(Y)),IN(R(Y),R(X)))));
}
static Symbol membership_irreflexive(DefinitionState *s) {
  Operations o=operations(s);
  return E(NOT(IN(R(X),R(X))));
}
static Symbol successor_membership(DefinitionState *s) {
  Operations o=operations(s); Symbol succ=require_successor(s);
  return E(EQ(IN(R(Y),U(succ,R(X))),OR(IN(R(Y),R(X)),EQ(R(Y),R(X)))));
}
static Symbol successor_injective(DefinitionState *s) {
  Operations o=operations(s); Symbol succ=require_successor(s);
  return E(IMP(EQ(U(succ,R(X)),U(succ,R(Y))),EQ(R(X),R(Y))));
}
static Symbol tc_contains(DefinitionState *s) {
  Operations o=operations(s); Symbol tc=require_transitive_closure(s);
  return E(SUB(R(X),U(tc,R(X))));
}
static Symbol tc_transitive(DefinitionState *s) {
  Operations o=operations(s); Symbol tc=require_transitive_closure(s);
  return E(TRANS(U(tc,R(X))));
}
static Symbol tc_least(DefinitionState *s) {
  Operations o=operations(s); Symbol tc=require_transitive_closure(s);
  return E(IMP(AND(SUB(R(X),R(Y)),TRANS(R(Y))),SUB(U(tc,R(X)),R(Y))));
}
static Symbol tc_idempotent(DefinitionState *s) {
  Operations o=operations(s); Symbol tc=require_transitive_closure(s);
  return E(EQ(U(tc,U(tc,R(X))),U(tc,R(X))));
}
static Symbol tc_monotone(DefinitionState *s) {
  Operations o=operations(s); Symbol tc=require_transitive_closure(s);
  return E(IMP(SUB(R(X),R(Y)),SUB(U(tc,R(X)),U(tc,R(Y)))));
}
/* Descendant closure is assembled from the rooted closures of members. */
static Symbol tc_members(DefinitionState *s) {
  Operations o=operations(s);Symbol tc=require_transitive_closure(s),succ=require_successor(s),iu=definition_symbol(s,"set.Iunion");
  return E(EQ(U(tc,R(X)),A(iu,R(X),U(tc,U(succ,B)))));
}
static Symbol tc_successor(DefinitionState *s) {
  Operations o=operations(s);Symbol tc=require_transitive_closure(s),succ=require_successor(s);
  return E(EQ(U(tc,U(succ,R(X))),A(o.union2,U(tc,R(X)),U(o.singleton,R(X)))));
}
static Symbol membership_minimum(DefinitionState *s) {
  Operations o=operations(s); Symbol minimum=require_membership_minimum(s);
  const DefinitionExpr *chosen=U(minimum,R(X));
  return E(IMP(EX(R(X)),AND(ROUND(A(o.let,chosen,R(X))),AI(IN(B,L(chosen)),NOT(ROUND(R(X)))))));
}
static Symbol membership_minimum_context(DefinitionState *s) {
  Operations o=operations(s); Symbol minimum=require_membership_minimum(s);
  return E(EQ(A(o.comp,U(minimum,R(X)),R(Y)),
    U(minimum,A(o.comp,R(X),PAIR(B,L(R(Y)))))));
}
/* Minimize a value among witnesses of a predicate without constructing a set
 * of all witnesses. Both arguments are one-variable context bodies. */
static Symbol minimum_value(DefinitionState *s) {
  Operations o=operations(s);Symbol keep=require_ctx_keep(s);
  const DefinitionExpr *p=A(o.comp,R(X),U(keep,TAIL)),*value=A(o.comp,R(Y),U(keep,TAIL));
  return E(IMP(EX(R(X)),EA(ROUND(R(X)),AI(ROUND(p),NOT(IN(value,L(R(Y))))))));
}
static Symbol tc_singleton(DefinitionState *s) {
  Operations o=operations(s);Symbol tc=require_transitive_closure(s),succ=require_successor(s);
  return E(EQ(U(tc,U(o.singleton,R(X))),U(tc,U(succ,R(X)))));
}
static Symbol tc_induction(DefinitionState *s) {
  Operations o=operations(s);Symbol keep=require_ctx_keep(s),tc=require_transitive_closure(s);
  Symbol progressive=E(ALL(IMP(AI(IN(B,L(U(tc,B))),ROUND(APPLY(X,B,TAIL2))),ROUND(R(X)))));
  return E(IMP(R(progressive),ALL(R(X))));
}
static Symbol membership_induction(DefinitionState *s) {
  Operations o=operations(s); Symbol progressive=require_membership_progressive(s);
  return E(IMP(U(progressive,R(X)),ALL(R(X))));
}
static Symbol nat_zero(DefinitionState *s) {
  Operations o=operations(s); Symbol nat=require_natural(s);
  return E(U(nat,ZERO));
}
static Symbol nat_successor(DefinitionState *s) {
  Operations o=operations(s); Symbol nat=require_natural(s), succ=require_successor(s);
  return E(IMP(U(nat,R(X)),U(nat,U(succ,R(X)))));
}
static Symbol nat_member(DefinitionState *s) {
  Operations o=operations(s); Symbol nat=require_natural(s);
  return E(IMP(AND(U(nat,R(X)),IN(R(Y),R(X))),U(nat,R(Y))));
}
static Symbol nat_cases(DefinitionState *s) {
  Operations o=operations(s); Symbol nat=require_natural(s), succ=require_successor(s);
  return E(IMP(U(nat,R(X)),OR(EQ(R(X),ZERO),EA(U(nat,B),EQ(L(R(X)),U(succ,B))))));
}
static Symbol nat_induction(DefinitionState *s) {
  Operations o=operations(s); Symbol nat=require_natural(s), keep=require_ctx_keep(s);
  return E(IMP(AI(U(nat,B),IMP(AI(IN(B,L(B)),ROUND(APPLY(X,B,TAIL2))),ROUND(R(X)))),
    AI(U(nat,B),R(X))));
}
static Symbol nat_weak_induction(DefinitionState *s) {
  Operations o=operations(s); Symbol nat=require_natural(s), succ=require_successor(s), keep=require_ctx_keep(s);
  return E(IMP(AND(ROUND(A(o.let,ZERO,R(X))),
    AI(U(nat,B),IMP(ROUND(R(X)),ROUND(APPLY(X,U(succ,B),TAIL))))),AI(U(nat,B),R(X))));
}
static Symbol membership_recursion(DefinitionState *s) {
  Operations o=operations(s); Symbol rec=require_membership_recursion(s), keep=require_ctx_keep(s);
  const DefinitionExpr *body=A(o.comp,R(Y),U(keep,TAIL));
  const DefinitionExpr *graph=A(o.image,R(X),PAIR(B,A(rec,B,body)));
  return E(EQ(A(rec,R(X),R(Y)),A(o.let,PAIR(R(X),graph),R(Y))));
}
static Symbol graph_application(DefinitionState *s) {
  Operations o=operations(s);
  Symbol function=require_function(s), apply=require_graph_apply(s);
  const DefinitionExpr *x=U(o.p0,R(Y)), *y=U(o.p1,R(Y));
  return E(IMP(AND(U(function,R(X)),IN(PAIR(x,y),R(X))),EQ(A(apply,R(X),x),y)));
}
static Symbol graph_restriction(DefinitionState *s) {
  Operations o=operations(s);
  Symbol function=require_function(s), restriction=require_graph_restrict(s), domain=require_function_domain(s);
  const DefinitionExpr *g=U(o.p0,R(X)), *a=U(o.p1,R(X)), *r=A(restriction,g,a);
  return E(IMP(U(function,g),AND(U(function,r),
    EQ(IN(R(Y),U(domain,r)),AND(IN(R(Y),U(domain,g)),IN(R(Y),a))))));
}
static Symbol graph_insertion(DefinitionState *s) {
  Operations o=operations(s); Symbol fn=require_function(s),domain=require_function_domain(s),apply=require_graph_apply(s);
  const DefinitionExpr *g=R(X),*x=U(o.p0,R(Y)),*y=U(o.p1,R(Y));
  const DefinitionExpr *h=A(o.union2,g,U(o.singleton,PAIR(x,y)));
  return E(IMP(AND(U(fn,g),IMP(IN(x,U(domain,g)),EQ(A(apply,g,x),y))),U(fn,h)));
}
static Symbol recursion_agreement_kind(DefinitionState *s,bool descendants) {
  Operations o=operations(s);
  Symbol solution=descendants?require_descendant_recursion_solution(s):require_recursion_solution(s), domain=require_function_domain(s), apply=require_graph_apply(s);
  const DefinitionExpr *g=U(o.p0,R(X)),*h=U(o.p1,R(X));
  return E(IMP(AND(A(solution,g,R(Y)),A(solution,h,R(Y))),
    AI(AND(IN(B,L(U(domain,g))),IN(B,L(U(domain,h)))),EQ(A(apply,L(g),B),A(apply,L(h),B)))));
}
static Symbol recursion_agreement(DefinitionState *s){return recursion_agreement_kind(s,false);}
static Symbol tc_recursion_agreement(DefinitionState *s){return recursion_agreement_kind(s,true);}
static Symbol recursion_union_kind(DefinitionState *s,bool descendants) {
  Operations o=operations(s); Symbol solution=descendants?require_descendant_recursion_solution(s):require_recursion_solution(s),keep=require_ctx_keep(s);
  return E(IMP(AI(IN(B,L(R(X))),A(solution,B,A(o.comp,R(Y),U(keep,TAIL)))),
    A(solution,U(o.bigunion,R(X)),R(Y))));
}
static Symbol recursion_union(DefinitionState *s){return recursion_union_kind(s,false);}
static Symbol tc_recursion_union(DefinitionState *s){return recursion_union_kind(s,true);}
static Symbol recursion_extension_kind(DefinitionState *s,bool descendants) {
  Operations o=operations(s); Symbol solution=descendants?require_descendant_recursion_solution(s):require_recursion_solution(s),domain=require_function_domain(s),restriction=require_graph_restrict(s);
  const DefinitionExpr *g=U(o.p0,R(X)),*x=U(o.p1,R(X));
  Symbol tc=descendants?require_transitive_closure(s):0;
  const DefinitionExpr *predecessors=descendants?U(tc,x):x;
  const DefinitionExpr *value=A(o.let,PAIR(x,A(restriction,g,predecessors)),R(Y));
  const DefinitionExpr *h=A(o.union2,g,U(o.singleton,PAIR(x,value)));
  return E(IMP(AND(A(solution,g,R(Y)),SUB(predecessors,U(domain,g))),A(solution,h,R(Y))));
}
static Symbol recursion_extension(DefinitionState *s){return recursion_extension_kind(s,false);}
static Symbol tc_recursion_extension(DefinitionState *s){return recursion_extension_kind(s,true);}
static Symbol recursion_existence_kind(DefinitionState *s,bool descendants) {
  Operations o=operations(s); Symbol solution=descendants?require_descendant_recursion_solution(s):require_recursion_solution(s),domain=require_function_domain(s),keep=require_ctx_keep(s);
  return E(EX(AND(A(solution,B,A(o.comp,R(Y),U(keep,TAIL))),IN(L(R(X)),U(domain,B)))));
}
static Symbol recursion_existence(DefinitionState *s){return recursion_existence_kind(s,false);}
static Symbol tc_recursion_existence(DefinitionState *s){return recursion_existence_kind(s,true);}
static Symbol tc_recursion_domain(DefinitionState *s) {
  Operations o=operations(s);Symbol solution=require_descendant_recursion_solution(s),domain=require_function_domain(s),
    keep=require_ctx_keep(s),tc=require_transitive_closure(s),succ=require_successor(s);
  return E(EX(AND(EQ(U(domain,B),L(U(tc,U(succ,R(X))))),A(solution,B,A(o.comp,R(Y),U(keep,TAIL))))));
}
static Symbol natural_recursion_zero(DefinitionState *s) {
  Operations o=operations(s); Symbol rec=require_natural_recursion(s);
  return E(EQ(A(rec,PAIR(R(X),ZERO),R(Y)),R(X)));
}
static Symbol natural_recursion_successor(DefinitionState *s) {
  Operations o=operations(s); Symbol rec=require_natural_recursion(s), nat=require_natural(s), succ=require_successor(s);
  const DefinitionExpr *n=U(o.p1,R(X)), *initial=U(o.p0,R(X));
  return E(IMP(U(nat,n),EQ(A(rec,PAIR(initial,U(succ,n)),R(Y)),
    A(o.let,PAIR(n,A(rec,R(X),R(Y))),R(Y)))));
}
static Symbol nat_successor_union(DefinitionState *s) {
  Operations o=operations(s); Symbol nat=require_natural(s),successor=require_successor(s);
  return E(IMP(U(nat,R(X)),EQ(U(o.bigunion,U(successor,R(X))),R(X))));
}
static Symbol nat_predecessor(DefinitionState *s) {
  Operations o=operations(s); Symbol nat=require_natural(s),successor=require_successor(s);
  const DefinitionExpr *p=U(o.bigunion,R(X));
  return E(IMP(AND(U(nat,R(X)),NOT(EQ(R(X),ZERO))),AND(U(nat,p),EQ(U(successor,p),R(X)))));
}
static Symbol successor_nonzero(DefinitionState *s) {
  Operations o=operations(s); Symbol successor=require_successor(s);
  return E(NOT(EQ(U(successor,R(X)),ZERO)));
}
static Symbol transitive_successor_union(DefinitionState *s) {
  Operations o=operations(s); Symbol successor=require_successor(s);
  return E(IMP(TRANS(R(X)),EQ(U(o.bigunion,U(successor,R(X))),R(X))));
}
static Symbol singleton_union(DefinitionState *s) {
  Operations o=operations(s);
  return E(EQ(U(o.bigunion,U(o.singleton,R(X))),R(X)));
}
static Symbol singleton_transitive(DefinitionState *s) {
  Operations o=operations(s);
  return E(IMP(TRANS(U(o.singleton,R(X))),EQ(R(X),ZERO)));
}
/* Both coordinates are strict transitive descendants of the set encoding. */
static Symbol kuratowski_descendants(DefinitionState *s) {
  Operations o=operations(s);Symbol k=require_kuratowski_pair(s),tc=require_transitive_closure(s);
  const DefinitionExpr *desc=U(tc,A(k,R(X),R(Y)));
  return E(AND(IN(R(X),desc),IN(R(Y),desc)));
}
#define CHALLENGE(name,desc,arity,bind,build) \
  {name,desc,{"challenge.set-theory." name ".v1",NULL,arity,bind,build,NULL}}
static const SetTheoryChallenge challenges[]={
  CHALLENGE("kuratowski-descendants","Both encoded coordinates are transitive descendants",2,0,kuratowski_descendants),
  CHALLENGE("nat-successor-union","Union recovers the predecessor of a natural successor",1,0,nat_successor_union),
  CHALLENGE("nat-predecessor","A positive natural is the successor of its natural predecessor",1,0,nat_predecessor),
  CHALLENGE("successor-nonzero","No successor is empty",1,0,successor_nonzero),
  CHALLENGE("transitive-successor-union","Union of the successor of a transitive set",1,0,transitive_successor_union),
  CHALLENGE("singleton-union","Union of a singleton recovers its element",1,0,singleton_union),
  CHALLENGE("singleton-transitive","A transitive singleton contains only the empty set",1,0,singleton_transitive),
  CHALLENGE("graph-insertion","Inserting a compatible edge preserves functionality",2,0,graph_insertion),
  CHALLENGE("graph-application","Application returns the value of a graph edge",2,0,graph_application),
  CHALLENGE("graph-restriction","Restriction preserves functionality and restricts the domain",2,0,graph_restriction),
  CHALLENGE("graph-disjoint-union","Functions on disjoint domains combine into a function",2,0,graph_disjoint_union),
  CHALLENGE("graph-union-projections","Domain and image preserve graph unions",2,0,graph_union_projections),
  CHALLENGE("graph-conjugate-round-trip","Conjugation by a partial bijection and its inverse recovers an endomap",2,0,graph_conjugate_round_trip),
  CHALLENGE("graph-conjugate-image-round-trip","Conjugation to a bijection's source and back recovers a target endomap",2,0,graph_conjugate_image_round_trip),
  CHALLENGE("graph-restriction-union","Restriction distributes over a union of carriers",2,0,graph_restriction_union),
  CHALLENGE("graph-restriction-full","Restriction to the graph's whole domain recovers the graph",1,0,graph_restriction_full),
  CHALLENGE("graph-restriction-singleton","Restriction to one domain point is its single graph edge",2,0,graph_restriction_singleton),
  CHALLENGE("ordinal-subset-order","Ordinal inclusion is membership or equality",2,0,ordinal_subset_order),
  CHALLENGE("ordinal-successor-subset","Successor preserves ordinal inclusion",2,0,ordinal_successor_subset),
  CHALLENGE("transitive-successor-subset","Successor inclusion in a transitive set is membership",2,0,transitive_successor_subset),
  CHALLENGE("ordinal-union","The union of a set of ordinals is an ordinal",1,0,ordinal_union),
  CHALLENGE("ordinal-empty","The empty set is an ordinal",0,0,ordinal_empty),
  CHALLENGE("ordinal-member","Members of ordinals are ordinals",2,0,ordinal_member),
  CHALLENGE("ordinal-successor","Successors of ordinals are ordinals",1,0,ordinal_successor),
  CHALLENGE("ordinal-zero-partition","A nonzero ordinal is its positive members together with zero",1,0,ordinal_zero_partition),
  CHALLENGE("ordinal-zero-order","A nonzero ordinal contains zero",1,0,ordinal_zero_order),
  CHALLENGE("ordinal-positive-tail","The positive members of an ordinal are its difference with one",1,0,ordinal_positive_tail),
  CHALLENGE("ordinal-difference-separation","An ordinal lies strictly before the complement inside another ordinal",2,0,ordinal_difference_separation),
  CHALLENGE("ordinal-successor-comparison","Successor preserves ordinal membership order",2,0,ordinal_successor_comparison),
  CHALLENGE("ordinal-comparison","Any two ordinals are comparable by membership or equality",2,0,ordinal_compare),
  CHALLENGE("membership-asymmetric","Membership has no two-cycles",2,0,membership_asymmetric),
  CHALLENGE("membership-irreflexive","No set belongs to itself",1,0,membership_irreflexive),
  CHALLENGE("successor-membership","Membership in a successor",2,0,successor_membership),
  CHALLENGE("successor-injective","Successor is injective",2,0,successor_injective),
  CHALLENGE("tc-induction","Induction using all transitive descendants",1,1,tc_induction),
  CHALLENGE("tc-singleton","Singleton closure equals the rooted successor closure",1,0,tc_singleton),
  CHALLENGE("tc-members","Transitive closure is the union of rooted member closures",1,0,tc_members),
  CHALLENGE("tc-successor","Rooted transitive closure adds the root to its descendants",1,0,tc_successor),
  CHALLENGE("tc-contains","Transitive closure contains the original set",1,0,tc_contains),
  CHALLENGE("tc-transitive","Transitive closure is transitive",1,0,tc_transitive),
  CHALLENGE("tc-least","Transitive closure is the least transitive cover",2,0,tc_least),
  CHALLENGE("tc-idempotent","Transitive closure is idempotent",1,0,tc_idempotent),
  CHALLENGE("tc-monotone","Transitive closure preserves inclusion",2,0,tc_monotone),
  CHALLENGE("membership-minimum","A satisfiable predicate has a membership-minimal witness",1,1,membership_minimum),
  CHALLENGE("membership-minimum-context","Membership minimum transports through a context",2,1,membership_minimum_context),
  CHALLENGE("minimum-value","A satisfiable predicate has a witness whose value is membership-minimal among all witness values",2,3,minimum_value),
  CHALLENGE("membership-induction","Membership induction for an arbitrary predicate",1,1,membership_induction),
  CHALLENGE("nat-zero","Zero is a natural number",0,0,nat_zero),
  CHALLENGE("nat-successor","Successors of natural numbers are natural",1,0,nat_successor),
  CHALLENGE("nat-member","Members of natural numbers are natural",2,0,nat_member),
  CHALLENGE("nat-cases","A natural number is zero or the successor of a natural",1,0,nat_cases),
  CHALLENGE("nat-induction","Strong induction on natural numbers",1,1,nat_induction),
  CHALLENGE("nat-weak-induction","Induction from zero and the successor step",1,1,nat_weak_induction),
  CHALLENGE("tc-recursion-domain","A descendant-recursive solution exists on the exact rooted closure",2,2,tc_recursion_domain),
  CHALLENGE("tc-recursion-agreement","Descendant-recursive graphs agree on their common domain",2,2,tc_recursion_agreement),
  CHALLENGE("tc-recursion-union","Union of descendant-recursive local solutions is a solution",2,2,tc_recursion_union),
  CHALLENGE("tc-recursion-extension","Extend a solution when all transitive descendants are present",2,2,tc_recursion_extension),
  CHALLENGE("tc-recursion-existence","Every set lies in a descendant-recursive local solution",2,2,tc_recursion_existence),
  CHALLENGE("recursion-agreement","Local recursive graphs agree on their common domain",2,2,recursion_agreement),
  CHALLENGE("recursion-union","A set-sized union of local recursive solutions is a solution",2,2,recursion_union),
  CHALLENGE("recursion-extension","Extend a local solution at an element whose predecessors are present",2,2,recursion_extension),
  CHALLENGE("recursion-existence","Every set belongs to the domain of a local recursive solution",2,2,recursion_existence),
  CHALLENGE("membership-recursion","The membership-recursion formula",2,2,membership_recursion),
  CHALLENGE("nat-recursion-zero","The initial-value formula for natural recursion",2,2,natural_recursion_zero),
  CHALLENGE("nat-recursion-successor","The successor formula for natural recursion",2,2,natural_recursion_successor),
};
const SetTheoryChallenge *set_theory_challenges(size_t *count) {
  *count=sizeof(challenges)/sizeof(*challenges); return challenges;
}
const SetTheoryChallenge *set_theory_challenge(const char *name) {
  size_t count; const SetTheoryChallenge *list=set_theory_challenges(&count);
  for (size_t i=0;i<count;++i) if (!strcmp(name,list[i].name)) return list+i;
  return NULL;
}
Symbol require_set_theory_challenge(DefinitionState *s, const SetTheoryChallenge *c) {
  definitions_require(c!=NULL,"unknown set-theory challenge");
  return definition_require(s,&c->recipe);
}
