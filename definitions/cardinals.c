#include <string.h>
#include "cardinals.h"
#include "auxiliary.h"
#include "functions.h"
#include "set-theory.h"
#include "arithmetic.h"

/* Declarative trees are compiled with definition sharing, without proof
 * rules. R is an outer term, B the current binder, L drops one binder. */
#define R(s) (&(DefinitionExpr){(s),NULL,NULL})
#define A(f,x,y) (&(DefinitionExpr){(f),(x),(y)})
#define U(f,x) (&(DefinitionExpr){(f),(x),NULL})
#define B R(o.bvar)
#define L(x) U(o.lift,x)
#define AND(x,y) A(o.and,x,y)
#define NOT(x) U(o.not,x)
#define IMP(x,y) A(o.impl,x,y)
#define EQ(x,y) A(o.eq,x,y)
#define IN(x,y) A(o.in,x,y)
#define PAIR(x,y) A(o.pair,x,y)
#define AI(x,y) A(o.all_impl,x,y)
#define EA(x,y) A(o.exists_and,x,y)
#define E(x) definition_expression(s,(x))
typedef struct {
  Symbol and,not,impl,eq,in,pair,p0,p1,empty,bvar,lift;
  Symbol all_impl,exists_and,choice,ite,image,subset;
} Operations;
static Operations operations(DefinitionState *s) {
#define S(k) definition_symbol(s,k)
  return (Operations){S("bool.And"),S("bool.Not"),S("bool.Impl"),S("eq.Eq"),
    S("set.In"),S("bool.Pair"),S("bool.P0"),S("bool.P1"),S("bool.False"),
    S("context.Bvar0"),S("context.Lift"),S("quant.AllImpl"),S("quant.ExistsAnd"),
    S("quant.Choice"),S("ite.Ite"),S("set.Image"),S("set.Subset")};
#undef S
}
static Symbol build_equipotent(DefinitionState *s) {
  Operations o=operations(s);
  Symbol injective=require_injective_function(s);
  Symbol domain=require_function_domain(s),image=require_function_image(s);
  return E(EA(U(injective,B),AND(EQ(U(domain,B),L(R(X))),EQ(U(image,B),L(R(Y))))));
}
static Symbol build_remainder(DefinitionState *s) {
  Operations o=operations(s);
  Symbol select=require_select(s),image=require_function_image(s);
  return E(A(select,R(X),NOT(IN(B,L(U(image,R(Y)))))));
}
static Symbol build_step(DefinitionState *s) {
  Operations o=operations(s); Symbol remainder=require_choice_remainder(s);
  const DefinitionExpr *unused=A(remainder,R(X),R(Y));
  const DefinitionExpr *chosen=U(o.choice,IN(B,L(unused)));
  return E(A(o.ite,EQ(unused,R(o.empty)),PAIR(R(X),chosen)));
}
static Symbol build_enumeration(DefinitionState *s) {
  Operations o=operations(s);
  Symbol step=require_choice_step(s),recursion=require_membership_recursion(s);
  /* Recursion supplies (stage, previous-value graph) as its one bound item.
   * Only the captured set A crosses this binder; the step has no binders. */
  return E(A(recursion,R(Y),A(step,L(R(X)),U(o.p1,B))));
}
static Symbol build_enumeration_graph(DefinitionState *s) {
  Operations o=operations(s); Symbol enumeration=require_choice_enumeration(s);
  Symbol graph=require_function_graph(s);
  return E(A(graph,R(Y),A(enumeration,L(R(X)),B)));
}
static Symbol build_length(DefinitionState *s) {
  Operations o=operations(s);
  Symbol ordinal=require_ordinal(s),enumeration=require_choice_enumeration(s);
  Symbol minimum=require_membership_minimum(s);
  return E(U(minimum,AND(U(ordinal,B),EQ(A(enumeration,L(R(X)),B),L(R(X))))));
}
static Symbol build_cardinal(DefinitionState *s) {
  Operations o=operations(s);
  Symbol ordinal=require_ordinal(s),equipotent=require_equipotent(s);
  return E(AND(U(ordinal,R(X)),AI(IN(B,L(R(X))),NOT(A(equipotent,B,L(R(X)))))));
}
static Symbol build_cardinality(DefinitionState *s) {
  Operations o=operations(s);
  Symbol ordinal=require_ordinal(s),equipotent=require_equipotent(s);
  Symbol minimum=require_membership_minimum(s);
  return E(U(minimum,AND(U(ordinal,B),A(equipotent,B,L(R(X))))));
}
#define GETTER(fn,key,name,arity,build) \
  Symbol fn(DefinitionState *s) { \
    static const DefinitionRecipe r={"definition.cardinals." key ".v1",name,arity,0,build,NULL}; \
    return definition_require(s,&r); \
  }
GETTER(require_equipotent,"equipotent","equipotent",2,build_equipotent)
GETTER(require_choice_remainder,"choiceRemainder","choiceRemainder",2,build_remainder)
GETTER(require_choice_step,"choiceStep","choiceStep",2,build_step)
GETTER(require_choice_enumeration,"choiceEnumeration","choiceEnumeration",2,build_enumeration)
GETTER(require_choice_enumeration_graph,"choiceEnumerationGraph","choiceEnumerationGraph",2,build_enumeration_graph)
GETTER(require_choice_length,"choiceLength","choiceLength",1,build_length)
GETTER(require_cardinal,"cardinal","cardinal",1,build_cardinal)
GETTER(require_cardinality,"cardinality","card",1,build_cardinality)

static Symbol build_injects_into(DefinitionState *s) {
  Operations o=operations(s);Symbol injective=require_injective_function(s);
  Symbol domain=require_function_domain(s),image=require_function_image(s);
  return E(EA(U(injective,B),AND(EQ(U(domain,B),L(R(X))),A(o.subset,U(image,B),L(R(Y))))));
}
static Symbol build_finite(DefinitionState *s) {
  Symbol natural=require_natural(s),card=require_cardinality(s);
  return E(U(natural,U(card,R(X))));
}
static Symbol build_nat_cardinality(DefinitionState *s) {
  Symbol to_nat=require_to_nat(s),card=require_cardinality(s);
  return E(U(to_nat,U(card,R(X))));
}
GETTER(require_injects_into,"injectsInto","injectsInto",2,build_injects_into)
GETTER(require_finite,"finite","finite",1,build_finite)
GETTER(require_nat_cardinality,"natCard","natCard",1,build_nat_cardinality)

static Symbol build_set_parity(DefinitionState *s) {
  Symbol parity=require_natural_parity(s),card=require_cardinality(s);
  return E(U(parity,U(card,R(X))));
}
GETTER(require_set_parity,"setParity","setParity",1,build_set_parity)
/* Graph-valued Boolean sequence; missing values are harmless after rounding. */
static Symbol build_sequence_changes(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),tn=require_to_nat(s),next=require_natural_successor(s),apply=require_graph_apply(s),round=definition_symbol(s,"ite.RoundBool"),xor=require_xor(s);
  const DefinitionExpr *f=L(R(Y)),*here=U(round,A(apply,f,B)),*after=U(round,A(apply,f,U(next,B)));
  return E(A(select,U(tn,R(X)),A(xor,here,after)));
}
GETTER(require_sequence_changes,"sequenceChanges","sequenceChanges",2,build_sequence_changes)
/* The closing edge has index X, separate from the open prefix below X. */
static Symbol build_cycle_changes(DefinitionState *s) {
  Operations o=operations(s);Symbol changes=require_sequence_changes(s),apply=require_graph_apply(s),round=definition_symbol(s,"ite.RoundBool"),xor=require_xor(s),join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *old=A(changes,R(X),R(Y)),*closing=A(xor,U(round,A(apply,R(Y),R(o.empty))),U(round,A(apply,R(Y),R(X))));
  return E(A(o.ite,closing,PAIR(A(join,old,U(single,R(X))),old)));
}
GETTER(require_cycle_changes,"cycleChanges","cycleChanges",2,build_cycle_changes)
static Symbol cycle_changes_parity(DefinitionState *s) {
  Operations o=operations(s);Symbol cycle=require_cycle_changes(s),parity=require_set_parity(s),nat=require_natural(s);
  return E(IMP(U(nat,R(X)),EQ(U(parity,A(cycle,R(X),R(Y))),R(o.empty))));
}
static Symbol cycle_changes_membership(DefinitionState *s) {
  Operations o=operations(s);Symbol cycle=require_cycle_changes(s),changes=require_sequence_changes(s),apply=require_graph_apply(s),round=definition_symbol(s,"ite.RoundBool"),xor=require_xor(s);
  const DefinitionExpr *n=R(o.p0),*f=R(o.p1),*closing=A(xor,U(round,A(apply,f,R(o.empty))),U(round,A(apply,f,n)));
  return E(EQ(IN(R(Y),A(cycle,n,f)),A(definition_symbol(s,"bool.Or"),IN(R(Y),A(changes,n,f)),AND(EQ(R(Y),n),closing))));
}
static Symbol sequence_changes_parity(DefinitionState *s) {
  Operations o=operations(s);Symbol changes=require_sequence_changes(s),parity=require_set_parity(s),nat=require_natural(s),apply=require_graph_apply(s),round=definition_symbol(s,"ite.RoundBool"),xor=require_xor(s);
  return E(IMP(U(nat,R(X)),EQ(U(parity,A(changes,R(X),R(Y))),A(xor,U(round,A(apply,R(Y),R(o.empty))),U(round,A(apply,R(Y),R(X)))))));
}
static Symbol sequence_changes_closed(DefinitionState *s) {
  Operations o=operations(s);Symbol changes=require_sequence_changes(s),parity=require_set_parity(s),nat=require_natural(s),apply=require_graph_apply(s),round=definition_symbol(s,"ite.RoundBool");
  const DefinitionExpr *first=U(round,A(apply,R(Y),R(o.empty))),*last=U(round,A(apply,R(Y),R(X)));
  return E(IMP(AND(U(nat,R(X)),EQ(first,last)),EQ(U(parity,A(changes,R(X),R(Y))),R(o.empty))));
}
static Symbol sequence_changes_zero(DefinitionState *s) {
  Operations o=operations(s);Symbol changes=require_sequence_changes(s);
  return E(EQ(A(changes,R(o.empty),R(X)),R(o.empty)));
}
static Symbol sequence_changes_bounds(DefinitionState *s) {
  Operations o=operations(s);Symbol changes=require_sequence_changes(s),nat=require_natural(s),finite=require_finite(s);
  const DefinitionExpr *c=A(changes,R(X),R(Y));
  return E(IMP(U(nat,R(X)),AND(U(finite,c),NOT(IN(R(X),c)))));
}
static Symbol sequence_changes_step(DefinitionState *s) {
  Operations o=operations(s);Symbol changes=require_sequence_changes(s),nat=require_natural(s),succ=require_successor(s),next=require_natural_successor(s),apply=require_graph_apply(s),round=definition_symbol(s,"ite.RoundBool"),xor=require_xor(s),single=definition_symbol(s,"set.Singleton"),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *old=A(changes,R(X),R(Y)),*c=A(xor,U(round,A(apply,R(Y),R(X))),U(round,A(apply,R(Y),U(next,R(X)))));
  return E(IMP(U(nat,R(X)),EQ(A(changes,U(succ,R(X)),R(Y)),A(o.ite,c,PAIR(A(join,old,U(single,R(X))),old)))));
}
static Symbol sequence_changes_membership(DefinitionState *s) {
  Operations o=operations(s);Symbol changes=require_sequence_changes(s),tn=require_to_nat(s),next=require_natural_successor(s),apply=require_graph_apply(s),round=definition_symbol(s,"ite.RoundBool"),xor=require_xor(s);
  const DefinitionExpr *n=U(o.p0,R(X)),*f=U(o.p1,R(X)),*here=U(round,A(apply,f,R(Y))),*after=U(round,A(apply,f,U(next,R(Y))));
  return E(EQ(IN(R(Y),A(changes,n,f)),AND(IN(R(Y),U(tn,n)),A(xor,here,after))));
}
static Symbol set_parity_empty(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_set_parity(s);
  return E(EQ(U(parity,R(o.empty)),R(o.empty)));
}
static Symbol set_parity_singleton(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_set_parity(s),single=definition_symbol(s,"set.Singleton"),truth=definition_symbol(s,"bool.True");
  return E(EQ(U(parity,U(single,R(X))),R(truth)));
}
static Symbol set_parity_distinct_pair(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_set_parity(s),upair=definition_symbol(s,"set.Upair");
  return E(IMP(NOT(EQ(R(X),R(Y))),EQ(U(parity,A(upair,R(X),R(Y))),R(o.empty))));
}
static Symbol set_parity_rounded(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_set_parity(s),round=definition_symbol(s,"ite.RoundBool");
  return E(EQ(U(round,U(parity,R(X))),U(parity,R(X))));
}
static Symbol set_parity_invariant(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_set_parity(s),eqp=require_equipotent(s);
  return E(IMP(A(eqp,R(X),R(Y)),EQ(U(parity,R(X)),U(parity,R(Y)))));
}
/* No order or noncrossing hypothesis: every finite fixed-point-free
 * involution has an even domain. Application stays in the function interface. */
static Symbol finite_involution_even(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),parity=require_set_parity(s),
    function=require_function(s),domain=require_function_domain(s),at=require_graph_apply(s);
  const DefinitionExpr *d=U(domain,R(X)),*v=A(at,L(R(X)),B);
  const DefinitionExpr *law=AI(IN(B,L(d)),AND(IN(v,L(d)),
    AND(EQ(A(at,L(R(X)),v),B),NOT(EQ(v,B)))));
  return E(IMP(AND(U(finite,d),AND(U(function,R(X)),law)),EQ(U(parity,d),R(o.empty))));
}
static Symbol finite_parity_disjoint_union(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_set_parity(s),finite=require_finite(s),join=definition_symbol(s,"set.Union2"),disjoint=definition_symbol(s,"set.Disjoint"),xor=require_xor(s);
  return E(IMP(AND(U(finite,R(X)),AND(U(finite,R(Y)),A(disjoint,R(X),R(Y)))),EQ(U(parity,A(join,R(X),R(Y))),A(xor,U(parity,R(X)),U(parity,R(Y))))));
}
static Symbol symmetric_difference_membership(DefinitionState *s) {
  Operations o=operations(s);Symbol sym=require_symmetric_difference(s),xor=require_xor(s);
  return E(EQ(IN(R(Y),A(sym,U(o.p0,R(X)),U(o.p1,R(X)))),A(xor,IN(R(Y),U(o.p0,R(X))),IN(R(Y),U(o.p1,R(X))))));
}
static Symbol finite_parity_symmetric_difference(DefinitionState *s) {
  Operations o=operations(s);Symbol sym=require_symmetric_difference(s),parity=require_set_parity(s),finite=require_finite(s),xor=require_xor(s);
  const DefinitionExpr *difference=A(sym,R(X),R(Y));
  return E(IMP(AND(U(finite,R(X)),U(finite,R(Y))),AND(U(finite,difference),EQ(U(parity,difference),A(xor,U(parity,R(X)),U(parity,R(Y)))))));
}
static Symbol finite_parity_equality(DefinitionState *s) {
  Operations o=operations(s);Symbol sym=require_symmetric_difference(s),parity=require_set_parity(s),finite=require_finite(s);
  return E(IMP(AND(U(finite,R(X)),U(finite,R(Y))),EQ(EQ(U(parity,R(X)),U(parity,R(Y))),NOT(U(parity,A(sym,R(X),R(Y)))))));
}
static Symbol finite_parity_conditional_insert(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_set_parity(s),finite=require_finite(s),join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton"),round=definition_symbol(s,"ite.RoundBool"),xor=require_xor(s);
  const DefinitionExpr *a=U(o.p0,R(X)),*x=U(o.p1,R(X)),*insert=A(join,a,U(single,x));
  return E(IMP(AND(U(finite,a),NOT(IN(x,a))),EQ(U(parity,A(o.ite,R(Y),PAIR(insert,a))),A(xor,U(parity,a),U(round,R(Y))))));
}
static Symbol finite_parity_insert(DefinitionState *s) {
  Operations o=operations(s);Symbol parity=require_set_parity(s),finite=require_finite(s),join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
  return E(IMP(AND(U(finite,R(X)),NOT(IN(R(Y),R(X)))),EQ(U(parity,A(join,R(X),U(single,R(Y)))),NOT(U(parity,R(X))))));
}
static Symbol equipotence_reflexive(DefinitionState *s) {
  Symbol eqp=require_equipotent(s);
  return E(A(eqp,R(X),R(X)));
}
static Symbol equipotence_symmetric(DefinitionState *s) {
  Operations o=operations(s);Symbol eqp=require_equipotent(s);
  return E(EQ(A(eqp,R(X),R(Y)),A(eqp,R(Y),R(X))));
}
static Symbol equipotence_transitive(DefinitionState *s) {
  Operations o=operations(s);Symbol eqp=require_equipotent(s);
  const DefinitionExpr *a=U(o.p0,R(X)),*b=U(o.p1,R(X));
  return E(IMP(AND(A(eqp,a,b),A(eqp,b,R(Y))),A(eqp,a,R(Y))));
}
static Symbol cardinality_characterization(DefinitionState *s) {
  Operations o=operations(s);Symbol eqp=require_equipotent(s),card=require_cardinality(s);
  return E(EQ(A(eqp,R(X),R(Y)),EQ(U(card,R(X)),U(card,R(Y)))));
}
static Symbol cardinality_empty(DefinitionState *s) {
  Operations o=operations(s);Symbol card=require_cardinality(s);
  return E(EQ(U(card,R(o.empty)),R(o.empty)));
}
static Symbol cardinality_singleton(DefinitionState *s) {
  Operations o=operations(s);Symbol card=require_cardinality(s);
  Symbol singleton=definition_symbol(s,"set.Singleton"),one=definition_symbol(s,"bool.True");
  return E(EQ(U(card,U(singleton,R(X))),R(one)));
}
static Symbol cardinality_injection(DefinitionState *s) {
  Operations o=operations(s);Symbol card=require_cardinality(s),injects=require_injects_into(s);
  return E(IMP(A(injects,R(X),R(Y)),A(o.subset,U(card,R(X)),U(card,R(Y)))));
}
static Symbol natural_pigeonhole(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),injects=require_injects_into(s);
  return E(IMP(AND(U(nat,R(X)),IN(R(Y),R(X))),NOT(A(injects,R(X),R(Y)))));
}
static Symbol natural_cardinal(DefinitionState *s) {
  Symbol to_nat=require_to_nat(s),cardinal=require_cardinal(s);
  return E(U(cardinal,U(to_nat,R(X))));
}
static Symbol natural_cardinality(DefinitionState *s) {
  Operations o=operations(s);Symbol to_nat=require_to_nat(s),card=require_cardinality(s);
  const DefinitionExpr *n=U(to_nat,R(X));
  return E(EQ(U(card,n),n));
}
static Symbol finite_characterization(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),nat=require_natural(s),eqp=require_equipotent(s);
  return E(EQ(U(finite,R(X)),EA(U(nat,B),A(eqp,L(R(X)),B))));
}
static Symbol finite_invariant(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),eqp=require_equipotent(s);
  return E(IMP(A(eqp,R(X),R(Y)),EQ(U(finite,R(X)),U(finite,R(Y)))));
}
static Symbol finite_cardinality(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),card=require_cardinality(s),nc=require_nat_cardinality(s);
  return E(IMP(U(finite,R(X)),EQ(U(nc,R(X)),U(card,R(X)))));
}
static Symbol finite_ordinal_cardinality(DefinitionState*s) {
  Operations o=operations(s);Symbol finite=require_finite(s),ordinal=require_ordinal(s),card=require_cardinality(s);
  return E(IMP(AND(U(finite,R(X)),U(ordinal,R(X))),EQ(U(card,R(X)),R(X))));
}
static Symbol finite_choice_length(DefinitionState*s) {
  Operations o=operations(s);Symbol finite=require_finite(s),length=require_choice_length(s),card=require_cardinality(s);
  return E(IMP(U(finite,R(X)),EQ(U(length,R(X)),U(card,R(X)))));
}
static Symbol finite_choice_enumeration(DefinitionState*s) {
  Operations o=operations(s);Symbol finite=require_finite(s),graph=require_choice_enumeration_graph(s),card=require_nat_cardinality(s),
    injective=require_injective_function(s),domain=require_function_domain(s),image=require_function_image(s);
  const DefinitionExpr*n=U(card,R(X)),*g=A(graph,R(X),n);
  return E(IMP(U(finite,R(X)),AND(U(injective,g),AND(EQ(U(domain,g),n),EQ(U(image,g),R(X))))));
}
static Symbol nat_cardinality_natural(DefinitionState *s) {
  Symbol nat=require_natural(s),nc=require_nat_cardinality(s);
  return E(U(nat,U(nc,R(X))));
}
static Symbol nat_cardinality_invariant(DefinitionState *s) {
  Operations o=operations(s);Symbol eqp=require_equipotent(s),nc=require_nat_cardinality(s);
  return E(IMP(A(eqp,R(X),R(Y)),EQ(U(nc,R(X)),U(nc,R(Y)))));
}
static Symbol finite_empty(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s);
  return E(U(finite,R(o.empty)));
}
static Symbol finite_singleton(DefinitionState *s) {
  Symbol finite=require_finite(s),singleton=definition_symbol(s,"set.Singleton");
  return E(U(finite,U(singleton,R(X))));
}

/* These are statements to prove, not assumptions. */
static Symbol no_ordinal_container(DefinitionState *s) {
  Operations o=operations(s); Symbol ordinal=require_ordinal(s);
  return E(NOT(AI(U(ordinal,B),IN(B,L(R(X))))));
}
static Symbol enumeration_recursion(DefinitionState *s) {
  Operations o=operations(s);
  Symbol enumeration=require_choice_enumeration(s),graph=require_choice_enumeration_graph(s);
  Symbol step=require_choice_step(s);
  return E(EQ(A(enumeration,R(X),R(Y)),A(step,R(X),A(graph,R(X),R(Y)))));
}
static Symbol enumeration_graph(DefinitionState *s) {
  Operations o=operations(s);
  Symbol graph=require_choice_enumeration_graph(s),function=require_function(s);
  Symbol domain=require_function_domain(s);
  const DefinitionExpr *g=A(graph,R(X),R(Y));
  return E(AND(U(function,g),EQ(U(domain,g),R(Y))));
}
static Symbol enumeration_fresh(DefinitionState *s) {
  Operations o=operations(s); Symbol ordinal=require_ordinal(s);
  Symbol enumeration=require_choice_enumeration(s),graph=require_choice_enumeration_graph(s);
  Symbol image=require_function_image(s);
  const DefinitionExpr *value=A(enumeration,R(X),R(Y));
  return E(IMP(AND(U(ordinal,R(Y)),NOT(EQ(value,R(X)))),
    AND(IN(value,R(X)),NOT(IN(value,U(image,A(graph,R(X),R(Y))))))));
}
static Symbol enumeration_injective(DefinitionState *s) {
  Operations o=operations(s); Symbol ordinal=require_ordinal(s);
  Symbol enumeration=require_choice_enumeration(s),graph=require_choice_enumeration_graph(s);
  Symbol injective=require_injective_function(s);
  return E(IMP(AND(U(ordinal,R(Y)),NOT(EQ(A(enumeration,R(X),R(Y)),R(X)))),
    U(injective,A(graph,R(X),R(Y)))));
}
static Symbol enumeration_exhaustion(DefinitionState *s) {
  Operations o=operations(s);
  Symbol ordinal=require_ordinal(s),enumeration=require_choice_enumeration(s);
  return E(EA(U(ordinal,B),EQ(A(enumeration,L(R(X)),B),L(R(X)))));
}
static Symbol length_valid(DefinitionState *s) {
  Operations o=operations(s);
  Symbol ordinal=require_ordinal(s),enumeration=require_choice_enumeration(s),length=require_choice_length(s);
  const DefinitionExpr *n=U(length,R(X));
  return E(AND(U(ordinal,n),AND(EQ(A(enumeration,R(X),n),R(X)),
    AI(IN(B,L(n)),NOT(EQ(A(enumeration,L(R(X)),B),L(R(X))))))));
}
static Symbol enumeration_bijection(DefinitionState *s) {
  Operations o=operations(s);
  Symbol graph=require_choice_enumeration_graph(s),length=require_choice_length(s);
  Symbol injective=require_injective_function(s),domain=require_function_domain(s),image=require_function_image(s);
  const DefinitionExpr *n=U(length,R(X)),*g=A(graph,R(X),n);
  return E(AND(U(injective,g),AND(EQ(U(domain,g),n),EQ(U(image,g),R(X)))));
}
static Symbol ordinal_representative(DefinitionState *s) {
  Operations o=operations(s);
  Symbol ordinal=require_ordinal(s),equipotent=require_equipotent(s);
  return E(EA(U(ordinal,B),A(equipotent,L(R(X)),B)));
}
static Symbol cardinality_valid(DefinitionState *s) {
  Operations o=operations(s);
  Symbol cardinal=require_cardinal(s),card=require_cardinality(s),equipotent=require_equipotent(s);
  return E(AND(U(cardinal,U(card,R(X))),A(equipotent,R(X),U(card,R(X)))));
}
static Symbol cardinality_least(DefinitionState *s) {
  Operations o=operations(s);
  Symbol ordinal=require_ordinal(s),card=require_cardinality(s),equipotent=require_equipotent(s);
  return E(IMP(AND(U(ordinal,R(Y)),A(equipotent,R(X),R(Y))),A(o.subset,U(card,R(X)),R(Y))));
}
static Symbol cardinality_invariant(DefinitionState *s) {
  Operations o=operations(s); Symbol card=require_cardinality(s),equipotent=require_equipotent(s);
  return E(IMP(A(equipotent,R(X),R(Y)),EQ(U(card,R(X)),U(card,R(Y)))));
}
static Symbol cardinality_fixed(DefinitionState *s) {
  Operations o=operations(s); Symbol cardinal=require_cardinal(s),card=require_cardinality(s);
  return E(IMP(U(cardinal,R(X)),EQ(U(card,R(X)),R(X))));
}
static Symbol cardinality_idempotent(DefinitionState *s) {
  Operations o=operations(s); Symbol card=require_cardinality(s);
  return E(EQ(U(card,U(card,R(X))),U(card,R(X))));
}
static Symbol finite_subset(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s);
  return E(IMP(AND(U(finite,R(Y)),A(o.subset,R(X),R(Y))),U(finite,R(X))));
}
static Symbol finite_powerset(DefinitionState*s){
  Operations o=operations(s);Symbol finite=require_finite(s),power=definition_symbol(s,"set.Powerset");
  return E(IMP(U(finite,R(X)),U(finite,U(power,R(X)))));
}
static Symbol finite_subset_cardinality(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),card=require_cardinality(s);
  return E(IMP(AND(U(finite,R(Y)),A(o.subset,R(X),R(Y))),A(o.subset,U(card,R(X)),U(card,R(Y)))));
}
static Symbol finite_subset_split(DefinitionState*s){
 Operations o=operations(s);Symbol finite=require_finite(s),card=require_cardinality(s),add=require_integer_add(s),select=require_select(s);
 const DefinitionExpr *rest=A(select,R(Y),NOT(IN(B,L(R(X)))));
 return E(IMP(AND(U(finite,R(Y)),A(o.subset,R(X),R(Y))),
   EQ(U(card,R(Y)),A(add,U(card,R(X)),U(card,rest)))));
}
static Symbol finite_upair(DefinitionState *s) {
  Symbol finite=require_finite(s),upair=definition_symbol(s,"set.Upair");
  return E(U(finite,A(upair,R(X),R(Y))));
}
static Symbol finite_union(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),join=definition_symbol(s,"set.Union2");
  return E(IMP(AND(U(finite,R(X)),U(finite,R(Y))),U(finite,A(join,R(X),R(Y)))));
}
static Symbol finite_disjoint_union(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),card=require_cardinality(s),add=require_integer_add(s);
  Symbol un=definition_symbol(s,"set.Union2"),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *joined=A(un,R(X),R(Y));
  return E(IMP(AND(U(finite,R(X)),AND(U(finite,R(Y)),A(disjoint,R(X),R(Y)))),
    AND(U(finite,joined),EQ(U(card,joined),A(add,U(card,R(X)),U(card,R(Y)))))));
}
static Symbol uniform_disjoint_family(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),card=require_cardinality(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *family=L(R(X)),*a=U(o.p0,B),*b=U(o.p1,B);
  const DefinitionExpr *size=AI(IN(B,family),AND(U(finite,B),EQ(U(card,B),L(R(Y)))));
  const DefinitionExpr *pairs=AND(IN(a,family),AND(IN(b,family),NOT(EQ(a,b))));
  return E(AND(size,AI(pairs,A(disjoint,a,b))));
}
Symbol require_uniform_disjoint_family(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.cardinals.uniform-disjoint-family.v1","uniformDisjointFamily",2,0,uniform_disjoint_family,NULL};
  return definition_require(s,&r);
}
static Symbol finite_uniform_union(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),card=require_cardinality(s),mul=require_integer_mul(s),
    big=definition_symbol(s,"set.Bigunion"),uniform=require_uniform_disjoint_family(s);
  const DefinitionExpr *family=R(X),*joined=U(big,family);
  const DefinitionExpr *guard=AND(U(finite,family),A(uniform,family,R(Y)));
  return E(IMP(guard,AND(U(finite,joined),EQ(U(card,joined),A(mul,U(card,family),R(Y))))));
}
static Symbol finite_union_intersection_count(DefinitionState *s){
  Operations o=operations(s);Symbol finite=require_finite(s),card=require_nat_cardinality(s),add=require_integer_add(s),
    join=definition_symbol(s,"set.Union2"),meet=require_intersection(s);
  const DefinitionExpr *guard=AND(U(finite,R(X)),U(finite,R(Y)));
  return E(IMP(guard,EQ(A(add,U(card,R(X)),U(card,R(Y))),
    A(add,U(card,A(join,R(X),R(Y))),U(card,A(meet,R(X),R(Y)))))));
}
static Symbol finite_insert(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),card=require_cardinality(s),succ=require_successor(s);
  Symbol un=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *joined=A(un,R(X),U(single,R(Y)));
  return E(IMP(AND(U(finite,R(X)),NOT(IN(R(Y),R(X)))),AND(U(finite,joined),EQ(U(card,joined),U(succ,U(card,R(X)))))));
}
static Symbol finite_proper_subset_cardinality(DefinitionState *s) {
 Operations o=operations(s);Symbol finite=require_finite(s),card=require_cardinality(s);
 return E(IMP(AND(U(finite,R(Y)),AND(A(o.subset,R(X),R(Y)),NOT(EQ(R(X),R(Y))))),IN(U(card,R(X)),U(card,R(Y)))));
}
/* New elements may be added inside B, but losing one element outside B
 * strictly decreases the finite outside part. X=(F,R), Y=(B,e). */
static Symbol finite_difference_decrease(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),card=require_cardinality(s),select=require_select(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *f=R(o.p0),*r=R(o.p1),*b=U(o.p0,R(Y)),*e=U(o.p1,R(Y));
  const DefinitionExpr *fd=A(select,f,NOT(IN(B,L(b)))),*rd=A(select,r,NOT(IN(B,L(b))));
  return E(IMP(AND(U(finite,f),AND(A(o.subset,r,A(join,f,b)),AND(IN(e,fd),NOT(IN(e,r))))),IN(U(card,rd),U(card,fd))));
}
static Symbol finite_remove_cardinality(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),card=require_cardinality(s),select=require_select(s);
  const DefinitionExpr *rest=A(select,R(X),NOT(IN(B,L(U(definition_symbol(s,"set.Singleton"),R(Y))))));
  return E(IMP(AND(U(finite,R(X)),IN(R(Y),R(X))),IN(U(card,rest),U(card,R(X)))));
}
static Symbol finite_induction(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),keep=require_ctx_keep(s);
  Symbol let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),round=definition_symbol(s,"ite.RoundBool");
  Symbol un=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *a=U(o.p0,B),*x=U(o.p1,B),*body=A(comp,R(X),U(keep,R(tail)));
  const DefinitionExpr *step=AI(NOT(IN(x,a)),IMP(U(round,A(let,a,body)),U(round,A(let,A(un,a,U(single,x)),body))));
  return E(IMP(AND(U(round,A(let,R(o.empty),R(X))),step),AI(U(finite,B),R(X))));
}
/* A predicate closed under empty and binary unions holds on the union of
 * every finite family of sets satisfying it. Y binds the set argument. */
static Symbol finite_union_closure(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),keep=require_ctx_keep(s);
  Symbol let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),round=definition_symbol(s,"ite.RoundBool");
  Symbol un=definition_symbol(s,"set.Union2"),big=definition_symbol(s,"set.Bigunion");
  const DefinitionExpr *body=A(comp,R(Y),U(keep,R(tail))),*a=U(o.p0,B),*b=U(o.p1,B);
  const DefinitionExpr *closure=AI(AND(U(round,A(let,a,body)),U(round,A(let,b,body))),U(round,A(let,A(un,a,b),body)));
  return E(IMP(AND(U(finite,R(X)),AND(U(round,A(let,R(o.empty),R(Y))),AND(closure,AI(IN(B,L(R(X))),R(Y))))),U(round,A(let,U(big,R(X)),R(Y)))));
}
static Symbol equipotence_successor_split(DefinitionState *s) {
  Operations o=operations(s);Symbol ep=require_equipotent(s),succ=require_successor(s),single=definition_symbol(s,"set.Singleton"),un=definition_symbol(s,"set.Union2");
  const DefinitionExpr *a=U(o.p0,B),*x=U(o.p1,B);
  return E(IMP(A(ep,R(X),U(succ,R(Y))),U(definition_symbol(s,"quant.Exists"),
    AND(NOT(IN(x,a)),AND(EQ(L(R(X)),A(un,a,U(single,x))),A(ep,a,L(R(Y))))))));
}
static Symbol equipotence_insert(DefinitionState *s) {
  Operations o=operations(s);Symbol ep=require_equipotent(s),single=definition_symbol(s,"set.Singleton"),un=definition_symbol(s,"set.Union2");
  const DefinitionExpr *a=U(o.p0,R(X)),*x=U(o.p1,R(X)),*b=U(o.p0,R(Y)),*y=U(o.p1,R(Y));
  return E(IMP(AND(A(ep,a,b),AND(NOT(IN(x,a)),NOT(IN(y,b)))),A(ep,A(un,a,U(single,x)),A(un,b,U(single,y)))));
}
static Symbol product_row_equivalence(DefinitionState *s) {
  Symbol ep=require_equipotent(s),single=definition_symbol(s,"set.Singleton"),product=definition_symbol(s,"set.CartProd");
  return E(A(ep,R(Y),A(product,U(single,R(X)),R(Y))));
}
static Symbol finite_image(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),image=definition_symbol(s,"set.Image");
  return E(IMP(U(finite,R(X)),U(finite,A(image,R(X),R(Y)))));
}
/* X=(finite target, source), Y is the image body. Its own argument
 * binder must survive the existential quantification over a subfamily. */
static Symbol finite_image_section(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),keep=require_ctx_keep(s);
  Symbol comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *b=U(o.p0,R(X)),*a=U(o.p1,R(X));
  const DefinitionExpr *body=A(comp,R(Y),U(keep,R(tail)));
  return E(IMP(AND(U(finite,b),A(o.subset,b,A(o.image,a,R(Y)))),
    EA(U(finite,B),AND(A(o.subset,B,L(a)),EQ(A(o.image,B,body),L(b))))));
}
static Symbol finite_product(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),card=require_cardinality(s),mul=require_integer_mul(s),product=definition_symbol(s,"set.CartProd");
  const DefinitionExpr *p=A(product,R(X),R(Y));
  return E(IMP(AND(U(finite,R(X)),U(finite,R(Y))),AND(U(finite,p),EQ(U(card,p),A(mul,U(card,R(X)),U(card,R(Y)))))));
}
static Symbol nat_cardinality_product(DefinitionState *s) {
  Operations o=operations(s);Symbol nc=require_nat_cardinality(s),mul=require_integer_mul(s);
  Symbol product=definition_symbol(s,"set.CartProd");
  return E(EQ(U(nc,A(product,R(X),R(Y))),A(mul,U(nc,R(X)),U(nc,R(Y)))));
}
#define CHALLENGE(name,desc,arity,build) \
  {name,desc,{"challenge.cardinals." name ".v1",NULL,arity,0,build,NULL}}
static Symbol function_domain_equipotent(DefinitionState *s) {
  Operations o=operations(s);Symbol fn=require_function(s),dom=require_function_domain(s),eqp=require_equipotent(s);
  return E(IMP(U(fn,R(X)),A(eqp,R(X),U(dom,R(X)))));
}
static Symbol function_cardinality(DefinitionState *s) {
  Operations o=operations(s);Symbol fn=require_function(s),dom=require_function_domain(s),card=require_cardinality(s);
  return E(IMP(U(fn,R(X)),EQ(U(card,R(X)),U(card,U(dom,R(X))))));
}
static Symbol finite_function(DefinitionState *s) {
  Operations o=operations(s);Symbol fn=require_function(s),dom=require_function_domain(s),finite=require_finite(s);
  return E(IMP(AND(U(fn,R(X)),U(finite,U(dom,R(X)))),U(finite,R(X))));
}
static Symbol finite_function_image(DefinitionState *s) {
  Operations o=operations(s);Symbol fn=require_function(s),dom=require_function_domain(s),finite=require_finite(s),im=require_function_image(s);
  return E(IMP(AND(U(fn,R(X)),U(finite,U(dom,R(X)))),U(finite,U(im,R(X)))));
}
static Symbol finite_image_cardinality(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),card=require_cardinality(s);
  return E(IMP(U(finite,R(X)),A(o.subset,U(card,A(o.image,R(X),R(Y))),U(card,R(X)))));
}
/* X is (A,(x,y)). The second argument is the image's binder body. */
static Symbol finite_equal_image_cancel(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),card=require_cardinality(s),let=definition_symbol(s,"context.Let");
  const DefinitionExpr *a=U(o.p0,R(X)),*points=U(o.p1,R(X)),*x=U(o.p0,points),*y=U(o.p1,points);
  const DefinitionExpr *size=EQ(U(card,A(o.image,a,R(Y))),U(card,a));
  const DefinitionExpr *same=EQ(A(let,x,R(Y)),A(let,y,R(Y)));
  return E(IMP(AND(U(finite,a),AND(size,AND(IN(x,a),AND(IN(y,a),same)))),EQ(x,y)));
}
static Symbol finite_function_image_cardinality(DefinitionState *s) {
  Operations o=operations(s);Symbol fn=require_function(s),dom=require_function_domain(s),finite=require_finite(s),im=require_function_image(s),card=require_cardinality(s);
  return E(IMP(AND(U(fn,R(X)),U(finite,U(dom,R(X)))),A(o.subset,U(card,U(im,R(X))),U(card,U(dom,R(X))))));
}
static Symbol finite_injective_endomorphism(DefinitionState *s) {
  Operations o=operations(s);Symbol inj=require_injective_function(s),dom=require_function_domain(s),im=require_function_image(s),finite=require_finite(s);
  return E(IMP(AND(U(finite,U(dom,R(X))),AND(U(inj,R(X)),A(o.subset,U(im,R(X)),U(dom,R(X))))),EQ(U(im,R(X)),U(dom,R(X)))));
}
static Symbol injective_filter_cardinality(DefinitionState *s) {
  Operations o=operations(s);Symbol inj=require_injective_function(s),dom=require_function_domain(s),im=require_function_image(s),
    card=require_cardinality(s),select=require_select(s),at=require_graph_apply(s),keep=require_ctx_keep(s),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *body=A(let,A(at,L(R(X)),B),A(comp,R(Y),U(keep,R(tail))));
  return E(IMP(U(inj,R(X)),EQ(U(card,A(select,U(dom,R(X)),body)),U(card,A(select,U(im,R(X)),R(Y))))));
}
/* Counting a predicate over a normalized natural prefix. The predicate keeps
 * its own bound argument inside the recursion's (index,accumulator) binder. */
static Symbol natural_filter_count(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),card=require_cardinality(s),
    normal=require_to_nat(s),rec=require_natural_recursion(s),next=require_natural_successor(s),keep=require_ctx_keep(s),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *body=A(comp,R(Y),U(keep,R(tail))),*value=U(o.p1,B),
    *step=A(o.ite,A(let,U(o.p0,B),body),PAIR(U(next,value),value));
  return E(EQ(U(card,A(select,U(normal,R(X)),R(Y))),A(rec,PAIR(R(o.empty),U(normal,R(X))),step)));
}
/* Oriented incidence domains: row i has toNat(Y(i)) positions. Pair tags
 * make rows disjoint without any assumptions about their contents. */
static Symbol natural_fiber_cardinality(DefinitionState*s){
 Operations o=operations(s);Symbol normal=require_to_nat(s),card=require_cardinality(s),finite=require_finite(s),rec=require_natural_recursion(s),add=require_integer_add(s),single=definition_symbol(s,"set.Singleton"),product=definition_symbol(s,"set.CartProd"),un=definition_symbol(s,"set.Iunion"),keep=require_ctx_keep(s),let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
 const DefinitionExpr*n=U(normal,R(X)),*rows=A(un,n,A(product,U(single,B),U(normal,R(Y)))),*body=A(comp,R(Y),U(keep,R(tail))),*step=A(add,U(o.p1,B),U(normal,A(let,U(o.p0,B),body)));
 return E(AND(U(finite,rows),EQ(U(card,rows),A(rec,PAIR(R(o.empty),n),step))));
}
static Symbol natural_filter_shift(DefinitionState*s) {
  Operations o=operations(s);Symbol select=require_select(s),card=require_cardinality(s),
    nat=require_natural(s),succ=require_successor(s),next=require_natural_successor(s),keep=require_ctx_keep(s),
    let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *shift=A(let,U(succ,B),A(comp,R(Y),U(keep,R(tail)))),
    *count=U(card,A(select,R(X),shift));
  return E(IMP(U(nat,R(X)),EQ(U(card,A(select,U(succ,R(X)),R(Y))),
    A(o.ite,A(let,R(o.empty),R(Y)),PAIR(U(next,count),count)))));
}
static Symbol natural_filter_successor(DefinitionState*s){
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),next=require_natural_successor(s),
    select=require_select(s),card=require_cardinality(s),let=definition_symbol(s,"context.Let");
  const DefinitionExpr *count=U(card,A(select,R(X),R(Y)));
  return E(IMP(U(nat,R(X)),EQ(U(card,A(select,U(succ,R(X)),R(Y))),
    A(o.ite,A(let,R(X),R(Y)),PAIR(U(next,count),count)))));
}
static Symbol natural_filter_valid(DefinitionState*s){
  Symbol select=require_select(s),card=require_cardinality(s),nat=require_natural(s),normal=require_to_nat(s);
  return E(U(nat,U(card,A(select,U(normal,R(X)),R(Y)))));
}
/* X=ambient set, Y=(natural prefix,predicate body). */
static Symbol natural_filter_restrict(DefinitionState*s){
  Operations o=operations(s);Symbol select=require_select(s),card=require_cardinality(s),
    nc=require_nat_cardinality(s),nat=require_natural(s),meet=require_intersection(s);
  const DefinitionExpr *n=U(o.p0,R(Y)),*p=U(o.p1,R(Y));
  return E(IMP(AND(U(nat,n),A(o.subset,n,R(X))),
    EQ(U(nc,A(meet,A(select,R(X),p),n)),U(card,A(select,n,p)))));
}
#include "cardinal-finite-sums.inc"
static const DefinitionChallenge challenges[]={
  {"integer-finite-set-sum-enumeration","Any injective enumeration computes the same signed finite-set sum",
    {"challenge.cardinals.integer-finite-set-sum-enumeration.v1",NULL,2,0,finite_set_sum_enumeration,NULL}},
  {"integer-finite-set-sum-permutation","Permuting a finite carrier preserves its signed sum",
    {"challenge.cardinals.integer-finite-set-sum-permutation.v1",NULL,2,2,finite_set_sum_permutation,NULL}},
  {"integer-finite-set-sum-restrict","The signed sum on a subset is the carrier sum with other entries set to zero",
    {"challenge.cardinals.integer-finite-set-sum-restrict.v1",NULL,2,2,finite_set_sum_restrict,NULL}},
  {"integer-finite-set-sum-partition","A finite disjoint partition adds the signed sums of its members",
    {"challenge.cardinals.integer-finite-set-sum-partition.v1",NULL,2,2,finite_set_sum_partition,NULL}},
  {"integer-finite-set-sum-congruence","Pointwise agreement of integer interpretations preserves a finite-set sum",
    {"challenge.cardinals.integer-finite-set-sum-congruence.v1",NULL,2,0,finite_set_sum_congruence,NULL}},
  {"integer-finite-set-sum-monotone","Pointwise integer bounds bound a finite-set sum",
    {"challenge.cardinals.integer-finite-set-sum-monotone.v1",NULL,2,0,finite_set_sum_monotone,NULL}},
  {"integer-finite-set-sum-add","Pointwise integer addition commutes with finite-set sums",
    {"challenge.cardinals.integer-finite-set-sum-add.v1",NULL,2,0,finite_set_sum_add,NULL}},
  {"integer-finite-set-sum-scale","Integer scaling commutes with a finite-set sum",
    {"challenge.cardinals.integer-finite-set-sum-scale.v1",NULL,2,2,finite_set_sum_scale,NULL}},
  {"integer-finite-set-sum-constant","A constant contributes its value times the finite cardinality",
    {"challenge.cardinals.integer-finite-set-sum-constant.v1",NULL,2,0,finite_set_sum_constant,NULL}},
  {"integer-finite-set-sum-transfers","Transfers across any permutation of a finite carrier have signed sum zero",
    {"challenge.cardinals.integer-finite-set-sum-transfers.v1",NULL,2,2,finite_set_sum_transfers,NULL}},
  {"natural-fiber-cardinality","The cardinality of a finite domain of indexed row positions is the sum of row lengths",{"challenge.cardinals.natural-fiber-cardinality.v1",NULL,2,2,natural_fiber_cardinality,NULL}},
  {"natural-filter-shift","A selected successor prefix splits into its first test and shifted tail",{"challenge.cardinals.natural-filter-shift.v1",NULL,2,2,natural_filter_shift,NULL}},
  {"natural-filter-successor","Appending one index increments its selected count exactly when the predicate holds",{"challenge.cardinals.natural-filter-successor.v1",NULL,2,2,natural_filter_successor,NULL}},
  {"natural-filter-valid","Selecting a natural prefix has natural cardinality",{"challenge.cardinals.natural-filter-valid.v1",NULL,2,2,natural_filter_valid,NULL}},
  CHALLENGE("natural-filter-restrict","Natural prefix rank is the cardinality of its restricted predicate",2,natural_filter_restrict),
  CHALLENGE("finite-injective-endomorphism","An injective function on a finite set into itself is onto",1,finite_injective_endomorphism),
  {"injective-filter-cardinality","An injection preserves the cardinality of predicate-selected indices and values",{"challenge.cardinals.injective-filter-cardinality.v1",NULL,2,2,injective_filter_cardinality,NULL}},
  {"natural-filter-count","Counting a predicate equals the cardinality of selected natural indices",{"challenge.cardinals.natural-filter-count.v1",NULL,2,2,natural_filter_count,NULL}},
  CHALLENGE("function-domain-equipotent","A function graph is equipotent to its domain",1,function_domain_equipotent),
  CHALLENGE("function-cardinality","Function graph and domain have equal cardinalities",1,function_cardinality),
  CHALLENGE("finite-function","A function on a finite domain has a finite graph",1,finite_function),
  CHALLENGE("finite-function-image","A function on a finite domain has a finite image",1,finite_function_image),
  {"finite-image-cardinality","Image cardinality is bounded by its finite source",{"challenge.cardinals.finite-image-cardinality.v1",NULL,2,2,finite_image_cardinality,NULL}},
  {"finite-equal-image-cancel","A map from a finite set onto an equally large image is injective",{"challenge.cardinals.finite-equal-image-cancel.v1",NULL,2,2,finite_equal_image_cancel,NULL}},
  CHALLENGE("finite-function-image-cardinality","Finite function image cardinality is bounded by domain cardinality",1,finite_function_image_cardinality),
  CHALLENGE("ordinal-no-containing-set","No set contains every ordinal",1,no_ordinal_container),
  CHALLENGE("choice-enumeration-recursion","Choice enumeration obeys its recursion equation",2,enumeration_recursion),
  CHALLENGE("choice-enumeration-graph","The enumeration graph is a function on its stage",2,enumeration_graph),
  CHALLENGE("choice-enumeration-fresh","Every unexhausted ordinal stage chooses a fresh member",2,enumeration_fresh),
  CHALLENGE("choice-enumeration-injective","Enumeration is injective before exhaustion",2,enumeration_injective),
  CHALLENGE("choice-enumeration-exhaustion","Every set is exhausted at an ordinal stage",1,enumeration_exhaustion),
  CHALLENGE("choice-length-valid","The first exhaustion stage is a well-defined ordinal",1,length_valid),
  CHALLENGE("choice-enumeration-bijection","Enumeration up to first exhaustion is a bijection onto the set",1,enumeration_bijection),
  CHALLENGE("ordinal-representative","Every set is equipotent to an ordinal",1,ordinal_representative),
  CHALLENGE("cardinality-valid","Cardinality is an equipotent cardinal",1,cardinality_valid),
  CHALLENGE("cardinality-least","Cardinality is the least equipotent ordinal",2,cardinality_least),
  CHALLENGE("cardinality-invariant","Equipotent sets have equal cardinalities",2,cardinality_invariant),
  CHALLENGE("cardinality-fixed","A cardinal is its own cardinality",1,cardinality_fixed),
  CHALLENGE("cardinality-idempotent","Cardinality is idempotent",1,cardinality_idempotent),
  CHALLENGE("equipotence-reflexive","Every set is equipotent to itself",1,equipotence_reflexive),
  CHALLENGE("equipotence-symmetric","Equipotence is symmetric",2,equipotence_symmetric),
  CHALLENGE("equipotence-transitive","Equipotence is transitive (X packs the first two sets)",2,equipotence_transitive),
  CHALLENGE("cardinality-characterization","Equal cardinalities characterize equipotence",2,cardinality_characterization),
  CHALLENGE("cardinality-empty","The empty set has cardinality zero",0,cardinality_empty),
  CHALLENGE("cardinality-injection","An injection implies cardinal inequality",2,cardinality_injection),
  CHALLENGE("natural-pigeonhole","A natural number cannot inject into a smaller ordinal",2,natural_pigeonhole),
  {"natural-cardinal","toNat always returns a cardinal",{"challenge.cardinals.natural-cardinal.v2",NULL,1,0,natural_cardinal,NULL}},
  {"natural-cardinality","The cardinality of toNat(X) is toNat(X)",{"challenge.cardinals.natural-cardinality.v2",NULL,1,0,natural_cardinality,NULL}},
  CHALLENGE("cardinality-singleton","A singleton has cardinality one",1,cardinality_singleton),
  CHALLENGE("finite-characterization","Finiteness means equipotence to a natural number",1,finite_characterization),
  CHALLENGE("finite-ordinal-cardinality","A finite ordinal equals its cardinality",1,finite_ordinal_cardinality),
  CHALLENGE("finite-choice-length","A finite set is first exhausted at its cardinality",1,finite_choice_length),
  CHALLENGE("finite-choice-enumeration","Choice enumeration below natCard is a bijection onto a finite set",1,finite_choice_enumeration),
  CHALLENGE("finite-invariant","Equipotence preserves finiteness",2,finite_invariant),
  CHALLENGE("finite-cardinality","Natural cardinality agrees with cardinality on finite sets",1,finite_cardinality),
  CHALLENGE("nat-cardinality-natural","Natural cardinality is always natural",1,nat_cardinality_natural),
  CHALLENGE("nat-cardinality-invariant","Equipotence preserves natural cardinality",2,nat_cardinality_invariant),
  CHALLENGE("finite-subset","Subsets of finite sets are finite",2,finite_subset),
  CHALLENGE("finite-powerset","The powerset of a finite set is finite",1,finite_powerset),
  CHALLENGE("finite-subset-cardinality","Finite inclusion implies cardinal inclusion",2,finite_subset_cardinality),
  CHALLENGE("finite-subset-split","A finite set splits into a subset and its complement",2,finite_subset_split),
  CHALLENGE("finite-empty","The empty set is finite",0,finite_empty),
  CHALLENGE("finite-singleton","Singletons are finite",1,finite_singleton),
  CHALLENGE("cycle-changes-parity","Closing a finite Boolean sequence makes its change parity even",2,cycle_changes_parity),
  CHALLENGE("cycle-changes-membership","Cyclic changes are the prefix changes plus the closing change",2,cycle_changes_membership),
  CHALLENGE("sequence-changes-closed","A finite sequence with equal rounded endpoints has even change parity",2,sequence_changes_closed),
  CHALLENGE("sequence-changes-parity","Adjacent Boolean differences telescope to the two endpoint values",2,sequence_changes_parity),
  CHALLENGE("sequence-changes-zero","An empty sequence prefix has no change indices",1,sequence_changes_zero),
  CHALLENGE("sequence-changes-bounds","Natural prefix changes are finite and exclude the next index",2,sequence_changes_bounds),
  CHALLENGE("sequence-changes-step","A natural prefix gains its final change index conditionally",2,sequence_changes_step),
  CHALLENGE("sequence-changes-membership","Sequence change indices are exactly the bounded adjacent Boolean differences",2,sequence_changes_membership),
  CHALLENGE("set-parity-empty","The empty set has even parity",1,set_parity_empty),
  CHALLENGE("set-parity-singleton","Singletons have odd parity",1,set_parity_singleton),
  CHALLENGE("set-parity-distinct-pair","A pair of distinct elements has even parity",2,set_parity_distinct_pair),
  CHALLENGE("set-parity-rounded","Set parity is a rounded Boolean",1,set_parity_rounded),
  CHALLENGE("set-parity-invariant","Equipotence preserves set parity",2,set_parity_invariant),
  CHALLENGE("finite-involution-even","A finite fixed-point-free involution has an even domain",1,finite_involution_even),
  CHALLENGE("finite-parity-disjoint-union","Parity of a disjoint finite union is exclusive-or of the parities",2,finite_parity_disjoint_union),
  CHALLENGE("symmetric-difference-membership","Symmetric-difference membership is exclusive-or",2,symmetric_difference_membership),
  CHALLENGE("finite-parity-symmetric-difference","Finite symmetric difference has exclusive-or parity",2,finite_parity_symmetric_difference),
  CHALLENGE("finite-parity-equality","Finite sets have equal parity exactly when their symmetric difference is even",2,finite_parity_equality),
  CHALLENGE("finite-parity-conditional-insert","Conditional insertion changes finite parity by the rounded condition",2,finite_parity_conditional_insert),
  CHALLENGE("finite-parity-insert","Adding a fresh element to a finite set toggles parity",2,finite_parity_insert),
  CHALLENGE("finite-difference-decrease","Losing an outside element while adding only inside elements decreases finite outside cardinality",2,finite_difference_decrease),
  CHALLENGE("finite-proper-subset-cardinality","A proper subset of a finite set has strictly smaller cardinality",2,finite_proper_subset_cardinality),
  CHALLENGE("finite-remove-cardinality","Removing a member strictly decreases finite cardinality",2,finite_remove_cardinality),
  CHALLENGE("finite-insert","Adjoining a fresh element increments finite cardinality",2,finite_insert),
  {"finite-induction","Induction by adjoining fresh elements to a finite set",{"challenge.cardinals.finite-induction.v1",NULL,1,1,finite_induction,NULL}},
  {"finite-union-closure","Empty and binary union closure extends to finite families",{"challenge.cardinals.finite-union-closure.v1",NULL,2,2,finite_union_closure,NULL}},
  CHALLENGE("equipotence-successor-split","A successor-sized set is a predecessor-sized set plus one fresh element",2,equipotence_successor_split),
  CHALLENGE("equipotence-insert","Extend a bijection by a fresh input/output pair",2,equipotence_insert),
  CHALLENGE("finite-upair","Unordered pairs are finite",2,finite_upair),
  CHALLENGE("finite-union","A binary union of finite sets is finite",2,finite_union),
  CHALLENGE("finite-disjoint-union","Disjoint finite union adds cardinalities",2,finite_disjoint_union),
  CHALLENGE("finite-uniform-union","A finite disjoint family of equal finite sizes has their product as union size",2,finite_uniform_union),
  CHALLENGE("finite-union-intersection-count","The sum of two finite cardinalities is the union plus the intersection",2,finite_union_intersection_count),
  CHALLENGE("equipotence-product-row","A Cartesian row is equipotent to its second factor",2,product_row_equivalence),
  {"finite-image","The image of a finite set is finite",{"challenge.cardinals.finite-image.v1",NULL,2,2,finite_image,NULL}},
  {"finite-image-section","A finite subset of an image has a finite set of preimage witnesses",{"challenge.cardinals.finite-image-section.v1",NULL,2,2,finite_image_section,NULL}},
  CHALLENGE("finite-product","Finite products are finite and multiply cardinalities",2,finite_product),
  CHALLENGE("nat-cardinality-product","Natural cardinality turns Cartesian product into integer multiplication",2,nat_cardinality_product),
};
const DefinitionChallenge *cardinal_challenges(size_t *n) {
  *n=sizeof(challenges)/sizeof(*challenges);return challenges;
}
const DefinitionChallenge *cardinal_challenge(const char *name) {
  for(size_t i=0;i<sizeof(challenges)/sizeof(*challenges);++i)
    if(!strcmp(name,challenges[i].name))return challenges+i;
  return NULL;
}
