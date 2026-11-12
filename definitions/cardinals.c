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
static Symbol finite_subset_cardinality(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),card=require_cardinality(s);
  return E(IMP(AND(U(finite,R(Y)),A(o.subset,R(X),R(Y))),A(o.subset,U(card,R(X)),U(card,R(Y)))));
}
static Symbol finite_disjoint_union(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),card=require_cardinality(s),add=require_integer_add(s);
  Symbol un=definition_symbol(s,"set.Union2"),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *joined=A(un,R(X),R(Y));
  return E(IMP(AND(U(finite,R(X)),AND(U(finite,R(Y)),A(disjoint,R(X),R(Y)))),
    AND(U(finite,joined),EQ(U(card,joined),A(add,U(card,R(X)),U(card,R(Y)))))));
}
static Symbol finite_insert(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),card=require_cardinality(s),succ=require_successor(s);
  Symbol un=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *joined=A(un,R(X),U(single,R(Y)));
  return E(IMP(AND(U(finite,R(X)),NOT(IN(R(Y),R(X)))),AND(U(finite,joined),EQ(U(card,joined),U(succ,U(card,R(X)))))));
}
static Symbol finite_induction(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),keep=require_ctx_keep(s);
  Symbol let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail"),round=definition_symbol(s,"ite.RoundBool");
  Symbol un=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *a=U(o.p0,B),*x=U(o.p1,B),*body=A(comp,R(X),U(keep,R(tail)));
  const DefinitionExpr *step=AI(NOT(IN(x,a)),IMP(U(round,A(let,a,body)),U(round,A(let,A(un,a,U(single,x)),body))));
  return E(IMP(AND(U(round,A(let,R(o.empty),R(X))),step),AI(U(finite,B),R(X))));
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
static const DefinitionChallenge challenges[]={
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
  CHALLENGE("finite-invariant","Equipotence preserves finiteness",2,finite_invariant),
  CHALLENGE("finite-cardinality","Natural cardinality agrees with cardinality on finite sets",1,finite_cardinality),
  CHALLENGE("nat-cardinality-natural","Natural cardinality is always natural",1,nat_cardinality_natural),
  CHALLENGE("nat-cardinality-invariant","Equipotence preserves natural cardinality",2,nat_cardinality_invariant),
  CHALLENGE("finite-subset","Subsets of finite sets are finite",2,finite_subset),
  CHALLENGE("finite-subset-cardinality","Finite inclusion implies cardinal inclusion",2,finite_subset_cardinality),
  CHALLENGE("finite-empty","The empty set is finite",0,finite_empty),
  CHALLENGE("finite-singleton","Singletons are finite",1,finite_singleton),
  CHALLENGE("finite-insert","Adjoining a fresh element increments finite cardinality",2,finite_insert),
  {"finite-induction","Induction by adjoining fresh elements to a finite set",{"challenge.cardinals.finite-induction.v1",NULL,1,1,finite_induction,NULL}},
  CHALLENGE("equipotence-successor-split","A successor-sized set is a predecessor-sized set plus one fresh element",2,equipotence_successor_split),
  CHALLENGE("equipotence-insert","Extend a bijection by a fresh input/output pair",2,equipotence_insert),
  CHALLENGE("finite-disjoint-union","Disjoint finite union adds cardinalities",2,finite_disjoint_union),
  CHALLENGE("equipotence-product-row","A Cartesian row is equipotent to its second factor",2,product_row_equivalence),
  {"finite-image","The image of a finite set is finite",{"challenge.cardinals.finite-image.v1",NULL,2,2,finite_image,NULL}},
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
