#include <stdlib.h>
#include <string.h>
#include "universes.h"
#include "set-theory.h"
#include "cardinals.h"
#include "functions.h"
#include "numerals.h"
#include "arithmetic.h"
#include "ranks.h"

UniverseDomain definition_universe_domain(DefinitionState *s) {
  Symbol base=definition_symbol(s,"universe.IsUnivBase"),zero=definition_symbol(s,"bool.False"),one=definition_symbol(s,"bool.True");
  Symbol in=definition_symbol(s,"set.In"),or=definition_symbol(s,"bool.Or"),eq=definition_symbol(s,"eq.Eq"),raw=definition_symbol(s,"universe.RawUniv");
  ThmBody h;definitions_require(definition_body(s,base,&h),"universe base definition");
  UniverseDomain result={0};
  if(h.f==X && h.x==one && h.y==one){result.kind=UNIVERSE_ALL;return result;}
  if(h.f==or) {
    ThmBody a,b,c;
    definitions_require(definition_body(s,h.x,&a) && a.f==eq && a.x==X && a.y==zero && definition_body(s,h.y,&b) && b.f==in && b.x==X && definition_body(s,b.y,&c) && c.f==raw && c.x==zero && c.y==zero,"omega universe base definition");
    result.kind=UNIVERSE_OMEGA;return result;
  }
  definitions_require(h.f==in && h.x==X,"finite universe base definition");
  result.kind=UNIVERSE_FINITE;result.base=h.y;
  Symbol d0=definition_symbol(s,"universe.UBD0"),d1=definition_symbol(s,"universe.UBD1"),node=h.y;
  size_t capacity=0;
  while(node!=zero) {
    definitions_require(definition_body(s,node,&h) && (h.f==d0 || h.f==d1) && h.x==h.y && h.x<node,"binary universe base constructor");
    if(result.bit_count==capacity){capacity=capacity?capacity*2:32;definitions_require(capacity>result.bit_count,"universe bit capacity");unsigned char *p=realloc(result.bits,capacity);definitions_require(p!=NULL,"universe bit allocation");result.bits=p;}
    result.bits[result.bit_count++]=h.f==d1;node=h.x;
  }
  for(size_t i=0;i<result.bit_count/2;++i){unsigned char t=result.bits[i];result.bits[i]=result.bits[result.bit_count-1-i];result.bits[result.bit_count-1-i]=t;}
  /* Base ten, little endian digits. At most one decimal digit per bit. */
  definitions_require(result.bit_count<=SIZE_MAX-2,"universe decimal capacity");
  unsigned char *digits=calloc(result.bit_count+1,1);definitions_require(digits!=NULL,"universe decimal allocation");size_t used=1;
  for(size_t i=0;i<result.bit_count;++i){unsigned carry=result.bits[i];for(size_t j=0;j<used;++j){unsigned v=2*digits[j]+carry;digits[j]=v%10;carry=v/10;}if(carry)digits[used++]=carry;}
  result.decimal=malloc(used+1);definitions_require(result.decimal!=NULL,"universe decimal string");
  for(size_t i=0;i<used;++i)result.decimal[i]='0'+digits[used-i-1];
  result.decimal[used]=0;free(digits);return result;
}
void definition_universe_domain_free(UniverseDomain *d){free(d->bits);free(d->decimal);memset(d,0,sizeof(*d));}

#define R(s) (&(DefinitionExpr){(s),NULL,NULL})
#define A(f,x,y) (&(DefinitionExpr){(f),(x),(y)})
#define U(f,x) (&(DefinitionExpr){(f),(x),NULL})
#define E(x) definition_expression(s,x)
#define B R(o.bvar)
#define L(x) U(o.lift,x)
#define IN(x,y) A(o.in,x,y)
#define EQ(x,y) A(o.eq,x,y)
#define AND(x,y) A(o.and,x,y)
#define NOT(x) U(o.not,x)
#define IMP(x,y) A(o.impl,x,y)
#define EA(x,y) A(o.exists_and,x,y)
#define AI(x,y) A(o.all_impl,x,y)
typedef struct {Symbol bvar,lift,in,eq,and,not,impl,exists_and,all_impl,exists,ite,pair,p1,zero,raw,base;} Operations;
static Operations ops(DefinitionState *s) {
#define S(k) definition_symbol(s,k)
  return (Operations){S("context.Bvar0"),S("context.Lift"),S("set.In"),S("eq.Eq"),S("bool.And"),S("bool.Not"),S("bool.Impl"),S("quant.ExistsAnd"),S("quant.AllImpl"),S("quant.Exists"),S("ite.Ite"),S("bool.Pair"),S("bool.P1"),S("bool.False"),S("universe.RawUniv"),S("universe.IsUnivBase")};
#undef S
}
void definition_require_universe(DefinitionState *s) {
  UniverseDomain d=definition_universe_domain(s);
  bool available=d.kind!=UNIVERSE_FINITE || strcmp(d.decimal,"0")!=0;
  definition_universe_domain_free(&d);
  definitions_require(available,"univ(0) requires at least one universe; this foundation has zero universes");
}
Symbol definition_universe_zero(DefinitionState *s) {
  definition_require_universe(s);
  Symbol index=require_universe_index(s),zero=definition_symbol(s,"bool.False");
  return definition_unary(s,index,zero);
}
Symbol definition_universe_one(DefinitionState *s) {
  UniverseDomain d=definition_universe_domain(s);
  bool available=d.kind!=UNIVERSE_FINITE || d.bit_count>=2;
  definition_universe_domain_free(&d);
  definitions_require(available,"univ(1) requires at least two universes");
  Symbol index=require_universe_index(s),one=definition_symbol(s,"bool.True");
  return definition_unary(s,index,one);
}
static void require_all_universes(DefinitionState *s) {
  UniverseDomain d=definition_universe_domain(s);bool all=d.kind==UNIVERSE_ALL;definition_universe_domain_free(&d);
  definitions_require(all,"this universe challenge requires the V universe configuration");
}
static Symbol count(DefinitionState *s) {
  UniverseDomain d=definition_universe_domain(s);definitions_require(d.kind==UNIVERSE_FINITE,"universe count requires a finite base");
  Symbol result=definition_numeral(s,d.decimal);definition_universe_domain_free(&d);
  /* Keep a named alias even when the numeral is a checker role (0 or 1). */
  return definition_fresh(s,X,result,result);
}
static Symbol selected_set(DefinitionState *s) {
  UniverseDomain d=definition_universe_domain(s);
  definitions_require(d.kind==UNIVERSE_FINITE,"selected universe set requires finite base");
  Symbol base=d.base;definition_universe_domain_free(&d);
  Operations o=ops(s);Symbol image=definition_symbol(s,"set.Image");
  return E(A(image,R(base),U(o.raw,B)));
}
static Symbol selected(DefinitionState *s) {
  Operations o=ops(s);return E(EA(U(o.base,B),EQ(U(o.raw,B),L(R(X)))));
}
static Symbol next(DefinitionState *s) {
  Operations o=ops(s);Symbol selected=require_selected_universe(s),image=require_function_image(s),minimum=require_membership_minimum(s);
  const DefinitionExpr *p=AND(U(selected,B),NOT(IN(B,L(U(image,R(X))))));
  return E(A(o.ite,U(o.exists,p),A(o.pair,U(minimum,p),R(o.zero))));
}
static Symbol build_index(DefinitionState *s) {
  Operations o=ops(s);Symbol recursion=require_membership_recursion(s),next=require_universe_next(s);
  return E(A(recursion,R(X),U(next,U(o.p1,B))));
}
static Symbol index_graph(DefinitionState *s) {
  Operations o=ops(s);Symbol graph=require_function_graph(s),index=require_universe_index(s);
  return E(A(graph,R(X),U(index,B)));
}
static Symbol defined(DefinitionState *s) {
  Symbol ord=require_ordinal(s),selected=require_selected_universe(s),index=require_universe_index(s);Operations o=ops(s);
  return E(AND(U(ord,R(X)),U(selected,U(index,R(X)))));
}
#define GET(fn,name,arity,build) Symbol fn(DefinitionState *s){static const DefinitionRecipe r={"definition.universes." name ".v1",name,arity,0,build,NULL};return definition_require(s,&r);}
GET(require_universe_count,"universeCount",0,count)
GET(require_selected_universe_set,"selectedUniverseSet",0,selected_set)
GET(require_selected_universe,"selectedUniverse",1,selected)
GET(require_universe_next,"univNext",1,next)
GET(require_universe_index,"univ",1,build_index)
GET(require_universe_index_graph,"univGraph",1,index_graph)
GET(require_universe_index_defined,"univDefined",1,defined)
static Symbol recursion_law(DefinitionState *s) {
  Operations o=ops(s);Symbol index=require_universe_index(s),next=require_universe_next(s),graph=require_universe_index_graph(s);
  return E(EQ(U(index,R(X)),U(next,U(graph,R(X)))));
}
static Symbol zero_nonempty(DefinitionState *s) {
  Operations o=ops(s);Symbol u=definition_universe_zero(s);
  return E(NOT(EQ(R(u),R(o.zero))));
}
static Symbol one_defined(DefinitionState *s) {
  (void)definition_universe_one(s);Operations o=ops(s);(void)o;
  Symbol defined=require_universe_index_defined(s),one=definition_symbol(s,"bool.True");
  return E(U(defined,R(one)));
}
static Symbol selected_nonempty(DefinitionState *s) {
  Operations o=ops(s);Symbol selected=require_selected_universe(s);
  return E(IMP(U(selected,R(X)),NOT(EQ(R(X),R(o.zero)))));
}
static Symbol index_selected(DefinitionState *s) {
  Operations o=ops(s);Symbol index=require_universe_index(s),selected=require_selected_universe(s);
  Symbol or=definition_symbol(s,"bool.Or");
  return E(A(or,U(selected,U(index,R(X))),EQ(U(index,R(X)),R(o.zero))));
}
static Symbol selected_linearity(DefinitionState *s) {
  Operations o=ops(s);Symbol selected=require_selected_universe(s),or=definition_symbol(s,"bool.Or");
  return E(IMP(AND(U(selected,R(X)),U(selected,R(Y))),A(or,EQ(R(X),R(Y)),A(or,IN(R(X),R(Y)),IN(R(Y),R(X))))));
}
static Symbol next_selected(DefinitionState *s) {
  Operations o=ops(s);Symbol next=require_universe_next(s),selected=require_selected_universe(s),or=definition_symbol(s,"bool.Or");
  return E(A(or,U(selected,U(next,R(X))),EQ(U(next,R(X)),R(o.zero))));
}
static Symbol next_specification(DefinitionState *s) {
  Operations o=ops(s);Symbol next=require_universe_next(s),selected=require_selected_universe(s),image=require_function_image(s);
  const DefinitionExpr *used=U(image,R(X)),*value=U(next,R(X));
  const DefinitionExpr *available=U(o.exists,AND(U(selected,B),NOT(IN(B,L(used)))));
  return E(IMP(available,AND(U(selected,value),AND(NOT(IN(value,used)),AI(IN(B,L(value)),IMP(U(selected,B),IN(B,L(used))))))));
}
static Symbol raw_image_cardinality(DefinitionState *s) {
  Operations o=ops(s);Symbol image=definition_symbol(s,"set.Image"),card=require_cardinality(s);
  return E(IMP(AI(IN(B,L(R(X))),U(o.base,B)),EQ(U(card,A(image,R(X),U(o.raw,B))),U(card,R(X)))));
}
static Symbol selected_set_membership(DefinitionState *s) {
  Operations o=ops(s);Symbol selected=require_selected_universe(s),set=require_selected_universe_set(s);
  return E(EQ(U(selected,R(X)),IN(R(X),R(set))));
}
static Symbol selected_set_cardinality(DefinitionState *s) {
  Operations o=ops(s);Symbol set=require_selected_universe_set(s),card=require_cardinality(s),count=require_universe_count(s);
  return E(EQ(U(card,R(set)),R(count)));
}
static Symbol next_availability(DefinitionState *s) {
  Operations o=ops(s);Symbol next=require_universe_next(s),selected=require_selected_universe(s),image=require_function_image(s);
  const DefinitionExpr *available=U(o.exists,AND(U(selected,B),NOT(IN(B,L(U(image,R(X)))))));
  return E(EQ(available,NOT(EQ(U(next,R(X)),R(o.zero)))));
}
static Symbol index_nonempty(DefinitionState *s) {
  Operations o=ops(s);Symbol defined=require_universe_index_defined(s),index=require_universe_index(s);
  return E(IMP(U(defined,R(X)),NOT(EQ(U(index,R(X)),R(o.zero)))));
}
static Symbol index_order(DefinitionState *s) {
  Operations o=ops(s);Symbol defined=require_universe_index_defined(s),index=require_universe_index(s);
  return E(IMP(AND(U(defined,R(Y)),IN(R(X),R(Y))),AND(U(defined,R(X)),IN(U(index,R(X)),U(index,R(Y))))));
}
static Symbol index_injective(DefinitionState *s) {
  Operations o=ops(s);Symbol defined=require_universe_index_defined(s),index=require_universe_index(s);
  return E(IMP(AND(U(defined,R(X)),U(defined,R(Y))),IMP(EQ(U(index,R(X)),U(index,R(Y))),EQ(R(X),R(Y)))));
}
static Symbol index_graph_injective(DefinitionState *s) {
  Operations o=ops(s);Symbol defined=require_universe_index_defined(s),graph=require_universe_index_graph(s),injective=require_injective_function(s);
  return E(IMP(AI(IN(B,L(R(X))),U(defined,B)),U(injective,U(graph,R(X)))));
}
static Symbol index_graph_cardinality(DefinitionState *s) {
  Operations o=ops(s);Symbol defined=require_universe_index_defined(s),graph=require_universe_index_graph(s),image=require_function_image(s),card=require_cardinality(s);
  return E(IMP(AI(IN(B,L(R(X))),U(defined,B)),EQ(U(card,U(image,U(graph,R(X)))),U(card,R(X)))));
}
static Symbol index_exhaustion_bound(DefinitionState *s) {
  Operations o=ops(s);Symbol defined=require_universe_index_defined(s),selected=require_selected_universe(s),index=require_universe_index(s),nat=require_natural(s),card=require_cardinality(s),subset=definition_symbol(s,"set.Subset");
  return E(IMP(AND(AND(U(nat,R(X)),AI(IN(B,L(R(X))),U(defined,B))),AND(EQ(U(index,R(X)),R(o.zero)),AI(IN(B,L(R(Y))),U(selected,B)))),A(subset,U(card,R(Y)),R(X))));
}
static Symbol index_prefix_cardinality(DefinitionState *s) {
  Operations o=ops(s);Symbol defined=require_universe_index_defined(s),graph=require_universe_index_graph(s),image=require_function_image(s),card=require_cardinality(s);
  return E(IMP(U(defined,R(X)),EQ(U(card,U(image,U(graph,R(X)))),U(card,R(X)))));
}
static Symbol index_exhaustion(DefinitionState *s) {
  Operations o=ops(s);Symbol index=require_universe_index(s),selected=require_selected_universe(s),graph=require_universe_index_graph(s),image=require_function_image(s);
  return E(IMP(EQ(U(index,R(X)),R(o.zero)),AI(U(selected,B),IN(B,L(U(image,U(graph,R(X))))))));
}
static Symbol index_contains_ordinal(DefinitionState *s) {
  require_all_universes(s);Operations o=ops(s);Symbol ord=require_ordinal(s),index=require_universe_index(s),subset=definition_symbol(s,"set.Subset");
  return E(IMP(U(ord,R(X)),A(subset,R(X),U(index,R(X)))));
}
static Symbol index_rank_cover(DefinitionState *s) {
  require_all_universes(s);Operations o=ops(s);Symbol rank=require_rank(s),succ=require_successor(s),index=require_universe_index(s);
  return E(IN(R(X),U(index,U(succ,U(rank,R(X))))));
}
static Symbol index_domain(DefinitionState *s) {
  Operations o=ops(s);Symbol defined=require_universe_index_defined(s);UniverseDomain d=definition_universe_domain(s);UniverseDomainKind kind=d.kind;definition_universe_domain_free(&d);
  if(kind==UNIVERSE_FINITE){Symbol n=require_universe_count(s);return E(EQ(U(defined,R(X)),IN(R(X),R(n))));}
  Symbol predicate=kind==UNIVERSE_OMEGA?require_natural(s):require_ordinal(s);
  return E(IMP(U(predicate,R(X)),U(defined,R(X))));
}
static Symbol digit_cardinality(DefinitionState *s,bool odd) {
  Operations o=ops(s);Symbol digit=definition_symbol(s,odd?"universe.UBD1":"universe.UBD0"),card=require_cardinality(s),finite=require_finite(s),mul=require_integer_mul(s),two=definition_symbol(s,"set.Two"),add=require_integer_add(s),one=definition_symbol(s,"bool.True");
  const DefinitionExpr *value=U(digit,R(X)),*size=A(mul,R(two),U(card,R(X)));
  const DefinitionExpr *next_size=A(add,size,R(one));
  size=odd?next_size:size;
  return E(IMP(U(finite,R(X)),AND(U(finite,value),EQ(U(card,value),size))));
}
static Symbol zero_digit(DefinitionState *s){return digit_cardinality(s,false);}
static Symbol one_digit(DefinitionState *s){return digit_cardinality(s,true);}
static Symbol base_cardinality(DefinitionState *s) {
  Operations o=ops(s);UniverseDomain d=definition_universe_domain(s);definitions_require(d.kind==UNIVERSE_FINITE,"finite universe base cardinality");Symbol base=d.base;definition_universe_domain_free(&d);
  Symbol n=require_universe_count(s),card=require_cardinality(s),finite=require_finite(s);
  return E(AND(U(finite,R(base)),EQ(U(card,R(base)),R(n))));
}
static Symbol universe_closure(DefinitionState *s,unsigned kind) {
  Operations o=ops(s);Symbol univ=require_universe_index(s),p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
  const DefinitionExpr *u=U(univ,R(kind?Y:X));
  if(!kind){Symbol trans=definition_symbol(s,"set.IsTransitiveSet");return E(U(trans,u));}
  if(kind==3){Symbol power=definition_symbol(s,"set.Powerset");return E(IMP(IN(R(X),u),IN(U(power,R(X)),u)));}
  const DefinitionExpr *a=R(p0),*b=R(p1);
  if(kind==4 || kind==5){Symbol iunion=definition_symbol(s,kind==4?"set.Iunion":"set.Image");return E(IMP(AND(IN(a,u),AI(IN(B,L(a)),IN(b,L(u)))),IN(A(iunion,a,b),u)));}
  Symbol pair=definition_symbol(s,kind==1?"bool.Pair":"set.Upair");
  return E(IMP(AND(IN(a,u),IN(b,u)),IN(A(pair,a,b),u)));
}
static Symbol index_transitive(DefinitionState *s){return universe_closure(s,0);}
static Symbol index_pair(DefinitionState *s){return universe_closure(s,1);}
static Symbol index_upair(DefinitionState *s){return universe_closure(s,2);}
static Symbol index_powerset(DefinitionState *s){return universe_closure(s,3);}
static Symbol index_iunion(DefinitionState *s){return universe_closure(s,4);}
static Symbol index_image(DefinitionState *s){return universe_closure(s,5);}
static Symbol index_subset(DefinitionState *s) {
  Operations o=ops(s);Symbol u=require_universe_index(s),sub=definition_symbol(s,"set.Subset");
  const DefinitionExpr *a=U(definition_symbol(s,"bool.P0"),R(X)),*b=U(definition_symbol(s,"bool.P1"),R(X)),*v=U(u,R(Y));
  return E(IMP(AND(IN(b,v),A(sub,a,b)),IN(a,v)));
}
static Symbol index_bigunion(DefinitionState *s) {
  Operations o=ops(s);Symbol u=require_universe_index(s),big=definition_symbol(s,"set.Bigunion");
  return E(IMP(IN(R(X),U(u,R(Y))),IN(U(big,R(X)),U(u,R(Y)))));
}
static Symbol index_union(DefinitionState *s) {
  Operations o=ops(s);Symbol u=require_universe_index(s),op=definition_symbol(s,"set.Union2");
  const DefinitionExpr *a=U(definition_symbol(s,"bool.P0"),R(X)),*b=U(definition_symbol(s,"bool.P1"),R(X)),*v=U(u,R(Y));
  return E(IMP(AND(IN(a,v),IN(b,v)),IN(A(op,a,b),v)));
}
static Symbol index_context(DefinitionState *s){
  Operations o=ops(s);Symbol univ=require_universe_index(s),comp=definition_symbol(s,"context.Comp");
  return E(EQ(A(comp,U(univ,R(X)),R(Y)),U(univ,A(comp,R(X),R(Y)))));
}
#define C(n,desc,a,build) {n,desc,{"challenge.universes." n ".v1",NULL,a,0,build,NULL}}
static const DefinitionChallenge challenges[]={
 C("univ-transitive","Every indexed universe is transitive, including empty values",1,index_transitive),
 C("univ-pair","Indexed universes are closed under logical pairing",2,index_pair),
 C("univ-upair","Indexed universes are closed under unordered pairing",2,index_upair),
 C("univ-powerset","Indexed universes are closed under powerset",2,index_powerset),
 C("univ-iunion","Indexed universes are closed under indexed union",2,index_iunion),
 C("univ-subset","A universe contains every subset of each of its members",2,index_subset),
 C("univ-bigunion","Indexed universes are closed under union",2,index_bigunion),
 C("univ-union2","Indexed universes are closed under binary union",2,index_union),
 C("univ-image","Indexed universes contain images whose values belong to them",2,index_image),
 C("univ-context","Indexed universes transport through context composition",2,index_context),
 C("ubd0-cardinality","A binary zero doubles finite cardinality",1,zero_digit),
 {"ubd1-cardinality","A binary one doubles finite cardinality and adds one",{"challenge.universes.ubd1-cardinality.v2",NULL,1,0,one_digit,NULL}},
 C("raw-universe-image-cardinality","rawUniv preserves cardinality on sets of base indices",1,raw_image_cardinality),
 C("selected-set-membership","The finite selected class is represented by selectedUniverseSet",1,selected_set_membership),
 C("selected-set-cardinality","The selected universe set has the configured finite cardinality",0,selected_set_cardinality),
 C("selected-linearity","Selected universes are equal or membership-comparable",2,selected_linearity),
 C("univ-one-defined","Index one is valid when at least two universes are available",0,one_defined),
 C("univ-zero-nonempty","The first universe exists in a positive configuration",0,zero_nonempty),
 C("selected-nonempty","Selected universes are nonempty",1,selected_nonempty),
 C("univ-recursion","Indexing chooses the next unused selected universe",1,recursion_law),
 C("univ-next-specification","An available next universe is fresh and membership-minimal",1,next_specification),
 C("univ-next-availability","The next universe is nonempty exactly when a candidate remains",1,next_availability),
 C("univ-next-selected","The enumeration step returns a selected universe or empty",1,next_selected),
 C("univ-selected","Each value is selected or the empty exhaustion marker",1,index_selected),
 C("univ-nonempty","A defined index has a nonempty universe",1,index_nonempty),
 C("univ-order","Defined ordinal indices give strictly increasing universes",2,index_order),
 C("univ-injective","Valid universe indices with equal values are equal",2,index_injective),
 C("univ-graph-injective","The enumeration graph is injective on any set of valid indices",1,index_graph_injective),
 C("univ-graph-cardinality","A set of valid indices is equipotent to its enumerated image",1,index_graph_cardinality),
 C("univ-exhaustion-bound","Natural exhaustion bounds the cardinality of every selected subcollection",2,index_exhaustion_bound),
 C("univ-prefix-cardinality","The previously enumerated universes have the cardinality of a valid index",1,index_prefix_cardinality),
 C("univ-exhaustion","An empty enumeration value means all selected universes were used",1,index_exhaustion),
 C("univ-ordinal-subset","Every ordinal is a subset of its indexed universe (V)",1,index_contains_ordinal),
 C("univ-rank-cover","Every set belongs to the universe indexed by its rank successor (V)",1,index_rank_cover),
 C("univ-domain","Finite exact domain, or the guaranteed natural/ordinal domain",1,index_domain),
 C("universe-base-cardinality","Binary-encoded finite base has the decoded numeral cardinality",0,base_cardinality),
};
const DefinitionChallenge *universe_challenges(size_t *n){*n=sizeof(challenges)/sizeof(*challenges);return challenges;}
const DefinitionChallenge *universe_challenge(const char *name){size_t n;universe_challenges(&n);for(size_t i=0;i<n;++i)if(!strcmp(name,challenges[i].name))return challenges+i;return NULL;}
