#include <string.h>
#include "ranks.h"
#include "set-theory.h"
#include "auxiliary.h"
#define R(s) (&(DefinitionExpr){(s),NULL,NULL})
#define A(f,x,y) (&(DefinitionExpr){(f),(x),(y)})
#define U(f,x) (&(DefinitionExpr){(f),(x),NULL})
#define B R(o.bvar)
#define L(x) U(o.lift,x)
#define EQ(x,y) A(o.eq,x,y)
#define IN(x,y) A(o.in,x,y)
#define AND(x,y) A(o.and,x,y)
#define IMP(x,y) A(o.impl,x,y)
#define AI(x,y) A(o.all_impl,x,y)
#define E(x) definition_expression(s,x)
typedef struct {Symbol bvar,lift,p1,image,bigunion,powerset,eq,in,and,or,impl,all_impl,empty;} Operations;
static Operations ops(DefinitionState *s) {
#define S(k) definition_symbol(s,k)
  return (Operations){S("context.Bvar0"),S("context.Lift"),S("bool.P1"),S("set.Image"),S("set.Bigunion"),S("set.Powerset"),S("eq.Eq"),S("set.In"),S("bool.And"),S("bool.Or"),S("bool.Impl"),S("quant.AllImpl"),S("bool.False")};
#undef S
}
static Symbol rank_step(DefinitionState *s) {
  Operations o=ops(s);Symbol succ=require_successor(s);
  return E(U(o.bigunion,A(o.image,R(X),U(succ,U(o.p1,B)))));
}
static Symbol hierarchy_step(DefinitionState *s) {
  Operations o=ops(s);
  return E(U(o.bigunion,A(o.image,R(X),U(o.powerset,U(o.p1,B)))));
}
static Symbol rank(DefinitionState *s) {
  Operations o=ops(s);Symbol rec=require_membership_recursion(s),step=require_rank_step(s);
  return E(A(rec,R(X),U(step,U(o.p1,B))));
}
static Symbol hierarchy(DefinitionState *s) {
  Operations o=ops(s);Symbol rec=require_membership_recursion(s),step=require_hierarchy_step(s);
  return E(A(rec,R(X),U(step,U(o.p1,B))));
}
static Symbol ordinal_part(DefinitionState *s) {
  Operations o=ops(s);Symbol select=require_select(s),ordinal=require_ordinal(s);
  return E(A(select,R(X),U(ordinal,B)));
}
static Symbol universe_height(DefinitionState *s) {
  Symbol part=require_ordinal_part(s),raw=definition_symbol(s,"universe.RawUniv");
  return E(U(part,U(raw,R(X))));
}
#define GETTER(fn,name,build) \
Symbol fn(DefinitionState *s) { \
  static const DefinitionRecipe r={"definition.ranks." name ".v1",name,1,0,build,NULL}; \
  return definition_require(s,&r); \
}
GETTER(require_rank_step,"rankStep",rank_step)
GETTER(require_rank,"rank",rank)
GETTER(require_hierarchy_step,"hierarchyStep",hierarchy_step)
GETTER(require_hierarchy,"hierarchy",hierarchy)
GETTER(require_ordinal_part,"ordinalPart",ordinal_part)
GETTER(require_universe_height,"universeHeight",universe_height)
static Symbol rank_recursion(DefinitionState *s) {
  Operations o=ops(s);Symbol r=require_rank(s),succ=require_successor(s);
  return E(EQ(U(r,R(X)),U(o.bigunion,A(o.image,R(X),U(succ,U(r,B))))));
}
static Symbol hierarchy_recursion(DefinitionState *s) {
  Operations o=ops(s);Symbol h=require_hierarchy(s);
  return E(EQ(U(h,R(X)),U(o.bigunion,A(o.image,R(X),U(o.powerset,U(h,B))))));
}
static Symbol rank_ordinal(DefinitionState *s) {
  Symbol r=require_rank(s),ord=require_ordinal(s);return E(U(ord,U(r,R(X))));
}
static Symbol rank_empty(DefinitionState *s) {
  Operations o=ops(s);Symbol r=require_rank(s);return E(EQ(U(r,R(o.empty)),R(o.empty)));
}
static Symbol hierarchy_empty(DefinitionState *s) {
  Operations o=ops(s);Symbol h=require_hierarchy(s);return E(EQ(U(h,R(o.empty)),R(o.empty)));
}
static Symbol rank_bound(DefinitionState *s) {
  Operations o=ops(s);Symbol r=require_rank(s),ord=require_ordinal(s),subset=definition_symbol(s,"set.Subset");
  return E(IMP(U(ord,R(Y)),EQ(A(subset,U(r,R(X)),R(Y)),AI(IN(B,L(R(X))),IN(U(r,B),L(R(Y)))))));
}
static Symbol rank_member(DefinitionState *s) {
  Operations o=ops(s);Symbol r=require_rank(s);return E(IMP(IN(R(X),R(Y)),IN(U(r,R(X)),U(r,R(Y)))));
}
static Symbol part_ordinal(DefinitionState *s) {
  Operations o=ops(s);Symbol part=require_ordinal_part(s),ord=require_ordinal(s),trans=definition_symbol(s,"set.IsTransitiveSet");
  return E(IMP(U(trans,R(X)),U(ord,U(part,R(X)))));
}
static Symbol height_ordinal(DefinitionState *s) {
  Symbol h=require_universe_height(s),ord=require_ordinal(s);return E(U(ord,U(h,R(X))));
}
static Symbol hierarchy_membership(DefinitionState *s) {
  Operations o=ops(s);Symbol r=require_rank(s),h=require_hierarchy(s),ord=require_ordinal(s);
  return E(IMP(U(ord,R(Y)),EQ(IN(R(X),U(h,R(Y))),IN(U(r,R(X)),R(Y)))));
}
static Symbol universe_rank(DefinitionState *s) {
  Operations o=ops(s);Symbol r=require_rank(s),raw=definition_symbol(s,"universe.RawUniv");
  return E(IMP(IN(R(X),U(raw,R(Y))),IN(U(r,R(X)),U(raw,R(Y)))));
}
static Symbol universe_rank_membership(DefinitionState *s) {
  Operations o=ops(s);Symbol r=require_rank(s),raw=definition_symbol(s,"universe.RawUniv");
  return E(EQ(IN(R(X),U(raw,R(Y))),IN(U(r,R(X)),U(raw,R(Y)))));
}
static Symbol universe_hierarchy(DefinitionState *s) {
  Operations o=ops(s);Symbol h=require_hierarchy(s),raw=definition_symbol(s,"universe.RawUniv");
  return E(IMP(IN(R(X),U(raw,R(Y))),IN(U(h,R(X)),U(raw,R(Y)))));
}
static Symbol universe_characterization(DefinitionState *s) {
  Operations o=ops(s);Symbol h=require_universe_height(s),v=require_hierarchy(s),raw=definition_symbol(s,"universe.RawUniv");
  return E(EQ(U(raw,R(X)),U(v,U(h,R(X)))));
}
static Symbol universe_naturals(DefinitionState *s) {
  Operations o=ops(s);Symbol raw=definition_symbol(s,"universe.RawUniv"),nat=require_natural(s),zero=definition_symbol(s,"bool.False"),not_=definition_symbol(s,"bool.Not");
  return E(IMP(AND(U(nat,R(X)),U(not_,EQ(U(raw,R(Y)),R(zero)))),IN(R(X),U(raw,R(Y)))));
}
static Symbol universe_linearity(DefinitionState *s) {
  Operations o=ops(s);Symbol raw=definition_symbol(s,"universe.RawUniv");
  const DefinitionExpr *a=U(raw,R(X)),*b=U(raw,R(Y));
  return E(A(o.or,EQ(a,b),A(o.or,IN(a,b),IN(b,a))));
}
#define C(name,description,arity,build) {name,description,{"challenge.ranks." name ".v1",NULL,arity,0,build,NULL}}
static const DefinitionChallenge challenges[]={
  C("ordinal-part","Ordinals in a transitive set form an ordinal",1,part_ordinal),
  C("rank-recursion","Rank is the union of successors of member ranks",1,rank_recursion),
  C("rank-empty","The empty set has rank zero",0,rank_empty),
  C("rank-ordinal","Every set has ordinal rank",1,rank_ordinal),
  C("rank-bound","An ordinal bounds rank exactly when it contains all member ranks",2,rank_bound),
  C("rank-member","Membership strictly increases rank",2,rank_member),
  C("hierarchy-recursion","Hierarchy is the union of powersets of earlier values",1,hierarchy_recursion),
  C("hierarchy-empty","The hierarchy starts at the empty set",0,hierarchy_empty),
  C("hierarchy-membership","Hierarchy membership is characterized by rank",2,hierarchy_membership),
  C("universe-naturals","Every nonempty raw universe contains all natural numbers",2,universe_naturals),
  C("universe-height","The ordinal height of every raw universe is an ordinal",1,height_ordinal),
  C("universe-rank-membership","Membership in a raw universe is equivalent to membership of the rank",2,universe_rank_membership),
  C("universe-rank","Raw universes contain the ranks of their members",2,universe_rank),
  C("universe-hierarchy","Raw universes contain the hierarchy stages at their members",2,universe_hierarchy),
  C("universe-characterization","Every raw universe, including empty, is its hierarchy stage",1,universe_characterization),
  C("universe-linearity","Raw universes are equal or membership-comparable",2,universe_linearity),
};
const DefinitionChallenge *rank_challenges(size_t *n){*n=sizeof(challenges)/sizeof(*challenges);return challenges;}
const DefinitionChallenge *rank_challenge(const char *name){size_t n;rank_challenges(&n);for(size_t i=0;i<n;++i)if(!strcmp(name,challenges[i].name))return challenges+i;return NULL;}
