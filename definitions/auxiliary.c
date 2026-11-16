#include "auxiliary.h"

static Symbol build_xor(DefinitionState *s) {
  Symbol and=definition_symbol(s,"bool.And"), not=definition_symbol(s,"bool.Not");
  Symbol negated=definition_unary(s,not,and);
  return definition_term(s,and,definition_symbol(s,"bool.Or"),negated);
}
static Symbol build_iff(DefinitionState *s) {
  Symbol xor=require_xor(s);
  return definition_unary(s,definition_symbol(s,"bool.Not"),xor);
}
static Symbol build_keep(DefinitionState *s) {
  Symbol pair=definition_symbol(s,"bool.Pair"), head=definition_symbol(s,"context.Bvar0");
  return definition_term(s,pair,head,definition_symbol(s,"context.Lift"));
}
static Symbol build_select(DefinitionState *s) {
  Symbol singleton=definition_symbol(s,"set.Singleton"), bvar=definition_symbol(s,"context.Bvar0");
  Symbol member=definition_unary(s,singleton,bvar);
  Symbol branches=definition_term(s,definition_symbol(s,"bool.Pair"),member,definition_symbol(s,"bool.False"));
  Symbol selected=definition_term(s,definition_symbol(s,"ite.Ite"),Y,branches);
  return definition_term(s,definition_symbol(s,"set.Iunion"),X,selected);
}
static Symbol build_intersection(DefinitionState *s) {
  Symbol select=require_select(s);
  Symbol lifted=definition_unary(s,definition_symbol(s,"context.Lift"),Y);
  Symbol predicate=definition_term(s,definition_symbol(s,"set.In"),definition_symbol(s,"context.Bvar0"),lifted);
  return definition_term(s,select,X,predicate);
}
static Symbol build_symmetric_difference(DefinitionState *s) {
  Symbol select=require_select(s),lift=definition_symbol(s,"context.Lift"),member=definition_symbol(s,"set.In"),neg=definition_symbol(s,"bool.Not"),bvar=definition_symbol(s,"context.Bvar0");
  Symbol lx=definition_unary(s,lift,X),ly=definition_unary(s,lift,Y);
  Symbol inx=definition_term(s,member,bvar,lx),iny=definition_term(s,member,bvar,ly);
  Symbol notx=definition_unary(s,neg,inx),noty=definition_unary(s,neg,iny);
  Symbol left=definition_term(s,select,X,noty),right=definition_term(s,select,Y,notx);
  return definition_term(s,definition_symbol(s,"set.Union2"),left,right);
}
/* Preserve the original stable keys: the definitions have not changed. */
#define GETTER(function, key, name, arity, bind, build, infix) \
  Symbol function(DefinitionState *s) { \
    static const DefinitionRecipe r={key,name,arity,bind,build,infix}; \
    return definition_require(s,&r); \
  }
GETTER(require_xor,"bool.Xor","xor",2,0,build_xor," ^^ ")
GETTER(require_iff,"bool.Iff","iff",2,0,build_iff," <=> ")
GETTER(require_ctx_keep,"context.Keep","ctxKeep",1,0,build_keep,NULL)
GETTER(require_select,"set.Select","select",2,2,build_select,NULL)
GETTER(require_intersection,"set.Intersect2","intersect2",2,0,build_intersection," ∩ ")

GETTER(require_symmetric_difference,"set.SymmetricDifference","symmetricDifference",2,0,build_symmetric_difference," △ ")
