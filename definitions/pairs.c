#include "pairs.h"
static Symbol build_pair(DefinitionState *s) {
  Symbol singleton=definition_symbol(s,"set.Singleton"),upair=definition_symbol(s,"set.Upair");
  Symbol first=definition_unary(s,singleton,X);
  Symbol both=definition_term(s,upair,X,Y);
  return definition_term(s,upair,first,both);
}
Symbol require_kuratowski_pair(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.pairs.kuratowskiPair.v1","kuratowskiPair",2,0,build_pair,NULL};
  return definition_require(s,&r);
}
static Symbol build_unpair(DefinitionState *s) {
  Symbol pair=require_kuratowski_pair(s);
  Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
  Symbol b=definition_symbol(s,"context.Bvar0"),lift=definition_symbol(s,"context.Lift");
  Symbol eq=definition_symbol(s,"eq.Eq"),choose=definition_symbol(s,"quant.Choice");
  Symbol a=definition_unary(s,p0,b),d=definition_unary(s,p1,b);
  Symbol encoded=definition_term(s,pair,a,d),outer=definition_unary(s,lift,X);
  Symbol predicate=definition_term(s,eq,outer,encoded);
  Symbol witness=definition_unary(s,choose,predicate);
  a=definition_unary(s,p0,witness);d=definition_unary(s,p1,witness);
  return definition_term(s,definition_symbol(s,"bool.Pair"),a,d);
}
Symbol require_kuratowski_unpair(DefinitionState *s) {
  static const DefinitionRecipe r={"definition.pairs.kuratowskiUnpair.v1","kuratowskiUnpair",1,0,build_unpair,NULL};
  return definition_require(s,&r);
}
