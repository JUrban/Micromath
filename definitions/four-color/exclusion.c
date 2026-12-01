#include "internal.h"
#include "exclusion.h"
#include "structure.h"
#include "embedding.h"
static Symbol configuration_occurrence_body(DefinitionState*s,bool excluded){
 Operations o=operations(s);Symbol map=four_color_structure_require(s,SC_MAP);
 Symbol ring=X,p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
 for(unsigned i=0;i<SC_RING;++i)ring=definition_unary(s,p1,ring);
 ring=definition_unary(s,p0,ring);
 Symbol occurs=require_map_configuration_occurs(s),minimal=require_map_minimal_counterexample(s);
 const DefinitionExpr *small=U(minimal,P0(B));
 const DefinitionExpr *instance=A(occurs,L(PAIR(U(map,R(X)),R(ring))),PAIR(P0(B),P1(B)));
 return excluded?E(AI(ONE,IMP(small,NOT(instance)))):E(EA(small,instance));
}
Symbol four_color_configuration_excluded_body(DefinitionState*s){
 return configuration_occurrence_body(s,true);
}
Symbol four_color_configuration_occurrence_exists_body(DefinitionState*s){
 return configuration_occurrence_body(s,false);
}
Symbol require_configuration_excluded(DefinitionState*s){
 static const DefinitionRecipe r={"definition.fourcolor.guardedbound.configurationExcluded.v1",
  "configurationExcluded",1,0,four_color_configuration_excluded_body,NULL};
 return definition_require(s,&r);
}
