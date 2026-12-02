#ifndef MICROMATH_FOUR_COLOR_UNIFORM_BOUND_PROOF_H
#define MICROMATH_FOUR_COLOR_UNIFORM_BOUND_PROOF_H
#include "structure-proof.h"
#include "native-bound-family.h"
#include "semantic-bound-proof.h"
extern "C" {
#include "definitions/four-color/uniform-bound.h"
}
inline constexpr GroundCheckRule uniform_bound_rules[]={
 {"source-bound-induction",SB_CHECK,SB_INTERMEDIATE},
 {"source-bound-map-transport",SB_INTERMEDIATE,SB_MAP_CONCLUSION},
 {"uniform-source-coverage",UB_PREMISE,UB_CONCLUSION}
};
inline void prove_uniform_source_components(StructureProof*p,Symbol data,bool semantic){
 Symbol tail=data;for(unsigned i=0;i<3;++i)tail=ground_check_pair_item(p,tail,true);
 Symbol cases=ground_check_pair_item(p,tail,false);
 for(Symbol c:ground_check_list(p,cases)){
  if(semantic)semantic_source_bound_prove(p,c);
  else{
   ground_check_derive(p,"source-bound-induction",c);
   ground_check_derive(p,"source-bound-map-transport",c);
  }
 }
}
inline GroundCheckFamily uniform_bound_family(bool degree_cap=false,bool semantic=false){
 GroundCheckFamily f={"uniform-bound","UM4CT-UNIFORM-BOUND-1",UB_OPS,UB_PREMISE,UB_CONCLUSION,four_color_uniform_bound_require,four_color_uniform_bound_name,four_color_uniform_bound_fold};
 f.rules=uniform_bound_rules;f.rule_count=2;
 f.prepare_case=+[](StructureProof*p,Symbol data){prove_uniform_source_components(p,data,false);};
 if(degree_cap){
  f.name="uniform-charge-cap";f.check=UB_CAP_PREMISE;f.conclusion=UB_CAP_CONCLUSION;f.rule_count=3;
  f.prepare_case=+[](StructureProof*p,Symbol data){prove_uniform_source_components(p,data,false);ground_check_derive(p,"uniform-source-coverage",data);};
  f.closed_result=+[](DefinitionState*s,StructureProof*,Symbol){return four_color_uniform_bound_require(s,UB_RANGE);};
 }
 f.source_check=GB_QM_BASE+QZ_CHECK;f.source_local=GB_QM_BASE+QZ_LOCAL;
 f.normalize_lists=true;native_bound_recipes(f);
 if(semantic){
  f.rules=uniform_bound_rules+2;f.rule_count=degree_cap?1:0;
  f.prepare_case=degree_cap?+[](StructureProof*p,Symbol data){
   prove_uniform_source_components(p,data,true);ground_check_derive(p,"uniform-source-coverage",data);
  }:+[](StructureProof*p,Symbol data){prove_uniform_source_components(p,data,true);};
  semantic_source_bound_configure(f);
 }
 return f;
}
#endif
