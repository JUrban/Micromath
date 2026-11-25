#ifndef FOUR_COLOR_EXPERIMENT_HUBCAP_ASSEMBLY_PROOF_H
#define FOUR_COLOR_EXPERIMENT_HUBCAP_ASSEMBLY_PROOF_H
#include "structure-proof.h"
#include "semantic-bound-proof.h"
#include <stdexcept>
extern "C" {
#include "definitions/four-color/hubcap-assembly.h"
}
inline constexpr GroundCheckRule hubcap_component_rules[]={
 {"local-bound-induction",GB_CHECK,GB_INTERMEDIATE},
 {"local-bound-map-transport",GB_INTERMEDIATE,GB_MAP_CONCLUSION},
 {"hubcap-weighted-aggregation",HA_HC_BASE+HC_CHECK,HA_HC_BASE+HC_CONCLUSION},
 {"hubcap-count-to-score",HA_PREMISE,HA_SCORE_STAGE},
 {"hubcap-score-composition",HA_SCORE_STAGE,HA_CONCLUSION}
};
inline void prove_hubcap_components(StructureProof*p,Symbol data,
                                  const unsigned*keep=nullptr,unsigned keep_count=0){
 ground_check_require_true(p,HA_ALIGN,data);
 Symbol h=ground_check_pair_item(p,data,false);
 ground_check_derive(p,"hubcap-weighted-aggregation",h);
 Symbol tail=ground_check_pair_item(p,data,true);
 Symbol bounds=ground_check_pair_item(p,tail,true);
 unsigned bound_index=0;
 for(Symbol c:ground_check_list(p,bounds)){
  if(ground_check_semantic_enabled(p)){
   try{semantic_bound_prove_guarded(p,c);}
   catch(const std::exception&e){throw std::runtime_error("bound "+std::to_string(bound_index)+": "+e.what());}
   ++bound_index;
   if(keep)ground_check_trim(p,keep,keep_count);
   continue;
  }
  if(keep){
   Symbol nodes=ground_check_pair_item(p,c,false);
   for(unsigned i=0;i<5;++i)nodes=ground_check_pair_item(p,nodes,true);
   nodes=ground_check_pair_item(p,nodes,false);
   ground_check_prepare_fold(p,GB_NODE_ALL,c,ground_check_list(p,nodes).size(),keep,keep_count);
  }
  ground_check_derive(p,"local-bound-induction",c);
  ground_check_derive(p,"local-bound-map-transport",c);
  if(keep)ground_check_trim(p,keep,keep_count);
 }
}
inline void prove_hubcap(StructureProof*p,Symbol data,
                         const unsigned*keep=nullptr,unsigned keep_count=0){
 prove_hubcap_components(p,data,keep,keep_count);
 ground_check_derive(p,"hubcap-count-to-score",data);
 ground_check_derive(p,"hubcap-score-composition",data);
}
#endif
