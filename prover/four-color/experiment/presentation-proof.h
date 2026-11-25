#ifndef MICROMATH_FOUR_COLOR_PRESENTATION_PROOF_H
#define MICROMATH_FOUR_COLOR_PRESENTATION_PROOF_H
#include "hubcap-assembly-proof.h"
#include "native-bound-family.h"
#include <cstdlib>
extern "C" {
#include "definitions/four-color/presentation-root.h"
}
/* Component proof order shared by standalone conditional checking and the
 * catalog consumer. The latter discharges exclusions only at the final root. */
inline void prove_presentation_components(StructureProof*p,Symbol data,
                                        bool scoped,bool closed_root,bool trim){
 Symbol tail=data;
 for(unsigned i=0;i<2;++i)tail=ground_check_pair_item(p,tail,true);
 Symbol nodes=ground_check_pair_item(p,tail,false);
 tail=ground_check_pair_item(p,tail,true);
 Symbol caps=ground_check_pair_item(p,tail,false);
 const unsigned keep[]={scoped?unsigned(PS_CHECK):unsigned(PP_CHECK),
   scoped?unsigned(PS_NODE_ALL):unsigned(PP_NODE_ALL),GB_QM_BASE+SC_CHECK,GB_QM_BASE+QZ_CHECK,
   GB_QM_BASE+QM_CHECK,DR_SYM,DR_SOURCE,DR_TARGET,
   LB_ALIGN,LB_TABLE,LB_TARGETS,LB_SOURCES,LB_MEET,LB_BOX_EQ,GB_NODE_ALL,HA_ALIGN};
 if(trim)ground_check_prepare_fold(p,scoped?unsigned(PS_NODE_ALL):unsigned(PP_NODE_ALL),
   data,ground_check_list(p,nodes).size(),keep,sizeof(keep)/sizeof(*keep));
 ground_check_require_true(p,scoped?unsigned(PS_CHECK):unsigned(PP_CHECK),data);
 unsigned cap_index=0;
 for(Symbol h:ground_check_list(p,caps)){
  try{prove_hubcap(p,h,trim?keep:nullptr,trim?sizeof(keep)/sizeof(*keep):0);}
  catch(const std::exception&e){throw std::runtime_error("hubcap "+std::to_string(cap_index)+": "+e.what());}
  ++cap_index;
  if(trim)ground_check_trim(p,keep,sizeof(keep)/sizeof(*keep));
 }
 if(closed_root)ground_check_derive(p,"scoped-presentation-induction",data);
}
struct ClosedPresentationFamily {
 std::vector<GroundCheckRule> rules;
 GroundCheckFamily family;
 ClosedPresentationFamily():rules(hubcap_component_rules,hubcap_component_rules+5),
   family{"presentation-root","MM4CT-SCOPED-PRESENTATION-1",PR_OPS,PR_PREMISE,PR_CONCLUSION,four_color_presentation_root_require,four_color_presentation_root_name,four_color_presentation_root_fold}{
  rules.push_back({"scoped-presentation-induction",PS_PREMISE,PS_CONCLUSION});
  if(std::getenv("MM4CT_SEMANTIC_BOUNDS")){
   rules.erase(rules.begin(),rules.begin()+2);semantic_bound_configure(family);
  }
  family.rules=rules.data();family.rule_count=rules.size();
  family.prepare_case=+[](StructureProof*p,Symbol data){prove_presentation_components(p,data,true,true,true);};
  family.source_check=GB_QM_BASE+QZ_CHECK;family.source_local=GB_QM_BASE+QZ_LOCAL;
  family.normalize_lists=true;native_bound_recipes(family);
  family.closed_result=+[](DefinitionState*s,StructureProof*p,Symbol data){
   Symbol degree=ground_check_pair_item(p,data,false);
   Symbol excluded=four_color_presentation_root_require(s,PR_EXCLUDED_ARITY);
   return definition_unary(s,excluded,degree);
  };
 }
 ClosedPresentationFamily(const ClosedPresentationFamily&)=delete;
 ClosedPresentationFamily&operator=(const ClosedPresentationFamily&)=delete;
};
#endif
