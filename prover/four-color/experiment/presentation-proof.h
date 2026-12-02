#ifndef MICROMATH_FOUR_COLOR_PRESENTATION_PROOF_H
#define MICROMATH_FOUR_COLOR_PRESENTATION_PROOF_H
#include "hubcap-assembly-proof.h"
#include "native-bound-family.h"
#include <cstdlib>
extern "C" {
#include "definitions/four-color/presentation-logic.h"
#include "definitions/four-color/presentation-root.h"
#include "prover/core/setup.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
}
inline std::vector<GroundEquation> presentation_equations(DefinitionState*s){
 GroundCheckFamily inner{};
 bool native=std::getenv("UM4CT_SEMANTIC_BOUNDS")!=nullptr;
 if(native)semantic_bound_configure(inner);
 auto laws=inner.equations?inner.equations(s):std::vector<GroundEquation>{};
 auto op=[&](unsigned i){return four_color_presentation_scope_require(s,i);};
 Symbol claim=definition_term(s,op(PS_PROVED_CLAIM),X,Y),step=definition_term(s,op(PS_STEP),X,Y);
 Symbol success=definition_term(s,boolean.Pair,boolean.True,claim);
 laws.push_back({"presentation-step-native",claim,definition_term(s,conditional.Ite,step,success)});
 Symbol conclusion=definition_unary(s,op(PS_CONCLUSION),X),root=definition_unary(s,op(PS_DIRECT_ROOT),X);
 laws.push_back({"presentation semantic root",conclusion,definition_term(s,conditional.Ite,root,definition_term(s,boolean.Pair,boolean.True,conclusion))});
 return laws;
}
inline std::vector<Symbol> presentation_semantic_operations(DefinitionState*s){
 GroundCheckFamily inner{};
 if(std::getenv("UM4CT_SEMANTIC_BOUNDS"))semantic_bound_configure(inner);
 auto ops=inner.semantic_operations?inner.semantic_operations(s):std::vector<Symbol>{};
 ops.push_back(four_color_presentation_scope_require(s,PS_PROVED_CLAIM));
 ops.push_back(four_color_presentation_scope_require(s,PS_CONCLUSION));
 return ops;
}
inline void presentation_semantic_configure(GroundCheckFamily&f){
 f.equations=presentation_equations;f.semantic_operations=presentation_semantic_operations;
}
inline void prove_presentation_claims(StructureProof*p,Symbol data,Symbol nodes){
 auto field=[&](Symbol v,unsigned i){while(i--)v=ground_check_pair_item(p,v,true);return ground_check_pair_item(p,v,false);};
 auto rows=ground_check_list(p,nodes);
 for(unsigned i=0;i<rows.size();++i){
  Symbol node=rows[i];unsigned kind=ground_check_natural(p,field(node,1));
  auto earlier=[&](Symbol v){if(ground_check_natural(p,v)>=i)throw std::runtime_error("rejected: cyclic/future presentation citation");};
  for(Symbol label:ground_check_list(p,field(node,6)))earlier(label);
  if(kind==1||kind==8){earlier(field(node,3));earlier(field(node,4));}
  if(kind==6||kind==7)earlier(field(field(node,2),0));
  uint64_t before=record_proof_input_steps();
  try{
   ground_check_publish(p,ground_check_native_rule(p,"presentation-step-native",ground_check_number(p,i),data));
  }
  catch(const std::exception&e){throw std::runtime_error("rejected presentation node "+std::to_string(i)+": "+e.what());}
  ground_check_note_cost(p,"presentation semantic nodes",record_proof_input_steps()-before);
 }
 uint64_t before=record_proof_input_steps();
 ground_check_publish(p,ground_check_native_rule(p,"presentation semantic root",data,data));
 ground_check_note_cost(p,"presentation semantic root",record_proof_input_steps()-before);
 // Only the root conclusion is useful outside this presentation. Exported
 // proof dependencies survive slot reuse; local claim handles need not.
 ground_check_release_semantic(p,{ground_check_operation(p,PS_PROVED_CLAIM)});
}
/* Component proof order shared by standalone conditional checking and the
 * catalog consumer. The latter discharges exclusions only at the final root. */
inline void prove_presentation_components(StructureProof*p,Symbol data,
                                        bool scoped,bool closed_root,bool trim,bool semantic=true){
 Symbol tail=data;
 for(unsigned i=0;i<2;++i)tail=ground_check_pair_item(p,tail,true);
 Symbol nodes=ground_check_pair_item(p,tail,false);
 tail=ground_check_pair_item(p,tail,true);
 Symbol caps=ground_check_pair_item(p,tail,false);
 const unsigned keep[]={scoped?unsigned(PS_CHECK):unsigned(PP_CHECK),
   scoped?unsigned(PS_NODE_ALL):unsigned(PP_NODE_ALL),GB_QM_BASE+SC_CHECK,GB_QM_BASE+QZ_CHECK,
   GB_QM_BASE+QM_CHECK,DR_SYM,DR_SOURCE,DR_TARGET,
   LB_ALIGN,LB_TABLE,LB_TARGETS,LB_SOURCES,LB_MEET,LB_BOX_EQ,GB_NODE_ALL,HA_ALIGN,HA_HC_BASE+HC_ENTRY_ALL};
 if(trim&&!(scoped&&semantic))ground_check_prepare_fold(p,scoped?unsigned(PS_NODE_ALL):unsigned(PP_NODE_ALL),
   data,ground_check_list(p,nodes).size(),keep,sizeof(keep)/sizeof(*keep));
 ground_check_require_true(p,scoped?(semantic?unsigned(PS_HEADER):unsigned(PS_CHECK)):unsigned(PP_CHECK),data);
 unsigned cap_index=0;
 for(Symbol h:ground_check_list(p,caps)){
  try{prove_hubcap(p,h,trim?keep:nullptr,trim?sizeof(keep)/sizeof(*keep):0);}
  catch(const std::exception&e){throw std::runtime_error("hubcap "+std::to_string(cap_index)+": "+e.what());}
  ++cap_index;
  if(trim)ground_check_trim(p,keep,sizeof(keep)/sizeof(*keep));
 }
 if(scoped&&semantic)prove_presentation_claims(p,data,nodes);
 else if(closed_root)ground_check_derive(p,"scoped-presentation-induction",data);
}
struct ClosedPresentationFamily {
 std::vector<GroundCheckRule> rules;
 GroundCheckFamily family;
 ClosedPresentationFamily():rules(hubcap_component_rules,hubcap_component_rules+5),
   family{"presentation-root","UM4CT-SCOPED-PRESENTATION-1",PR_OPS,PR_PREMISE,PR_CONCLUSION,four_color_presentation_root_require,four_color_presentation_root_name,four_color_presentation_root_fold}{

  if(std::getenv("UM4CT_SEMANTIC_BOUNDS")){
   if(std::getenv("UM4CT_PRESENTATION_TABLE"))throw std::runtime_error("signed bounds require native presentation steps");
   rules.erase(rules.begin(),rules.begin()+2);semantic_bound_configure(family);
  }
  if(std::getenv("UM4CT_PRESENTATION_TABLE"))
   rules.push_back({"scoped-presentation-induction",PS_PREMISE,PS_CONCLUSION});
  else presentation_semantic_configure(family);
  family.rules=rules.data();family.rule_count=rules.size();
  family.prepare_case=+[](StructureProof*p,Symbol data){prove_presentation_components(p,data,true,true,true,!std::getenv("UM4CT_PRESENTATION_TABLE"));};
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
