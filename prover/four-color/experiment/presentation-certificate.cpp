/* Standalone wrapper for the reusable experimental structural prover. */
#include <iostream>
#include <stdexcept>
#include <cerrno>
#include <cstdlib>
#include "structure-proof.h"
#include "native-bound-family.h"
extern "C" {
#include "definitions/four-color/presentation-root.h"
}
extern "C" {
#include "prover/core/setup.h"
#include "prover/core/library.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "axiom-declarations.h"
#include "snapshot.h"
}
#include "presentation-proof.h"
static bool trim_cache=true,scoped=false,closed_root=false,semantic_presentation=false;
static void components(StructureProof*p,Symbol data){
 prove_presentation_components(p,data,scoped,closed_root,trim_cache,semantic_presentation);
}
int main(int argc,char**argv){try{
 uint64_t call_limit=0;
 if(const char*limit=std::getenv("UM4CT_KERNEL_CALL_BUDGET")){
  char*end=nullptr;errno=0;
  unsigned long long calls=std::strtoull(limit,&end,10);
  theory_require(*limit>='0'&&*limit<='9'&&end&&!*end&&!errno&&calls,
    "UM4CT_KERNEL_CALL_BUDGET must be a positive integer");
  call_limit=calls;
 }
 bool direct=true;
 if(argc>1&&(std::string(argv[1])=="--legacy"||std::string(argv[1])=="--direct")){direct=std::string(argv[1])!="--legacy";--argc;++argv;}
 bool root_test=argc>1&&std::string(argv[1])=="--root-test";if(root_test){--argc;++argv;}
 bool split_test=argc>1&&std::string(argv[1])=="--split-test";if(split_test){--argc;++argv;}
 if(argc>1&&std::string(argv[1])=="--closed-root"){closed_root=true;scoped=true;--argc;++argv;}
 if(argc>1&&std::string(argv[1])=="--scoped"){scoped=true;--argc;++argv;}
 if(argc>1&&std::string(argv[1])=="--keep-cache"){trim_cache=false;--argc;++argv;}
 bool raw=argc>1&&std::string(argv[1])=="--raw";
 if(raw){--argc;++argv;}
 if(argc!=3){std::cerr<<"Usage: presentation-certificate [--legacy|--direct] [--split-test|--root-test|--scoped|--closed-root] [--keep-cache] [--raw] INPUT PREFIX\n";return 2;}
 GroundCheckFamily family={"presentation","UM4CT-PRESENTATION-1",PP_OPS,PP_PREMISE,PP_CONCLUSION,four_color_presentation_require,four_color_presentation_name,four_color_presentation_fold};
 if(scoped)family={"scoped-presentation","UM4CT-SCOPED-PRESENTATION-1",PS_OPS,PS_PREMISE,PS_CONCLUSION,four_color_presentation_scope_require,four_color_presentation_scope_name,four_color_presentation_scope_fold};
 if(closed_root)family={"presentation-root","UM4CT-SCOPED-PRESENTATION-1",PR_OPS,PR_PREMISE,PR_CONCLUSION,four_color_presentation_root_require,four_color_presentation_root_name,four_color_presentation_root_fold};
 std::vector<GroundCheckRule> rules(hubcap_component_rules,hubcap_component_rules+5);
 semantic_presentation=direct&&!std::getenv("UM4CT_PRESENTATION_TABLE");
 if(closed_root&&!semantic_presentation)rules.push_back({"scoped-presentation-induction",PS_PREMISE,PS_CONCLUSION});
 if(std::getenv("UM4CT_SEMANTIC_BOUNDS")){
  if(scoped&&!semantic_presentation)throw std::runtime_error("signed bounds require native presentation steps");
  rules.erase(rules.begin(),rules.begin()+2);semantic_bound_configure(family);
 }
 if(scoped&&semantic_presentation){presentation_semantic_configure(family);
  if(!closed_root)family.check=PS_CONCLUSION;
 }
 family.rules=rules.data();family.rule_count=rules.size();family.prepare_case=components;
 if(split_test)family={"typed-split-test","UM4CT-TYPED-SPLIT-1",TS_OPS,TS_TEST,TS_TEST,four_color_part_split_require,four_color_part_split_name,four_color_part_split_fold};
 if(!split_test&&!root_test){family.source_check=GB_QM_BASE+QZ_CHECK;family.source_local=GB_QM_BASE+QZ_LOCAL;}
 if(root_test)family={"presentation-root-test","UM4CT-SCOPED-PRESENTATION-1",PR_OPS,PR_CHECK,PR_CHECK,four_color_presentation_root_require,four_color_presentation_root_name,four_color_presentation_root_fold};
 family.normalize_lists=family.normalize_lists||scoped||split_test||root_test;
 if(!split_test&&!root_test)native_bound_recipes(family);
 const char*input=argv[1];const char*output=argv[2];
 if(!init())throw std::runtime_error("kernel initialization");
 axioms_init();TheoremMetadata metadata{};
 size_t n;const AxiomIdentifier*ids=axiom_identifiers(&n);
 for(size_t i=0;i<n;++i)if(!ids[i].theorem)theory_require(theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value),"foundation metadata");
 prover_library_attach(&metadata);DefinitionState*s=prover_definitions_begin(&metadata);
 require_discharge_map_exact_fit(s);
 require_discharge_part_fit(s);
 proof_recipes_begin_standard(8192,false);
 auto*p=ground_check_prepare(s,metadata,input,output,&family,direct);
 theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);theorem_metadata_set_role(&metadata,"challenge",structure_challenge(p));
 std::string prefix=output;FILE*dump=fopen((prefix+".umd").c_str(),"wb");theory_require(dump,"open challenge dump");
 bool ok=dump_theorem_snapshot_metadata(dump,&metadata);int closed=fclose(dump);theory_require(ok&&!closed,"write challenge dump");
 FILE*proof=fopen((prefix+".ump").c_str(),"wb");theory_require(proof&&(raw?record_proof_begin_raw(proof):record_proof_begin(proof)),"start structural proof");
 TheoryBudget budget{};
 if(call_limit)theory_budget_begin(&budget,"presentation diagnostic",structure_challenge(p),Y,call_limit,0);
 proof_cache_begin(65536);proof_cache_identities(65536);Theorem result=structure_prove(p);
 if(call_limit)theory_budget_end(&budget);
 theory_require(record_proof_end(),"finish structural proof");theory_require(!fclose(proof),"close structural proof");
 structure_report(p,true);theory_release(result);structure_destroy(p);return 0;
}catch(const std::exception&e){std::cerr<<"presentation-certificate: "<<e.what()<<'\n';return 1;}}
