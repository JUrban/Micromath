/* Standalone wrapper for the reusable experimental structural prover. */
#include <iostream>
#include <stdexcept>
#include <fstream>
#include "structure-proof.h"
#include "native-bound-family.h"
#include "uniform-bound-proof.h"
#include "semantic-bound-proof.h"
extern "C" {
#include "definitions/four-color/guarded-bound.h"
#include "definitions/four-color/source-bound.h"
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
int main(int argc,char**argv){try{
 bool semantic=argc>1&&std::string(argv[1])=="--semantic";
 if(semantic){--argc;++argv;}
 bool direct=true;
 if(argc>1&&(std::string(argv[1])=="--direct"||std::string(argv[1])=="--legacy")){direct=std::string(argv[1])!="--legacy";--argc;++argv;}
 bool indexed_sources=argc>1&&std::string(argv[1])=="--indexed-sources";
 if(indexed_sources){--argc;++argv;}
 bool reuse_sources=argc>1&&std::string(argv[1])=="--reuse-sources";
 if(reuse_sources){--argc;++argv;}
 const char*prime_source=nullptr;
 if(argc>2&&std::string(argv[1])=="--reuse-source"){prime_source=argv[2];argc-=2;argv+=2;}
 const char*prime_bound=nullptr;
 if(argc>2&&std::string(argv[1])=="--reuse-bound"){prime_bound=argv[2];argc-=2;argv+=2;}
 bool raw=argc>1&&std::string(argv[1])=="--raw";
 if(raw){--argc;++argv;}
 bool source=argc>1&&std::string(argv[1])=="--source";
 if(source){--argc;++argv;}
 bool cap=argc>1&&std::string(argv[1])=="--degree-cap";
 bool uniform=cap||(argc>1&&std::string(argv[1])=="--uniform");
 if(uniform){--argc;++argv;}
 bool vector=argc==4&&std::string(argv[1])=="--vector";
 bool sample=argc==4&&std::string(argv[1])=="--sample";
 if((source||uniform)&&std::getenv("MM4CT_SEMANTIC_BOUNDS"))semantic=true;
 if((argc!=3&&!sample&&!vector)||((source||uniform)&&(sample||vector))||(source&&uniform)){std::cerr<<"Usage: guarded-bound-certificate [--semantic] [--legacy|--direct] [--indexed-sources] [--reuse-sources|--reuse-source FILE|--reuse-bound FILE] [--raw] [--source|--uniform|--degree-cap|--sample|--vector] INPUT PREFIX\n";return 2;}
 GroundCheckFamily family={"guarded-bound","MM4CT-GUARDED-BOUND-1",GB_OPS,GB_CHECK,GB_MAP_CONCLUSION,four_color_guarded_bound_require,four_color_guarded_bound_name,four_color_guarded_bound_fold};
 family.source_check=GB_QM_BASE+QZ_CHECK;family.source_local=GB_QM_BASE+QZ_LOCAL;
 family.intermediate=GB_INTERMEDIATE;
 family.normalize_lists=true;
 native_bound_recipes(family);
 if(source){
  family={"source-bound","MM4CT-SOURCE-BOUND-1",SB_OPS,SB_CHECK,SB_MAP_CONCLUSION,four_color_source_bound_require,four_color_source_bound_name,four_color_source_bound_fold};
  family.source_check=GB_QM_BASE+QZ_CHECK;family.source_local=GB_QM_BASE+QZ_LOCAL;
  family.intermediate=SB_INTERMEDIATE;family.normalize_lists=true;
  native_bound_recipes(family);
  if(semantic){
   family.check=family.conclusion;family.intermediate=0;
   family.prepare_case=semantic_source_bound_prove;
   semantic_source_bound_configure(family);
  }
 }
 if(vector){family.conclusion=GB_VECTOR_CONCLUSION;family.intermediate=0;}
 if(uniform)family=uniform_bound_family(cap,semantic);
 if(sample){family.intermediate=0;family.check=GB_SAMPLE;family.conclusion=GB_SAMPLE;}
 if(semantic){
  if(!direct||sample||vector)throw std::runtime_error("semantic mode requires direct map bounds");
  if(!source&&!uniform)family=semantic_bound_family(true);
 }
 if(indexed_sources){if(!direct||source||uniform||sample||vector)throw std::runtime_error("indexed sources require native guarded map bounds");family.source_check=GB_QM_BASE+QZ_CHECK;family.source_local=GB_QM_BASE+QZ_LOCAL;}
 const char*input=argv[(sample||vector)?2:1];const char*output=argv[(sample||vector)?3:2];
 if(!init())throw std::runtime_error("kernel initialization");
 axioms_init();TheoremMetadata metadata{};
 size_t n;const AxiomIdentifier*ids=axiom_identifiers(&n);
 for(size_t i=0;i<n;++i)if(!ids[i].theorem)theory_require(theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value),"foundation metadata");
 prover_library_attach(&metadata);DefinitionState*s=prover_definitions_begin(&metadata);
 require_discharge_map_exact_fit(s);
 require_discharge_part_fit(s);
 proof_recipes_begin_standard(8192,false);
 StructureSourceStore source_facts;StructureProof*prime=nullptr;
 bool prime_requested=reuse_sources||prime_source||prime_bound;
 if(prime_requested){
  if(!semantic)throw std::runtime_error("source-reuse diagnostic requires semantic mode");
  family.source_store=&source_facts;
  if(prime_source){
   prime=structure_prepare(s,metadata,prime_source,std::string(output)+".prime",true,false,0,0,"","",true);
   structure_set_source_store(prime,&source_facts);
  }else prime=ground_check_prepare(s,metadata,prime_bound?prime_bound:input,std::string(output)+".prime",&family,direct);
 }
 auto*p=ground_check_prepare(s,metadata,input,output,&family,direct);
 theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);theorem_metadata_set_role(&metadata,"challenge",structure_challenge(p));
 std::string prefix=output;FILE*dump=fopen((prefix+".umd").c_str(),"wb");theory_require(dump,"open challenge dump");
 bool ok=dump_theorem_snapshot_metadata(dump,&metadata);int closed=fclose(dump);theory_require(ok&&!closed,"write challenge dump");
 FILE*proof=fopen((prefix+".ump").c_str(),"wb");theory_require(proof&&(raw?record_proof_begin_raw(proof):record_proof_begin(proof)),"start structural proof");
 proof_cache_begin(65536);proof_cache_identities(65536);uint64_t prime_calls=0;
 if(prime){Theorem first=structure_prove(prime);structure_report(prime,true);theory_release(first);structure_destroy(prime);}
 if(prime_requested)prime_calls=record_proof_input_steps();
 Theorem result=structure_prove(p);
 if(prime_requested){std::ofstream costs(prefix+".reuse.json");
  costs<<"{\"total_generated\":"<<record_proof_input_steps()<<",\"prime_generated\":"<<prime_calls
       <<",\"continuation_generated\":"<<record_proof_input_steps()-prime_calls<<"}\n";}
 theory_require(record_proof_end(),"finish structural proof");theory_require(!fclose(proof),"close structural proof");
 structure_report(p,true);theory_release(result);structure_destroy(p);return 0;
}catch(const std::exception&e){std::cerr<<"guarded-bound-certificate: "<<e.what()<<'\n';return 1;}}
