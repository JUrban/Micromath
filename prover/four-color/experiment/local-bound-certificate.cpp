/* Standalone wrapper for the reusable experimental structural prover. */
#include <iostream>
#include <stdexcept>
#include "structure-proof.h"
#include "semantic-bound-proof.h"
extern "C" {
#include "definitions/four-color/local-bound.h"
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
 bool sample=argc==4&&std::string(argv[1])=="--sample";
 if(argc!=3&&!sample){std::cerr<<"Usage: local-bound-certificate [--semantic] [--legacy|--direct] [--sample] INPUT PREFIX\n";return 2;}
 GroundCheckFamily family={"local-bound","MM4CT-LOCAL-BOUND-1",LB_OPS,LB_CHECK,LB_CONCLUSION,four_color_local_bound_require,four_color_local_bound_name,four_color_local_bound_fold};
 if(semantic)family=semantic_bound_family();
 if(semantic&&sample)throw std::runtime_error("semantic mode is a bound prover, not a sample evaluator");
 if(sample){family.check=LB_SAMPLE;family.conclusion=LB_SAMPLE;}
 const char*input=argv[sample?2:1];const char*output=argv[sample?3:2];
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
 FILE*proof=fopen((prefix+".ump").c_str(),"wb");theory_require(proof&&record_proof_begin(proof),"start structural proof");
 proof_cache_begin(65536);proof_cache_identities(65536);Theorem result=structure_prove(p);
 theory_require(record_proof_end(),"finish structural proof");theory_require(!fclose(proof),"close structural proof");
 structure_report(p,true);theory_release(result);structure_destroy(p);return 0;
}catch(const std::exception&e){std::cerr<<"local-bound-certificate: "<<e.what()<<'\n';return 1;}}
