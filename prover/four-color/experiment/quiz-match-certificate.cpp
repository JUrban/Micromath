/* Standalone wrapper for the reusable experimental structural prover. */
#include <iostream>
#include <stdexcept>
#include "structure-proof.h"
extern "C" {
#include "definitions/four-color/quiz-match.h"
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
 bool direct=true;
 if(argc>1&&(std::string(argv[1])=="--direct"||std::string(argv[1])=="--legacy")){direct=std::string(argv[1])!="--legacy";--argc;++argv;}
 if(argc!=3){std::cerr<<"Usage: quiz-match-certificate [--legacy|--direct] INPUT PREFIX\n";return 2;}
 GroundCheckFamily family={"quiz-match","UM4CT-QUIZ-MATCH-1",QM_OPS,QM_CHECK,QM_CHECK,four_color_quiz_match_require,four_color_quiz_match_name,four_color_quiz_match_fold};
 family.source_check=QZ_CHECK;family.source_local=QZ_LOCAL;
 const char*input=argv[1];const char*output=argv[2];
 if(!init())throw std::runtime_error("kernel initialization");
 axioms_init();TheoremMetadata metadata{};
 size_t n;const AxiomIdentifier*ids=axiom_identifiers(&n);
 for(size_t i=0;i<n;++i)if(!ids[i].theorem)theory_require(theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value),"foundation metadata");
 prover_library_attach(&metadata);DefinitionState*s=prover_definitions_begin(&metadata);
 proof_recipes_begin_standard(8192,false);
 auto*p=ground_check_prepare(s,metadata,input,output,&family,direct);
 theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);theorem_metadata_set_role(&metadata,"challenge",structure_challenge(p));
 std::string prefix=output;FILE*dump=fopen((prefix+".umd").c_str(),"wb");theory_require(dump,"open challenge dump");
 bool ok=dump_theorem_snapshot_metadata(dump,&metadata);int closed=fclose(dump);theory_require(ok&&!closed,"write challenge dump");
 FILE*proof=fopen((prefix+".ump").c_str(),"wb");theory_require(proof&&record_proof_begin(proof),"start structural proof");
 proof_cache_begin(65536);proof_cache_identities(65536);Theorem result=structure_prove(p);
 theory_require(record_proof_end(),"finish structural proof");theory_require(!fclose(proof),"close structural proof");
 structure_report(p,true);theory_release(result);structure_destroy(p);return 0;
}catch(const std::exception&e){std::cerr<<"quiz-match-certificate: "<<e.what()<<'\n';return 1;}}
