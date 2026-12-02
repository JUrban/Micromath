/* Standalone wrapper for the reusable experimental structural prover. */
#include <iostream>
#include <cstdlib>
#include <stdexcept>
#include <fstream>
#include <map>
#include <array>
#include "structure-proof.h"
extern "C" {
#include "prover/core/setup.h"
#include "prover/core/library.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/profile.h"
#include "prover/core/recipes.h"
#include "prover/logic/bool.h"
#include "axiom-declarations.h"
#include "snapshot.h"
}
namespace {
std::map<std::array<Symbol,4>,Theorem> batch_schemas;
Theorem shared_schema(Symbol a,Symbol f,Symbol x,Symbol y,const char*){
 auto key=std::array<Symbol,4>{a,f,x,y};auto found=batch_schemas.find(key);
 if(found!=batch_schemas.end())return found->second;
 Theorem t=theory_reserve(1);theory_require(_set_thm(a,f,x,y,t),"shared fixed structural schema");
 batch_schemas.emplace(key,t);return t;
}
Symbol batch_target(DefinitionState*s,const std::vector<Symbol>&v,size_t lo,size_t hi){
 if(hi-lo==1)return v[lo];
 size_t mid=(lo+hi)/2;
 Symbol a=batch_target(s,v,lo,mid),b=batch_target(s,v,mid,hi);
 return definition_term(s,boolean.And,a,b);
}
Theorem batch_proof(Symbol node,const std::vector<Theorem>&v,size_t lo,size_t hi,Theorem tt){
 if(hi-lo==1)return v[lo];
 size_t mid=(lo+hi)/2;ThmBody h=*get_thm(theory_node(node).definition);
 Theorem a=batch_proof(h.x,v,lo,mid,tt),b=batch_proof(h.y,v,mid,hi,tt),t=theory_scratch_reserve(1);
 theory_require(rule_substitute2(theory_node(node).definition,a,b,tt,t),"structural batch conjunction");return t;
}
int batch(DefinitionState*s,TheoremMetadata&metadata,const std::string&input,const std::string&prefix,bool balanced,bool encoding,bool direct,bool sparse,bool indexed){
 std::ifstream in(input);std::string magic;size_t count;
 theory_require(bool(in>>magic>>count)&&magic=="UM4CT-STRUCTURE-BATCH-1"&&count&&count<=64,"structural batch header");
 std::vector<StructureProof*> jobs;std::vector<Symbol> targets;
 for(size_t i=0;i<count;++i){
  std::string path;theory_require(bool(in>>path),"structural batch input path");
  auto*p=structure_prepare(s,metadata,path,prefix+".case"+std::to_string(i),balanced,encoding,0,0,"","",direct,sparse,indexed,false,false,shared_schema);
  jobs.push_back(p);targets.push_back(structure_challenge(p));
 }
 std::string extra;theory_require(!(in>>extra),"trailing structural batch data");
 Symbol challenge=batch_target(s,targets,0,targets.size());
 theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);theorem_metadata_set_role(&metadata,"challenge",challenge);
 FILE*dump=fopen((prefix+".umd").c_str(),"wb");theory_require(dump,"open batch dump");
 bool ok=dump_theorem_snapshot_metadata(dump,&metadata);int closed=fclose(dump);theory_require(ok&&!closed,"write batch dump");
 FILE*proof=fopen((prefix+".ump").c_str(),"wb");theory_require(proof&&record_proof_begin(proof),"start batch proof");
 TheoryBudget budget;theory_budget_begin(&budget,"structural batch",X,Y,6000000,0);
 proof_cache_begin(65536);proof_cache_identities(65536);
 std::vector<Theorem> facts;std::vector<uint64_t> case_calls;
 uint64_t setup=record_proof_input_steps();
 for(auto*p:jobs){uint64_t before=record_proof_input_steps();
  facts.push_back(structure_prove(p));structure_report(p,false);structure_destroy(p);
  case_calls.push_back(record_proof_input_steps()-before);
 }
 uint64_t before=record_proof_input_steps();
 Theorem tt=proof_instantiate(boolean.identity,boolean.True,Y);
 tt=proof_as_application(proof_equation(tt),boolean.And,boolean.True,boolean.True);
 Theorem result=batch_proof(challenge,facts,0,facts.size(),tt);
 axioms_copy_theorem(result,theory_scratch_reserve(1));
 uint64_t assembly=record_proof_input_steps()-before;
 uint64_t before_export=record_proof_input_steps();
 theory_budget_end(&budget);theory_require(record_proof_end(),"finish batch proof");theory_require(!fclose(proof),"close batch proof");
 std::ofstream report(prefix+".json");report<<"{\"cases\":"<<count<<",\"shared_admissions\":"<<batch_schemas.size()
  <<",\"generated\":"<<record_proof_input_steps()<<",\"exported\":"<<record_proof_steps()<<",\"assembly\":"<<assembly<<",\"setup\":"<<setup<<",\"export_finalization\":"<<record_proof_input_steps()-before_export<<",\"slots\":"<<get_thm_used_space()<<",\"case_calls\":[";
 for(size_t i=0;i<case_calls.size();++i)report<<(i?",":"")<<case_calls[i];
 report<<"]}\n";
 report.close();theory_require(bool(report),"write batch report");
 for(Theorem t:facts)theory_release(t);
 return 0;
}
}
int main(int argc,char**argv){try{
 if(std::getenv("UM4CT_PROFILE"))proof_profile_begin();
 if(argc<3){std::cerr<<"Usage: structure-certificate INPUT PREFIX [--batch] [--proved-laws-only | --bulk-laws-only | --map-laws-only | --summary-laws-only | --query-laws-only | --reindex-laws-only] [--direct] [--sparse] [--indexed-orbits] [--linear-tables] [--with-encoding] [--encoding-file FILE] [--write-encoding FILE] [--lookup-benchmark MAX]\n";return 2;}
 unsigned law_suite=0;bool balanced=true,encoding=false,direct=false,sparse=false,indexed=false,batch_mode=false;unsigned lookup_benchmark=0,fold_benchmark=0;std::string input,output;
 for(int i=3;i<argc;++i){std::string a=argv[i];if(a=="--proved-laws-only")law_suite=1;else if(a=="--bulk-laws-only")law_suite=2;else if(a=="--map-laws-only")law_suite=3;else if(a=="--summary-laws-only")law_suite=4;else if(a=="--query-laws-only")law_suite=5;else if(a=="--reindex-laws-only")law_suite=6;else if(a=="--indexed-orbits"){indexed=true;sparse=true;direct=true;}else if(a=="--sparse"){sparse=true;direct=true;}else if(a=="--direct")direct=true;else if(a=="--linear-tables")balanced=false;else if(a=="--with-encoding")encoding=true;
 else if(a=="--batch")batch_mode=true;
 else if(a=="--lookup-benchmark"&&i+1<argc){unsigned long n=std::stoul(argv[++i]);if(n<2||n>4096)throw std::runtime_error("lookup benchmark range 2..4096");lookup_benchmark=n;direct=true;}
 else if(a=="--fold-benchmark"&&i+1<argc){unsigned long n=std::stoul(argv[++i]);if(n<2||n>16384)throw std::runtime_error("fold benchmark range 2..16384");fold_benchmark=n;direct=true;}
 else if(a=="--encoding-file"&&i+1<argc){input=argv[++i];encoding=true;}else if(a=="--write-encoding"&&i+1<argc){output=argv[++i];encoding=true;}else throw std::runtime_error("unknown option: "+a);}
 if(!init())throw std::runtime_error("kernel initialization");
 axioms_init();TheoremMetadata metadata{};
 size_t n;const AxiomIdentifier*ids=axiom_identifiers(&n);
 for(size_t i=0;i<n;++i)if(!ids[i].theorem)theory_require(theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value),"foundation metadata");
 prover_library_attach(&metadata);DefinitionState*s=prover_definitions_begin(&metadata);
 proof_recipes_begin_standard(8192,false);
 if(batch_mode){theory_require(!law_suite&&!lookup_benchmark&&!fold_benchmark&&input.empty()&&output.empty(),"batch options");return batch(s,metadata,argv[1],argv[2],balanced,encoding,direct,sparse,indexed);}
 auto*p=law_suite?structure_prepare_laws(s,metadata,argv[2],law_suite):structure_prepare(s,metadata,argv[1],argv[2],balanced,encoding,0,0,input,output,direct,sparse,indexed);
 if(lookup_benchmark)structure_lookup_benchmark(p,lookup_benchmark);
 if(fold_benchmark)structure_fold_benchmark(p,fold_benchmark);
 theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);theorem_metadata_set_role(&metadata,"challenge",structure_challenge(p));
 std::string prefix=argv[2];FILE*dump=fopen((prefix+".umd").c_str(),"wb");theory_require(dump,"open challenge dump");
 bool ok=dump_theorem_snapshot_metadata(dump,&metadata);int closed=fclose(dump);theory_require(ok&&!closed,"write challenge dump");
 FILE*proof=fopen((prefix+".ump").c_str(),"wb");theory_require(proof&&((lookup_benchmark||fold_benchmark)?record_proof_begin_raw(proof):record_proof_begin(proof)),"start structural proof");
 proof_cache_begin(65536);proof_cache_identities(65536);Theorem result=structure_prove(p);
 theory_require(record_proof_end(),"finish structural proof");theory_require(!fclose(proof),"close structural proof");
 structure_report(p,true);theory_release(result);structure_destroy(p);return 0;
}catch(const std::exception&e){std::cerr<<"structure-certificate: "<<e.what()<<'\n';return 1;}}
