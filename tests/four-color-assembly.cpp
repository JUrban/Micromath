/* Conditional integration test: no computational degree result is admitted. */
#include "prover/four-color/experiment/assembly-laws.h"
#include "prover/four-color/experiment/final-assembly.h"
#include <chrono>
#include <fstream>
#include <iostream>
#include <memory>
#include <string>
extern "C" {
#include "prover/core/setup.h"
#include "prover/core/library.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/lemma-store.h"
#include "prover/core/recipes.h"
#include "prover/logic/guarded.h"
#include "axiom-declarations.h"
#include "definitions.h"
#include "snapshot.h"
#include "definitions/four-color/uniform-bound.h"
}
static bool recording;
static unsigned admissions;
static std::ofstream inventory;
static Theorem admit(Symbol out,Symbol f,Symbol x,Symbol y,const char*name){
 theory_require(!recording,"assembly admission before recording");
 Theorem t=theory_reserve(1);theory_require(_set_thm(out,f,x,y,t),"fixed assembly schema");
 inventory<<name<<'\n';++admissions;return t;
}
int main(int argc,char**argv){
 if(argc<2||argc>3){std::cerr<<"Usage: assembly-test PREFIX [--finitary|--wrong-degree|--wrong-guard|--missing|--unconditional]\n";return 2;}
 std::string prefix=argv[1],mode=argc==3?argv[2]:"";
 bool geometric=mode!="--finitary";
 theory_require(mode.empty()||!geometric||mode=="--charge"||mode=="--wrong-degree"||mode=="--wrong-guard"||mode=="--missing"||mode=="--unconditional","assembly test option");
 theory_require(init(),"kernel init");
 axioms_declare();if(geometric)axioms_declare_universes("1");
 TheoremMetadata metadata{};size_t n;
 const AxiomIdentifier*ids=axiom_identifiers(&n);
 for(size_t i=0;i<n;++i){
  if(!ids[i].theorem)theory_require(theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value),"foundation metadata");
  else if(!geometric)theory_require(theorem_metadata_add_theorem_id(&metadata,ids[i].key,ids[i].value),"axiom metadata");
 }
 DefinitionState*s;
 if(geometric){
  theory_import_begin(axioms_theorem_limit());
  for(Symbol v=2;v<=get_last_const();++v)theory_import_node(v,nullptr,theory_import_theorem(axioms_definition(v)));
  axioms_prove_metadata();prover_library_attach(&metadata);s=prover_definitions_begin(&metadata);
 }else s=definitions_begin(&metadata,nullptr);
 inventory.open(prefix+".assumptions");theory_require(bool(inventory),"assembly inventory");
 std::unique_ptr<fourcolor::FinalAssembly> final;
 if(mode=="--charge")final=std::make_unique<fourcolor::FinalAssembly>(s,admit);
 fourcolor::AssemblyLaws laws{};
 if(geometric)laws=final?final->laws:fourcolor::declare_assembly_laws(s,admit,true);
 inventory.close();
 Symbol next=require_natural_successor(s);std::array<Symbol,13> numbers{boolean.False};
 for(unsigned i=1;i<numbers.size();++i)numbers[i]=definition_unary(s,next,numbers[i-1]);
 Symbol outside=definition_term(s,require_excluded_degree_outside(s),numbers[5],numbers[12]),
 positive=require_minimal_positive_charge(s),
 excluded=four_color_presentation_root_require(s,PR_EXCLUDED_ARITY);
 theory_require(four_color_uniform_bound_require(s,UB_RANGE)==outside,"degree cap and assembly share the exact node");
 std::array<Symbol,7> atoms;
 Symbol guard=final||!geometric?outside:definition_term(s,boolean.And,positive,outside);
 for(unsigned i=0;i<7;++i){
  atoms[i]=definition_unary(s,excluded,numbers[5+i]);
  guard=definition_term(s,boolean.And,guard,atoms[i]);
 }
 Symbol target=geometric?definition_require(s,&four_color_challenge("four-color")->recipe):require_combinatorial_four_color(s);
 Symbol challenge=definition_term(s,boolean.Impl,guard,target);
 theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);
 theorem_metadata_set_role(&metadata,"challenge",mode=="--unconditional"?target:challenge);
 FILE*f=fopen((prefix+".umd").c_str(),"wb");theory_require(f,"open assembly dump");
 bool ok=dump_theorem_snapshot_metadata(f,&metadata);int closed=fclose(f);theory_require(ok&&!closed,"write assembly dump");
 if(!geometric){
  // The verifier's base has only the declared axioms and candidate definitions.
  definitions_end(s);
  Theorem slots=get_thm_used_space();
  theory_import_begin(slots);
  for(Symbol v=2,last=get_last_const();v<=last;++v)theory_import_node(v,nullptr,theory_import_theorem(definition_find(v,slots)));
  prover_library_attach(&metadata);s=prover_definitions_begin(&metadata);
 }
 f=fopen((prefix+".ump").c_str(),"wb");theory_require(f&&record_proof_begin(f),"begin assembly proof");recording=true;
 proof_cache_begin(4096);proof_cache_identities(4096);
 lemma_store_begin(&metadata,false);
 proof_recipes_begin_standard(2048,false);
 uint64_t before=record_proof_input_steps();
 Theorem finitary_positive=0;
 if(!geometric){
  axioms_prove_metadata();
  finitary_positive=fourcolor::assembly_positive_charge(s);
  laws=fourcolor::assembly_finitary_laws(s);
 }
 uint64_t assembly_law_preparation=record_proof_input_steps()-before;
 auto start=std::chrono::steady_clock::now();fourcolor::AssemblyInput input{};input.guard=guard;
 if(final)input.positive=logic_from_truth(guard,final->positive);
 else if(finitary_positive)input.positive=logic_from_truth(guard,finitary_positive);
 else input.positive=logic_extract(guard,positive);
 input.outside=logic_extract(guard,outside);
 for(unsigned i=0;i<7;++i)input.degrees[i]=logic_extract(guard,atoms[i]);
 if(mode=="--wrong-degree")input.degrees[2]=input.degrees[1];
 if(mode=="--wrong-guard")input.positive=logic_assume(positive);
 if(mode=="--missing")input.degrees[3]=0;
 uint64_t extraction=record_proof_input_steps();
 laws.minimal=fourcolor::assembly_minimality_reduction(s);
 uint64_t minimality_preparation=record_proof_input_steps()-extraction;
 fourcolor::AssemblyCost cost;
 Theorem result=fourcolor::assemble_four_color(s,laws,input,geometric,&cost);
 result=proof_equation(result);ThmBody h=*get_thm(result);
 theory_require(h.out==boolean.True&&h.f==challenge&&h.x==X&&h.y==Y,"exact conditional assembly target");
 Theorem end=theory_scratch_reserve(4);
 theory_require(rule_proj1(X,Y,end)&&rule_proj2(X,Y,end+1)&&rule_refl(boolean.True,end+2)&&
   rule_substitute1(result,end,end+1,end+2,end+3),"last assembly fact");
 double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
 theory_require(record_proof_end(),"finish assembly proof");long bytes=ftell(f);theory_require(!fclose(f),"close assembly proof");
 std::cout<<"{\"admissions\":"<<admissions<<",\"extraction\":"<<extraction<<",\"preparation\":"<<cost.preparation
  <<",\"minimality_preparation\":"<<minimality_preparation
  <<",\"assembly_law_preparation\":"<<assembly_law_preparation
  <<",\"interval\":"<<cost.interval<<",\"cover\":"<<cost.cover<<",\"eliminate\":"<<cost.eliminate
  <<",\"minimal\":"<<cost.minimal<<",\"geometric\":"<<cost.geometric
  <<",\"generated\":"<<record_proof_input_steps()<<",\"exported\":"<<record_proof_steps()
  <<",\"bytes\":"<<bytes<<",\"seconds\":"<<seconds<<",\"slots\":"<<get_thm_used_space()<<"}\n";
}
