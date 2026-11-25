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
#include "prover/core/recipes.h"
#include "prover/logic/guarded.h"
#include "axiom-declarations.h"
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
 // Use the existing builder unchanged, importing only after its full prefix.
 axioms_declare();if(geometric)axioms_declare_universes("1");
 theory_import_begin(axioms_theorem_limit());
 for(Symbol v=2;v<=get_last_const();++v)theory_import_node(v,nullptr,theory_import_theorem(axioms_definition(v)));
 axioms_prove_metadata();TheoremMetadata metadata{};size_t n;
 const AxiomIdentifier*ids=axiom_identifiers(&n);
 for(size_t i=0;i<n;++i)if(!ids[i].theorem)theory_require(theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value),"foundation metadata");
 prover_library_attach(&metadata);DefinitionState*s=prover_definitions_begin(&metadata);
 proof_recipes_begin_standard(2048,false);
 inventory.open(prefix+".assumptions");theory_require(bool(inventory),"assembly inventory");
 std::unique_ptr<fourcolor::FinalAssembly> final;
 if(mode=="--charge")final=std::make_unique<fourcolor::FinalAssembly>(s,admit);
 auto laws=final?final->laws:fourcolor::declare_assembly_laws(s,admit,geometric);inventory.close();
 Symbol lo=fourcolor::assembly_number(s,5),hi=fourcolor::assembly_number(s,12),
 outside=term(require_excluded_degree_outside(s),lo,hi),positive=require_minimal_positive_charge(s),
 excluded=four_color_presentation_root_require(s,PR_EXCLUDED_ARITY);
 theory_require(four_color_uniform_bound_require(s,UB_RANGE)==outside,"degree cap and assembly share the exact node");
 std::array<Symbol,7> atoms;
 Symbol guard=final?outside:term(boolean.And,positive,outside);
 for(unsigned i=0;i<7;++i){atoms[i]=unary(excluded,fourcolor::assembly_number(s,5+i));guard=term(boolean.And,guard,atoms[i]);}
 Symbol target=geometric?definition_require(s,&four_color_challenge("four-color")->recipe):require_combinatorial_four_color(s);
 Symbol challenge=term(boolean.Impl,guard,target);
 theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);
 theorem_metadata_set_role(&metadata,"challenge",mode=="--unconditional"?target:challenge);
 FILE*f=fopen((prefix+".umd").c_str(),"wb");theory_require(f,"open assembly dump");
 bool ok=dump_theorem_snapshot_metadata(f,&metadata);int closed=fclose(f);theory_require(ok&&!closed,"write assembly dump");
 f=fopen((prefix+".ump").c_str(),"wb");theory_require(f&&record_proof_begin(f),"begin assembly proof");recording=true;
 proof_cache_begin(4096);proof_cache_identities(4096);
 auto start=std::chrono::steady_clock::now();fourcolor::AssemblyInput input{};input.guard=guard;
 input.positive=final?logic_from_truth(guard,final->positive):logic_extract(guard,positive);
 input.outside=logic_extract(guard,outside);
 for(unsigned i=0;i<7;++i)input.degrees[i]=logic_extract(guard,atoms[i]);
 if(mode=="--wrong-degree")input.degrees[2]=input.degrees[1];
 if(mode=="--wrong-guard")input.positive=logic_assume(positive);
 if(mode=="--missing")input.degrees[3]=0;
 uint64_t extraction=record_proof_input_steps();fourcolor::AssemblyCost cost;
 Theorem result=fourcolor::assemble_four_color(s,laws,input,geometric,&cost);
 result=proof_equation(result);ThmBody h=*get_thm(result);
 theory_require(h.out==boolean.True&&h.f==challenge&&h.x==X&&h.y==Y,"exact conditional assembly target");
 Theorem end=theory_scratch_reserve(4);
 theory_require(rule_proj1(X,Y,end)&&rule_proj2(X,Y,end+1)&&rule_refl(boolean.True,end+2)&&
   rule_substitute1(result,end,end+1,end+2,end+3),"last assembly fact");
 double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
 theory_require(record_proof_end(),"finish assembly proof");long bytes=ftell(f);theory_require(!fclose(f),"close assembly proof");
 std::cout<<"{\"admissions\":"<<admissions<<",\"extraction\":"<<extraction<<",\"preparation\":"<<cost.preparation
  <<",\"interval\":"<<cost.interval<<",\"cover\":"<<cost.cover<<",\"eliminate\":"<<cost.eliminate
  <<",\"minimal\":"<<cost.minimal<<",\"geometric\":"<<cost.geometric
  <<",\"generated\":"<<record_proof_input_steps()<<",\"exported\":"<<record_proof_steps()
  <<",\"bytes\":"<<bytes<<",\"seconds\":"<<seconds<<",\"slots\":"<<get_thm_used_space()<<"}\n";
}
