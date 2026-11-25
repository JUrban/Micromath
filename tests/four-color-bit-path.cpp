#include "prover/four-color/bit-path.h"
#include "prover/four-color/experiment/bit-path-laws.h"
#include <chrono>
#include <iostream>
extern "C" {
#include "definitions/four-color/interpreters.h"
#include "prover/core/setup.h"
#include "prover/core/library.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/recipes.h"
#include "prover/logic/eq.h"
#include "axiom-declarations.h"
#include "snapshot.h"
}
static unsigned admissions;
static bool recording;
static Theorem admit(Symbol out,Symbol f,Symbol x,Symbol y,const char*){
 theory_require(!recording,"path admission before recording");
 Theorem t=theory_reserve(1);theory_require(_set_thm(out,f,x,y,t),"fixed path schema");++admissions;return t;
}
int main(int argc,char**argv){
 if(argc<3||argc>4){std::cerr<<"Usage: bit-path PREFIX COUNT [--wrong-path]\n";return 2;}
 theory_require(init(),"initialize kernel");axioms_init();TheoremMetadata metadata{};size_t n;
 const AxiomIdentifier*ids=axiom_identifiers(&n);
 for(size_t i=0;i<n;++i)if(!ids[i].theorem)theory_require(theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value),"foundation metadata");
 prover_library_attach(&metadata);DefinitionState*s=prover_definitions_begin(&metadata);proof_recipes_begin_standard(256,false);
 auto laws=fourcolor::declare_bit_path_laws(s,admit); // no instance inspected yet
 size_t count=std::stoul(argv[2]);bool corrupt=argc==4;
 theory_require(count<=4096&&(!corrupt||std::string(argv[3])=="--wrong-path"),"path test options");
 auto paths=fourcolor::bit_tuple_paths(s,count);Symbol at=require_diagram_bit_at(s);
 const Symbol samples[]={X,Y,boolean.Pair,boolean.P0,boolean.Not,X,boolean.False,boolean.True};
 std::vector<std::vector<Symbol>> inputs(2);Symbol challenge=eq_value(X,X);
 for(unsigned pass=0;pass<2;++pass){for(size_t i=0;i<count;++i)inputs[pass].push_back(samples[(i+3*pass)%8]);
  Symbol root=fourcolor::bit_tuple(s,inputs[pass]);
  for(size_t i=0;i<count;++i)challenge=term(boolean.And,challenge,eq_value(inputs[pass][i],term(at,paths[i],root)));
 }
 theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);theorem_metadata_set_role(&metadata,"challenge",challenge);
 std::string prefix=argv[1];FILE*f=fopen((prefix+".umd").c_str(),"wb");theory_require(f,"open dump");
 bool ok=dump_theorem_snapshot_metadata(f,&metadata);int closed=fclose(f);theory_require(ok&&!closed,"write dump");
 f=fopen((prefix+".ump").c_str(),"wb");theory_require(f&&record_proof_begin(f),"start proof");
 recording=true;
 ThmBody law_bodies[]={*get_thm(laws.empty),*get_thm(laws.left),*get_thm(laws.right)};
 auto start=std::chrono::steady_clock::now();auto compiler=std::make_unique<fourcolor::BitPathCompiler>(s,laws);Theorem result=proof_equation(eq_reflexive(X));
 if(corrupt){theory_require(paths.size()>1,"nontrivial corrupt fixture");std::swap(paths[0],paths[1]);}
 uint64_t first_preparation=0;
 for(unsigned pass=0;pass<2;++pass){
  auto reads=compiler->read(paths,inputs[pass]);
  for(Theorem t:reads){Theorem fact=proof_equation(eq_introduce(proof_equation(t)));
   result=proof_trans(proof_symm(bool_and_idempotent(boolean.True)),proof_congruence(boolean.And,result,fact));}
  if(!pass)first_preparation=compiler->cost().preparation;
 }
 auto cost=compiler->cost();theory_require(cost.preparation==first_preparation,"path templates reused across assignments");
 compiler.reset();
 unsigned k=0;for(Theorem law:{laws.empty,laws.left,laws.right}){
  theory_require(theory_is_reserved(law),"path compiler preserves borrowed library slots");
  ThmBody a=*get_thm(law),b=law_bodies[k++];
  theory_require(a.out==b.out&&a.f==b.f&&a.x==b.x&&a.y==b.y,"path compiler preserves borrowed library facts");
 }
 ThmBody h=*get_thm(result);theory_require(h.out==boolean.True&&h.f==challenge&&h.x==X&&h.y==Y,"path challenge");
 Theorem final=theory_scratch_reserve(4);
 theory_require(rule_proj1(X,Y,final)&&rule_proj2(X,Y,final+1)&&rule_refl(boolean.True,final+2)&&
   rule_substitute1(result,final,final+1,final+2,final+3),"final path challenge");
 double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
 theory_require(record_proof_end(),"finish proof");long bytes=ftell(f);theory_require(!fclose(f),"close proof");
 std::cout<<"{\"leaves\":"<<count<<",\"paths\":"<<cost.paths<<",\"admissions\":"<<admissions
  <<",\"preparation\":"<<cost.preparation<<",\"readback\":"<<cost.readback<<",\"instances\":"<<cost.instances
  <<",\"generated\":"<<record_proof_input_steps()<<",\"exported\":"<<record_proof_steps()<<",\"bytes\":"<<bytes
  <<",\"seconds\":"<<seconds<<"}\n";
}
